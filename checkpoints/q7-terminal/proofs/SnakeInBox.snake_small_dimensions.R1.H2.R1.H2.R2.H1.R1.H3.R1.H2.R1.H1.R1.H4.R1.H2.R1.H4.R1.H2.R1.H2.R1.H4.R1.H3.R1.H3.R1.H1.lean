import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,17985343492,2953023493,5100507142,9395474439,17985409032,5100638217,17986326538,2555188035206958122131335024651,36243148812,39464374285,43759341582,52349276175,37316956176,39464439825,43759407122,52349341715,39464570900,43759538197,52349472790,234555518615963271040208919,46181904453656,81366276542489,151735020720154,81369497767963,151738241945628,151742536912925,310099059052574,327691245096991,362875617185824,433244361363489,327692318838818,362876690927651,433245435105316,362878838411301,433247582588966,433251877556263,85764323119144,156133067296809,156141120360490,314497105629227,332089291673644,367273663762477,437642407940142,437644018552879,367277421858864,437646166036529,437650461003826,164938287255603,314498179502132,340886458568757,376070830657590,446439574835255,446447627898936,112155823804473,182524567982138,182532621045819,393665164447804,464033908625469,393665701318718,393666775060543,464035519238208,464041961689153,43223060546,43222798403,59866386500,59866058821,59865796678,268409573888082166671675463,354084893528136,354084893265993,424454711578698,354083819524171,424454711447628,424454711185485,424462765625425,560802207469650,217721826545747,499231167189077,279301994811480,490440980402265,490440980140122,560810798452827,490439906398300,560810798321757,560810798059614,27652165727,28725907552,30873391201,27114180706,27113132131,28725973092,30873456741,27651051622,27650003047,30873587816,28724793449,3505984024444309669313946652778,62016098411,63089840236,65237323885,61478113390,61477064815,63089905776,65237389425,62014984306,65237520499,65236209780,292594584795459331124433013,230924556079222,230924555030647,222119872073848,538823250579577,512433896722554,512433895673979,521229989744764,521229988696189,538822175789182,538822174740607,503629212717184,244119770468481,261711956512898,230925093015683,230925091967108,261713567125637,244119232548998,244119231500423,261711418593416,261711417544841,226518455521418,525629111111819,543221297156236,512434433659021,512434432610446,543222907768975,525628573192336,525628572143761,543220759236754,543220758188179,508027796164756,244120306421909,244120305373334,235315622416535,525629647065240,525629646016665,552017925083290,516824963059867,261714640212124,261714639163549,252909956206750,543224518774943,538825934344352,552021148668065,543223980855458,543223979806883,552020073877668,552020072829093,534419296850086,3763492479938578831914531950759,67383496872,68995158186,65773932715,309521907705524752691892396,565217435881645,565217435619502,565217435095215,565215825006768,565213676998833,565213675950258,391707462333522993746317493,278084522922517463984017591,3062691850811052216,299850058390672769097076921,120584590657204379821017776792838165632754106306756,299849025210910239417864389,3909566533113974985,2149305720667533018003201462475,3228691500125908584104825393359,3347647384252226195373018484945,2911761924663645854868837699796,394127380098167098524766424,278079800159667242348482779,282919045699440449958613212,36602664210308137226462,394127380098164898964639967,23853292336130610137235170267435232,23854421418456275657709227801252069,118393408767657283628441296845417617163900743258348,1663975189744142149404938375413,262366273099693114425217271,2892109636429625074706700013824,3565411190811532018876851425539,3347533741093075718922637480196,27423967107993678410942685085503751,310730538179016431321256201,96914870539,35569610511186507862285,278083342348904531904106766,2278058739635701282138912624912,3882325049794409008070263050513,105504739602,281710119807759430652727571,281709824659849853253325076,103893209438,79197147487,292586910049059594053423463,2396871964465276612982629634409,4287675363071922538,742378899988847124855914808734350719578533738426143097,318896762753402,455236741730683,455236204728700,336491096674685,336491096281470,472831075520895,472830538518912,472830538125697,345288263438722,411259498238339,481628242416004,411258961105285,481627705282950,411258960843143,481636295479688,9933263242,10470134155,11543875981,13691359631,44297195920,44834066833,45907808659,48055292309,424462228754838,415665598665111,415665598402968,415665597878681,415663987790234,415663987265947,415661839782300,18524246429,19061117342,20134859168,22282342818,52888179107,53425050020,54498791846,56646275495,213330223272360,204533591347625,486042933825962,486042933563819,486042931990956,494839563719085,486041322951086,486041321378223,486039173894576,521231599571377,530028230513074,521229990007219,547622564303284,547622563254709,538822176313782,538817880297911,560818315170232,560818314645945,560818313597370,552020073091515,552017926656444,552013630640573,20122438280617270697145484442866118,90623093429968208753303112136768892920792189931976,742375611565534398062911045605273176882157196235117014,90622022896166117020069926828442850566396375863799,653421242641510547738257637520314190795257,152879800024930055222722910078222701055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 587172657740328967083482708645495643112373336233880344837170621836252694893540586413851330187653240773996218162970855943199264114390603140058233206919429997869051849042372817348781266623301728371347775953452292976778917382978980597498180426969298681355512615543241187460141454452908215142735741443234336320294120721957004348626300501773100724385133124792276444731219493431472821473537163139702147934050174739563400748775059106647440857378467851738760276761131244235943279992122646800378273824789322676945342548709826641460900125527930183727264129835362119707995499525692438077041259814467497963039042515012879322414615839502385846876152181560851994644656151167734710910411736616218783567605169416844560600886811518472534058611697550787819038426699274612225248660918755761391629562712065112192684596503036188071775373669902450636965462198251336481668183438921426628379563417841838781543397973239147692281028192362514697527908198718939618395222897543001896927003454464106315996657434674899043131093623255045910136401015479799991768278922431831792060958623392336602144912739848995865248075730880130923006734842547571437163827209558883100188238766934279764943806434381439152710983120201124379787872568080447033494833162446437823209720733775384291119041549656339687365733124890459962073680778560394976270547827809860741458290932861695808080536747893861958506242798120028132731381266500983133196325952138519741701427641303018930324765156242832825393426363814230266620000652923592570380848153274004876158955153254846436709384463083619174186468529813442661069995095733389912267081015014479324594341328990853915180406704851128242143811500291013965164277293239543472310179385460579032710713306949627961030013734090859562516304913352157923135331343955864292441414192844993721306109164783898121426920945426191808656669625835992461995001232566354350097471105138908117519327842623152638986486829880401657508614958993420965919033426205780706829436499136030483936422000718018197943008761840015608539487045722272986530399192604304089204526488106022167333002040712627677748988152018354863342107530605623001317278322034725197448723923027998525217214263764399671334494767042606905064067739741982728128712621406651462195804930916952618646080996641608166975260357461083090699906913343670630813646092064324280807957430567144653272444888373670304385661487603886959059951769384007655295124519625547594587855677158297937628954012722042312908278357115812859458567953110224465505354296373731977599324380768647575305468212911332906530209990895056090816154160514559706624067828151303236805667278161491991420254899950778801861433363401120260997588248671365257480071772811594828063126818318623460858382525413458716725796075991623684052392778201233356091855122108023688379807172695565491537598002699389096806275747095761838546957639173237375803385689149200199044411212214098231595644709271678229994339092676987761160577306729091442795029977669092109794059696405146632039603821071517008644214205015423297742232266675243170112005483994927542670998190315051765131920610563215380453583565786888470665667299126519250784708297699037170097857225148666753041267538548467278111417297978803321129528343272982224440017866249682218049141109138365637264198384511821727601337353788112963173383185733515573447429131738287923188168701061360005570314379953819930599491717378323146774075977913466474798912835051219224829446259376568128112980929359030055391548859040340243994691632949396348056050610023118412972250108766244370488864281863234423342584351597181288804701114092930143359255998846691603712801924779847095393500913503001930549592551280209061022361332177671631699278406792446553957348795820505417076383750956840802850241082799146435987612932055212193936996837942226630998604316492162450849477434950043136535737242621311849953613681155764705860065834469966852683641282748253333186595128212420642119597180703480083487151664497764197274594164749913369559682090940373919260999682)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [90622022896175423319990629468950555204811540009535,103895175744,235283010780315527776698346278472454722,298631539147132739926954564,298631538300216287186031176,298636704812004499650056779,104966951500,87250211405,544510943561331358846117634304838406902353,27423808629896178690577242941624919,24828581058758342523595642693161565,278084965860554613538886239,3030615041683977281403305497184,1011804901291769861645942539893589375908964017780167272,288964117447304974730203754,195415907434041270216235591349547635311,298636261873984956509917808,298636704595842725539156593,262366421232184416066540146,2307772928242624099794636083831,2911758293311394482908422017656,281706577456366148781281913,3704176547585766961135075660412,17217444018808348951567052540803645335059796615,513456081228982482153630167056773577619383142006778524690597417637,20203587727280396314613887592174270,18580519568249562790304785380905667,282920816622880516850651844,4125387429094134475,87789048524,9655417430976418862912368667661008,2307797094803544378268100793062,18579865823467206225369356151493366,3030621086313075354549179028215,24827501724967712157975642519540474,18905355038189694532271790371246871,1246917560755246202063697168768549687530426,292591632992073584747287483,1775128179374956497860957062638302279111622,288967659744606675315135434,299847991760830570582774731,2396914284248832011490225099724,2396914284248615827700108039117,215353516153657822325737289552733967315,3765460141133337556,71115296966663084207560952676074171626472634059645074687529958,2396914284543979912271531414503,276876040095007368611959785,1927583992222013300375372013061880886760439,1775128179374956497861400324928026592809976,11151581427800281717210326863887975854159139839]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10289248631295736880847801140915697555640628367313368571052885833706103750457916781163057442040849305796400985106116521409199024156714270004104371629048879176914044058094933173421605702745847300446767794944110230819134475967448784335783024960020552166569128671739527589557387760063935347968488648103479355011690381845597925833844805263793885092659967629745896897972684871593487715723589021148861739356139916233362045203275260098375424557012300184311218453917573422828560172076589470296770868064163078672971752400885428141641808580151558848663382895806267095756882707072661812165617122494278603150875181834663148724909786368170106096498140868876772162743432166583788960742753009156873918715683799143585784914527924224818101489587953435764805021472582094951367080705209387911436736373372316714517936515153887209454016708052607460960613834330025314351003085458514946222497660872178877650936259907016967972592620483142796959637047604689202590500214919877900372820492773686837793066178260789233978464417466000952288438795210935036738348040063956623399786287432222739595686282843253826941835315686894016383266756306903727488834885726767162774211840565664075999016648321851546813349742708637028066972848859648828467558439005945047376636287569844362681565813399862572185921654474612961623278789335444015810440653942940167031417514925137421462432316445874667485137517457620366263554916858469898170706075820049946901972912043440697171180582725715436018968423716079019028895104092961494937638429137623261333251234663350254304227997749445551060886077067804184778136974228009802355362094773646471651292928309522833353920993752661440921059751791138711929055932760231750883140348792886759871904472788924819384423095593001603107758930705493758281310217516390248772272139361973007845588847170349790345304574897808562268246671193876599618450971164567722940790659008848886922013678411739201586623396242208099982123489163150863802606204584127417457791802921839846403538499237652438933426829815497874944549098103340635849549471469070556201994621937713584659247640284842928020571779948625839162825972203959308079719683520391816580356199658517492466128313315040933230005921286254598636936520531782115101741925792254505799809839484197125423188177957682639095636342596635737596895176168798247513343661075610531671723341736496525885418859785282997319353017961886435685883317179805249605806416149171340660577567632534355024188934457522010268169541606156022846854829394384284573608882652768595663575130487516161301305152451197366104008946254717544944407641415053668957494608680581080345699208814753327441218508325379510880579195766169575358347802288324533644566553242607376289388542613659268562426385441880991966137816680575026101907656993225214606805141375643049806378376815981399646854538852523869926277768881360008494694165824560686080053909480121960080)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3030621086313075354549178930433,276876040058978572129867029,461800521438567,152211616303130639900353653894063461782,282916093643837729137825175,246646252515606661991634328,33797768207021577967007,276875301000062981915252131,5615698278270075704394034516093655195398466506008725689855]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 219338623844290008879447314448067184439011607463085037444251288527189207531327215395606917394133979709499209257644397887683959529365708767087340472646987096125406009916340920408562636497585219929823170953904970388044801619850569472435644667987219488748016502139059371538179525838111231701662697993498230027957703065897233001540214677126960825906798804755487243351056017388922911669524152136166138329374600677968468616559040647510842848218798091788948498763553269110032855534841121672771289097311847520418048940833447619646974989222707043263098262394919899132844840431406093671501096070324161690103237306824432192206214589815264917470631147222381766727406470683411022750607155084134940523389894979922187915858239141627774556748583690877512182209922947646949404738583694568281944864529143702964543480666684516013100840270565363707470868435055153720236861957408341578213964979994272340598050315511788993939865302131022002803284018282029943203541907809661755742808838135112897745672019668600754772894430657772347682545836959494012237989624995499109192425924810192386535584803640179696546297141073964452841818078520290643057783186176585603656698058169892168528458192664108780935485071448578328434817563550292921143883966639781081233069494534428473318680189599463315639972273906460773475355823984150821603783348742808409201553104038004969852618575106206690240178128894555968366314855055061132799660189357157442221957928438159756437797188865167691620292000168467519511109437635876294187887776214058337384250319954114323852618131554970362930072179158977249958545964179174780839110714903305073804310748661487775206093595411984289528803249092013797902447551480934948198416772184049926042077761720390396365533546254901499128957551641386431329924859446424538120279509696947816228413483949640005649913579642869140210011651771022215890065933182258156591628183023205663677229946948411657233336892051794641624535724389424054715775172754695264178067249954277109775489324205821701452045728156615418673178703124792927131930131292155712486759056111735898986698089124290553157545967802439360259201237573515839972250843600286998423879401756068529469907094447085307414340148376529780544006275753904201789475877453424069148160799476736057254265573288149794088275201360279161018625446785918849986677428734087128354009681473676946906477007501639158820102928718806911045356685022373663557767407711665704739373083976546182922472507969824889175609602511268485773136495483369607780954936423451038871778804558826477150568477401620164078094381396761918033275058321796815209830481062177124238836089615996431325687706779475802646428799604403317425931755046796647786218129423019274017876722805657934206820118977234495423390435265460456815438651698687951198134732357617097109455401797364)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4125457806428247561,17306385630839147138828347412117761103865386525,290176733156181688892986988,96913888969,29207848475128070496804152081127136,503629208491757,296878340314908,296900086699810,103894128419,2268126202150286482216872974173,282916093679888522831796062,207371981652914478223081146645960988514,239277348269572376008456773013924484965,123511340484265510695677744394194516200050783295380,469097015436134662516938654,13649656868065684519208830979093398252952819617,2860866134887873716473409514950168027922702632430797544970393849495413594679285759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1466637331916800942004107853385627460310702191681841720889352383946962077999060174526556354298783123400626779270526071011482314028096816469982263119465706271430959975225318834331250231174708770023721583222088119090123867219914739849363499153064525044108664342414042375440155203530213206901112299539558541303589291596952094277334272283123821815350796793106878868355375252307939093312133312628336914134214919009157764331837611989591880035970115429008360881882967957355030727492603881786104851677019388338973735145400412475405269657220096283350784949557775723490718597786043174464095684133881710835881618545225326869372684241493339468617940176157252295160599776111876795324501630424198292199229669113685643677497103472805177233248948054442803755544406975266148270383348048770729238726389557445119361803981835690184744331365921190195542922463775985430194260532426146482861486738547196130881465921274685237621413872865895884282804197020671785728240120214818911326969722870900249175886031480168049371171198941859073600812746372767218522434332464162663096692601139367829368618912306384187392905036793275165049080779199513853432030672547527872218207231715952062055273276240932575261403128423283219508388976144369546613694136849231948267361833049907886344708093991584074246570881371983815689363233509945679686975453788967753345790732697731835874025582891055017559153931831698099380268606635721493348218804580589786577658282270105647771703529260963506520002221967967398444051073504139404951851715785764114982309642417245160468448554736580670024235385783422879755237059236318202925714513210556313718206620483513338554295640751814804844451457283108179512318224336728137468823765649255281972262451460100506103806155026127239825683123886183057374662808284295461872130960979582779823326464957701318909105574460680926995019472511724112898178109058874494465875825395496103980483958883553615423748025622527759353046953123443307293234377942229664356901107434984235526171231056025524035510368767626435208037214920090982007570111984672094411162725973791495175645614555006028031879789153604568089758249931612334308185334733666197293076294167753040986507926690092905580122854190136107687462640537103709022115556588749170960492522466324495723990897374893850804064884479067467653154695308576871968915111792164255432629329379795840814830559864416622494448846013023514933157388441177561042049130642097288193697052973318070813205996325930512762950927242993194781922455037775585185797746545022308404163240076725775226423007305676965466714475095219043072578603086839478767630789167130168686112595573895737222474221121377144285328009439412534810323784923912920078944449018450694338797589400834279818836039396443300140915588777287862684325767523754727118096130115673480778673980970133807815751651014973094020907396)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [87787083821,96914806830,79097585371516003404537866698260355122,241809959085477165265000499,8680752232341592722173432126960323395678592831042856720452,299845630631632324575402053,278084965662394013461321798,128948260068361055728310008844510435403,373862678501452,26774177241236719932555139135903822,82419292239,3747381948401883217,394141695312000252421281874,394139483107977440411195478,18580489848012784562221667733346394,262365978258065695082485852,299845630631632324575074397,7994287024793096298048327368961570922087667590550178109540,26449381344279680604640491992193126,2070077556972695074090755692647,3891376191809296488,276869691442305177647192175,3693384939876980852,2268126202150862942969176397943,3357431219730064036326051748069,10214830335444897304268526904517713710708824437,604411276397578976568728235540548854815097,2101662996175865296840846455715224156707204,79098072179057051987729343221261736357,83680648349644872229509844059890108186376746179066,282914322756406653020871163,282914322576209866403420668,59062133646146753267693380234892031496124625462907769140156927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 68024208649334135499401194631438746930453662714967641266741874087965605930972877384127222636888244811867479106956130199405774404831539215562224559765803729752074814084921964670915570716349144693235000313260879897375432735815358303000278843202409758352300304990941995568776492044557917392553944747143222648611738402648158543340539882076922991790881168565951295502455966759045232743878742784964201710216118383274437769866989895635775954213467591364009893663533446315759807436224377821714023499089842127691462574226050314513925934939276370492507622684090113131487207549716168195449150497074368287198618643141877980687353663145852682952690556757193233945804259240317426132499024641047977678318017184763456409608184627351498433858937128901929040225400669512736422713440659437882521958903125911039595739207784400551197215401037863712240506108869729016094647382944917749086918243357713598895678754092505023487870908960354097366020986634164922340410000394080769818198688482552022639561305841825033073293731230857623373092335937904664115012817688399818651004196211785588631247769166589463471634805857918066917834475099007694075750683686996009033877556709544897652245082821914230663986998718554894063854553487197682640341596530991058337145832408271137459547865269473168782911329224520192670136330467685894062212627738531255922773489466203188181449510960897291713921419810557561760974596922006933346986003924727321234696872236680908465720175542198361849215198981820695204623665929525161846821026849764336342571395084453058182713520891530683409817063295798153500142479922602875688507637502279995948618490620046713611655513113728031771993139656656062760613883393222613680440731761609903007308400603468932903620060139238053875137454142628411740979365712618386410411673885934746214370130859144758225211889625261571326697023105257220721259841634334564503488721758039281621252001726346137300747064257137549898496100300016115354537017475440169325538038690453832269412625678829169030314783410326102645984992538876633957357348733241852713778998183730101053352639468597725202547554037255433483148817444493173239392779133094616700296419221374235865456919997660401118803780687562436094385883113677176888250288508031074188919424957003831961260481939690893878571377558406563441807814039820804378524597579689547828027946891784177811906624470587717456085028904697600938723069271666108734942860137285432821303220142567113225209839816694540469025323623722471905850435823391485375199796226380280721906281171508227200072768643957504795691572442990656317472027537851688128557646086249320005688947412310714792523050041212363592340347377309627193155951201701249981477585681652492847876856401873044170705039043805238223249133590094501181151242254475966466004955313950074499579653254464127595708820474199891950041604540079270783103438107899325152042313848665)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [16102384943585540849521886284798102913784355337,1246927531182238440462466663069965841996433,2367219438898717858919283366546,433243283659415,103895571100,27423967105575531533740652882467486,1246927531182238440462465978522822481681182,394124871142814690421447455,2149305720667551032401710947104,79198067489,2268168517948966537352681069349,2317637759093252233003522136871,33797624074248030427946,83679890118863604317588000701916503980795779750892,131549688093618123968079016124819730070311291526126,8828150191458359019736401675074125058922914276566230047727,176132364908463227563160824933768043513,132937809958160296454978377414840425471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 663386174476480432697435427008989410983147105409828603502968492738829900123594034440023222399817906617173932170687550212416290354077161370710162710522245850696375681553443685762728110991137557156168169291329884448564588260100552096341324942438589645859178928093964059460711206039652945980360880723956030496149497501617558873845805806316575901477527585074238716137162276542302434808989513671021859571831785275628704139654244668706660840168351522554333010673884127706523651529482221106528049151368076294743132116434261915006693854412478953489833566685367929032800537028934043086037607648176453450257235962035125118588728630914836135527610822081960879340250487647430916133926545078159402882205351929071727275843239528758583191835539516578167838682504714288894952623661754601253982232723084943466386043332983519661135163174345642678048911503573819273053169745117395418294472299279448339575466288288734797315208297352559976866994230098419259270916978484682225440918069184255142431073004656357434610500998238469750226265911699160607177930482118085355251598451794366818614827195505473751804255261583660107232473120126383974759677583309341415942951743531709580117375606470368244236485122704931144479652165674945240022583779380230005073425871788421328321386442005822086843076172521650755927886489720882909206373679654810077685684339611479414512398587390854812349242951396464858422441140968552143711897819706186040511355735173122312999321571420779928430812159325616331047752692939432281092354549575656827252930955945662049674639908824060457253920807308893105455388912369637725120222856062175729763811281337334035383246180619555315746607020265900331322854709280762595245543444234338040053062222279046994998582528811120976667788563101221116682778158939770693722414587238582592550658356836400631973719981007776883032194985505487287401157328293621878519909798667165050607214707382209386885943798044983122161826937126629260125574104364952555959182258592683882834611020050191251155458581192049870433208364066845691860374328839424564524034016337170131597296322748997845079056012693422990043265752864730821900339252743373841559578230340579575945016322244130942475520857793697744968115875885867901086506805115063814374947263658307099753199491318697280271075249378049564495508334458186817413212436558832990821386247619340185497878816928607490075845334090695130207527621955760052929143272925309848727817348766382246741207128917656012272183899953205180791596398587017629283198714696992682597935843685610902147762481270078920905016212521530144162119666134623956607996098549394510838871441025501309403382989816909422254082336442916969883175265305980214302372337582869563304080578631715581454632298189859823671096343647982901419577295597137615625135638029827797582995229924393932)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3621327318456442023,109799775404,4050663126945079053199694044333,18580638410497023049056828816497946,2112539401086992599806613141299078596009247,15790174528089646398776871679394611077241412902,241812468130901565915733287,1089026541367749326507342882548569189555499,252695014116704481448238382,196079709868123104037567518284422978884,33797624074248026201413,697488877198135869630848905909214706111431862139428249,108727016858,29288789927309464909826841733373341,79097585371516005913511207112299126176,65287473656502896812418519518045529199111715233465920144154044,104432115133,37272752369254125390739875722811069411794123627968,26726419956361019021546472837789722458194621034699175674682688280715206085,945299091267282369206351397278630447520376643634717958252604304057510278380470332564609048046,143564737192035071634741644429214490096,161147785985352358282148617110523871159061523108762490195398060490567578364562418310454783]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 265955256175105689144393296602690887869222179150181192670148796793997154992887556428447129699862833554664551963243040164771197029348340759402077566947729151961871277202124643086079582934317528382019975778225132875938631968675814505539988248379383944892431012535732400918178841416840917279558201795181638741193794798342747549181593428166788550615342095090702553938725459026846081539015598871442018049575970428940139651242920258842999616238594761741796249381470896000857336749113529887086672734470922634888160772040789501749412972676965781054828740627919448563530926738374932704486526478906457225895478584532140587216323644619680113212265152773581562897300929021582138846438667220003697149661169464151580214507640757509326523184524354649127714480216697537276187664727898351434769977220412953164170643494134120701993357607894119656278190701379429098833580096924581002160597501300259546068284868901126880361206851225664204282223934665174207161340497397608541164196714820328540220024495104882578190977013879950135885798708427568836803531231679535842148223673560978578128546966925207776392120839334997770538041837197389385449291569908276439723986662721944857545866229994975733886801989469822999364115286865326699906372622392887278468907657350991003023897014531456955182461912000898791870010924391901784197642609543093533441773951547201484771613793303961532446595744465073032910439177617132622762757907259640927763747714862539779915698629109623157999962524433904278841629365668982085932749377554685655573302173401253355268598783169558631913019388468065585020901801385006341177367782440433121050462744276779039432771082388533545377496118064225664375927778731992398614138028779548577820524413955902420754176418309617992373174456942564083809695691338364107851293296855894420947229461735128026310524080925033697852693988496972913501927622727594461900729438745882432906397486250199311718282371145009809936657429279541585605434433985661201002216656535842121949738520598045438752088486673352280100710610150783241243816260805862347611983940557641319236778745450695298612432361635402551517786176156986654517773684347104519552070002577279214028330299167264046240517253247766854223804615537219897320194144187648714598204734653518793558026586213384472074289011064899972585593180071528058490878890917511598671872734016556645265060882631066711405472048086404563953281390906133727697646986289204470264016866602060527398589502303284659796129655521242769145025973623804695157233654050127807491110395098263540463422986066484809630678753023806458339480908177364091197938574954268915683612350890724142414822926247399815759023455765766218083738873382126352637839535340928265122597557802647107039471346370444640516379256297627666802772027204999381893997308669520193401852147224170294025460)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [268409573888073368162639535,9249769196586111268969224694013693,104432246530,88862793475,3218772259791005426656183918340,107653275459,3327874188676524754552574451524,18580489848012784237962494562672477,235287148471113715859866128490022641502,109265067873,5308149099425457094869607133069620014452186986,354230761925469489330429803,2268126202149998071520814309232,4287675363072974705,118390286195051099673397868033383412751363781828471,18661966139872606074480217139224444,393664625450877,609855792564373712666781675319540739907465,435231005953420813896261515,288958951854499596549300108,2367151733444378655951876857741,1723412031355006213955580567442,108189163411,96915922836,3639086640470859669,246649647148736427540619159,508019204366232,1285060425142518177196685589749985197694877,282919045699420644520042398,2278051486080783541588917067680,436437274829326711536164769,74445287366438788073227895163492442020,69791042022270743177541075179040612262,508027794300843,1980944667726472660983952547757,31316892232347226367187710040514480,136262097219019812048870941273292447669,42789752612471617443400979536400296338243510592966594334465980,141579009281397310641899062450952773569,3238579300419571511054569906116,577186691254561219306671186694111450308549,133603397165022810265489573108726800336,694491337919931137657043215822670261355413567285534682,2446452440215818051571854417883,2020563584686955345891461144543,1723415658132393000249066889186,246649499088395080793563110,25180320906914865130870821214900046502006757749844964027801763907192922111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 172950438520019268472350145530171607467631731859242758502640102739885314637391380158623404316596761604345750004046879026841267121319717305187431422477548580060271145039065020739533507441902514883203063690569476264689674239706179282264470149190878392922195847178237815293847204991389847378877083185877485912163692598589671569423169327635222736032503377753446254992209493908090032665489022919344007415412991411326675896319452904009522465615849743728481860585888724940139937811537835439258162680805645528835677376436702553199759241573002087326220106481428738635956233656719867552853048118179747821166731496580839846125018641771865784257188997040204207632665769344241779931496194815660990154103339320990233874665093998420897982503206203271274331641734018081992526382233119243010234589176953389075286911080640748352009320787024419168008500355856485422669343717291536217015166584628222321972638004920576207945748525450502069199687041014261417071284686827379774953443533374796160604407708328419020605755992146072421008500052783892038417311336551509585358664534698099324237787375631651851189329903656729723858044672155411013232993646279463728066904425197718553905311811491932618386085368867468428268148640303391780850575511378296673533052298952694156371402559284571056604941047358550129865074271491112512277308370985806134707003073154673974071924836485395116017887229904684316220467613950512137216314097131226159336056488628133124863390272787460154353380017180433697594291172378594920184203826667093748155124184827539187999293375528952896098570539287549706282454119849263427155211664054975674005993409567217314136900936139094243307584989498438721164179942080570444991626654809535104141467208453444189533663524038457827463595223906749363741674837054749364086259244171668371801106461341701286131569628423440182119809075996313629040891236064718352278123466561243800255001956852498336765141402353088781958613436417096959493956763819335237014934641388410671728751410648932458219883876744072306481664148778863661170327257403754642736050357064854177013724812958017933534342113446238699438699129062218649882413361587062794026617551186402723295312191296547605817553147202948341607219745541966476010685323514396617956840288680726446565641902498539798823640426833998903969674020580146917004769765648452853533499740243880129755356005239250962578958400207967379597270960492640783194976235924271546639017737910982427693504431951178457723977436631574589163086639404395357508659239167447543713542991294561804898778502624580990723719992244596832742705415056327441900422284588714230478254529710930975878453776575315180365814060411542912018840892450649588897071392263338857280475767397927049931395760876642685314523372643168784193639647663359255170929088357759109088532769710704354706511895109709284914141032606266458644708714899841399843276462998035555992918171138687367338462165235335061973658666534397)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26123724423804379046005,2446452440215818088959276294262,238183772210709203681157269,238184510080472146426077335,2961280731619646329477166080194,310099592945973,1056356776093243526482323894586938698637626,3238588973006864181585641021810,19391706993119252824459949076881782,3852592719478826588498422866302,131911183472774668263934973648106963573783335739776,2258255326671172860003532022145,3565394265407101325135066702218,26449272389840482984091314104246667,26861593922844466782608,96915857837,38972220247751551189164720753940611768771198461601722155540913,235766215719389523536454067,16633497367103417061886044936479156,40379075749036400287045982958619068360238041365508709101609424,220049294602658404258554321,120973379049768387511796440539399201237,22198631665621951207220321349335330756901394471642447189329844597344838140,2912005026445631862285355875548507804664522277168522899915998060749311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1052030425811880868224934542045731729849542248883963165899882650112856913526218477553598002162730334934301569682583687025977927587596511710825293213775191036449395589373152262981879589418276406082555155792944584430462198902453590916132514528051369451753106619689367081457936873685131845444646737330366581170810666844993757950093077370935596190102978002806463584883437987308260484786015543749821606064746450927719471679928495895766708170606165424246291407097805019779735482660131915754854509527421245844403645637208354136173442894056345959004623906632961572851350399268952484162471950144112077673634257000441227165014208629454114242237069734047900585452529451075795138948552056492184880126342899356542957727341672357057415584988667377640349896273194242046377204680495840324069635930545131188429282671768579273633016824568640510140351728024443873055436287490471168699999163123570137037200376267847217419357338664223605274797082356960619552303973304945454759848618751807409220019633996987518623761659764497628931019081918804107165261425322106898189184517323085228705824430109786263542229771226074933707381191667798721014739949809269216129994582525049916227808458526861330888489884232116210869478680444481512656023919707588935046837097283571440992014660622143202024209446739628051976128485511991653752606653281548798662766134980929328165986018496562547872418960567762692230928791564477702062753289958048619231366149270082903518503680152251174504020934771934253702812861349621931015445740328406436439952705800741972995286340366801470799170590714952799846037070939973373014980076729737571649825656295919647177576664686157865472080973673614937129070468046097933222946728959208635258747672873566349651946437077076719760930373131957274933637645584178933922799659389325942018635633870886221153027083488361744795713542571483425275297331601521777527594546311478630768211491508147636970012008194970396386741311541081000286062472205303041876320511374533257569974959533700753968755515198440900150641187705746510735579724473106826069212690719905286810291515317589486008145236443787203379339803540499683297115296321410838546274081242050265148643553341507877369409049013305775468120322198897486845292489433851896335670042516108602069511818223856377962918013351441633679452494799092686167898723905823309195885939776793414747813070620787418287907651681914541079481126314988495536013960534813083680304539423178753579757213457687209014255428077931232235879621501137292379564674370960653180563325408332460298751965731903953993541144905558443618003129364123580086776531999715407530279287055819468273569803044547501917638947838121081622544235511375045671466531366651840876818609027703276645176102827463902288179615087568610831001920896977095589316224016112283285186475081738112656308334460985999977573231333000310918096397582515061272840142271327223022589)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9679617879910531601713093636440632703398945321,3575291737255057282084552974919,2396940883273500933516998812291,1775041775012069788915920630931627501101914,991017908940819607942826232866426902160327,238187018351092676570620873,1094469065883545870986823818928659590685676,1723412028255899166376847451118,107428310356567823647999985343660713646947099026417,224887063826345994405618675,9931747556269621810300759530613219672265134780475863344127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6250799609827113292441888556155800716489203246830804293797481216302249764608102218057738229146175803297836557094858206330841799040543514618284519512381014248811735864173966299053568824413764296535278041249353925027984887120534508683497205653045422521161924154599294409711769245151692144849739732793634978756746955790666588726857854743112067260694428494955631274279676554522732109613537398743556582889871786310353780180075449041515046033619142044048382337831972900263210329286602846206577176611211531425087379261036553612795007232291613851473549890497075706477457530909444086856745926780799287862561295280990436110673122231598662067395242227537143856634727188521366880237529615607845889397240825281453980426729573503960242095350682570453427261018368524478767097566289664532066306190444592752075329848860971478459264292403050503585546679991788533825017662202325500739733325960444650078401375695755429706361747620991353429445736248373613953848521985864226425885369943969472364642756784160472071296708341231418450268071509047673001501245494708585022947189313355339814778350995885086520732025490739611363596592574457157142210670161445099465466420130935452176197873040420325934442914585182103105828563369660478803024580162216623225052644564830102514014755800279258975043191205534757094193171239493756124132472865681060664136598826718406211764468363342122290912814128129899912799295239411540823862817464842814471763018792237733631651280491810314230931815956138005005438240430367077709030778645150800824294124962980778904324992647424711016003852772736081292723089208734717370483196802920169073823782741718346923506494253715074615889325807315863342390035158405951572320084816324040658244329207112591087565360847698996843966055547907838690685290847736973830971564766109924819278801029498710753048176110800471555038941899275274989226955957235263814115018032986412150400170970401720625992134538837163874999982215543457010886706764359413738715217033752289806708657235920927592479500208880447240142220512790816213964067884185542949668258198674204636954460497599230330215750019372199130175161433549634248892806438114413189625549583408989964387215427939590545830456968935982523815950127799011178703139450580118806089863666909948580521870873130358453998979700674145374694556550936742436080600944531318147095817673637659163820162822304137422201768170230938700823355401994858751201740045289781243314583082095256276145920738729423913267583353316765676714528327872860895647205157940251155910809860360667129685840559523194592029585880146444710463704157589274454752165806894564673099437790572675280578103205043823267529926041497678108458563393523729251686297689353555255771842557696292914275258373446177379466008051664689403425844951032921045351782555393044248555786177029856696376)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [71256323238589564667117061953574748669510829876244,120973865807772488611081428093022643378,22198631665621951133591684045102750701566439827149000697639228772914177246,103894787295,87250609376,120973865352157353742927929484639610148,298631538930970957227173157,4929086398069315856855859025782095506874970933037709534593,234552418391893227044316559,1437832003948123654059328395153052762610432182979862598925973062772841399596492189,181851190604775024289499823654058079659062221413842911879938629606161242007039]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5427260548955613318615123266880932384719929929021999543223173286969218685872522529975183801886307575815329728103956791167358511333717360847894569004366837705340202881708330971551217638540952194935369927615120149045344025010027648123142555209684222322432033447266377172210918834455601685562520783372657833784501536586750496881297867920572368947325517182379531784950407270085132524306382571609114662952475351982515947674599990695498980434163992846863272348599010933240517862955638538574678444850508584044154687310490828827324050775210781821013048587655211398443670140753530281521477702480470516077899072262227557059889706717678048815706334983122444012247313477547676080423173471955775979426962462112824958365617842091297523205122073887937432182855312732984137924480379558882546132380275094845328304825115214049488494671863051278073051620887817910013626564522615219629762540939122445800537567986087566549863490407728354748171938204521794305895400019026305596945505400544206167265913377065448632895059129282094486603945651433161596944824751433988296806743177286795520144182262442291220291025453133671088561491059925479609816086005482198341732009412089513934170330101603105111753576232187017847483521056791424208515924234584566976415859017256331155947093249036923393401116247361763950329981518507683526885300143672175042108587209559443405368592285123151412372906115052911567460636805958793141875996104287594935326266190277903877911264731309637466871840427349280278141790641477302115896432816432080892511811055709439753461325329730628803168646753644824132603794233542869090655853204191470728032755365514799489985716649330986132637432265621776931480656993284246312197106909369867268340338622497529740383694561789018797738319891211649329417527233637491735176690890715745213651713585819626174900646199478137708795265912037324245161616494648060699042311600655382810901132992976993142314986657093760148407621992677492175490030482519681662080530920872411372516409645984794627680023261321517905934267520856434930079337486332031946050494954437587131270671512980634927616593847885579972536216041114049712615596169508107724549554032674572620402434973726914904701293682142688514594920374502429132852244140444336266175726831861914850570705726130157842728841450730502421587848708853991727594400809125861120071724089382675963023135331550032626175813563724968803998818912968215517448060411840775458225278412064572578197777790214485714004205083351229992793003354038048797916084320552528777003666457868388298847783004008930170431210194479231082743593936950238638518377430339057868796246590542983998703613514888070290299311000880691434621917951119555494328180168806494044737809873855530621654336773595428338410860700527401512940887604264845802030697295031089817827547181)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [214005551038385985815094832,17484748030967920235753038309205758692763641394,609855794268313996819993442015708583175798,29209026994045470178825853899908926,2149304513069284448745956091713,210377444855260727601243970,120973865807762816613003721602274568145,43978389052778664536018,70455412641155103647765980082675722195,16633527038966778841895925552883674,1241483013311622266089129910571600783222748,510717582685597989395352373231270392000100144807546612449540456716130198178419621509151654674246377285631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 87748832111826512873222963939274959464960405274846967591216696789127778781703667107055852047779006139968490236524630946432680562809565801143810381239726628930676461690282001492370287860258639777952635979637462428625063256305549757931939186876930667959569355576525963015183815477706800412532047685467144737903806744895710682358665186599111438116887633909892282047101614549754507317960923448326238415116958936840981248091970650638091806162276714445949176740133655466900353844203184052287241944405692910156339993797551190080928424650788368526093028576022140218688232755068763612413237485020166854126156127526858434797603915147141862100099427362375874305218358421350173596512764744848562266804255712086173070565263827599473388637860943768985264122412540627875019526551292278494814099653271167375146362935938558269431454476779214404226787511793927940682751460392406024955360438673732832205524135040313710692280210503983704275728434683590446040718106150995423928892311448060514223899437217792333839642393723093526073842139428384781617944204520443714444199651676487421778350020810126065466867281692805742986335416505953908134106627443787237480764508316549407901019930653471373164029084882079191679959465279010505735723798527626077806697352447109961344599640989888679958423783333849232525569931066846075570312558315733989149580499581397177499882625560413943734196155455363378479037158818744093739668955600570226031068251451304747566225512600945685793029245619697377841775482121330073979537033903598000492082527574343015068476086204577218802511594547734211081411583474602972418333515107888401967350234831730666823704256223349610139224521098777456156412539747204292297714625747326974965901291209588720128138347489455553986229747899335143492893603292041858702460498693379219144348151744101178491370546163009222182333437664739852445091862530186236075058638098996532158044975704880235512151347058720089605838820620544745197874792047616128800492800052784184134112085312499029898003642444953710844255590957503618894407886680970564364418901449940218519513877431135643424951512318365009787879551152848373026746521726101676483299752790620726809091343200317977495385164071385913306376865176093117977628848929451417900785582039410442084752783479990990914761565265322899318005678254857610204479084370730845891169618445793038194635477826800145247292330851707267165755997296480833992290695875867571951762779539309633630124056778754447992872032521745564157562773738754424471449525209198267941467731615761066544760952056313547008883837877936318949295375956277417123279606006966300245667032994086730308350764549027717390245688852893631318133047206825758903770632852796006453094161646916639806695326191263855965059574604113921966177131846435818053059376474198321637809999388775151008611975039485)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4030856089858864362083179505742,8276025394115401534195717943568468,14767317603486671949765779084683537,1960147406843655280451436709235893497768233,601690732090064199648407341523330115519078852955875730,544817855902951439123182757221115404359191845669317024,4929086398069315709833935580624520256092054518867452897732,7184883913433584075207310240682245885679946624123644619218,1274163412572383412630133902407140420757977,601695116951820783305490330827350177144728584737663482,1176083658820334281138832405551500673296895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17559735356089183431133993515709336002350339213214918857199806775339801061341233929359589180368867386158836160279247544898126709944723865261599673412659440139493537188654723057789044464822731793812987147671881668102008425963709870757192089883428512244902003330687166386380973669466275003838179388453174505861172194084928103611338542466555523548407405081870977829280869089896113539775486889080851015880265577370493722725229801176342877692606818626339325350554177358755131528869875979745048586151242537101906485660426604488399617830579917307587617957857020592420154157124279682581882042838768249825960881334818971914787296334457110408440648452023205000049887802636357143511782833520303837455144373987078516109988734673853636321260231064991853387540398550099271482400491918760112816500667409268247849394275400903624073129251995324689188735190537635370231856951991884089308284407430799976843820409611734821474850220388149222009628104394103331126547230939095484128698575718511189213131900295549666020699315535769954286968139975577760397486709514604435678621331433547909700734384228339509129519918704187581494629548803238588733529583648073753857330412426515467739687802195921540985738680170202412026418812103008200611523832470846844038025973775223783538876516444590299744529731535889835827170438005910977700879136412062127977729198745039157606642944787957821154061245411205338169140307467697251569646706659613575811947913813054382883390879384744580784219534544503768520379336563979605069816056637214256990415741591458603565519744549671214441048120664486293300395416880511322611167026674511202650718947269960671221168573830314322118153261362589553205450555402395451533578235720585110893424179099277840259503119631429821171240843650860505451761867546166320017711702688525334175791513317940357718012654073942076254839620913751887660200319396348457256814505327069998102547387059839792041667380280037087407964695198094823160295670774859198360854053170662153149909780411113071579764388809933310185755163030068360609088597966148870138693835003359325531525859152192143835176559543577979407786057611177040388937839722085124620083106440248685046333485364931838501937754604234942890944057009467667950880001655179173995018121794423966293855312484832644418400074350672754824184191122410156657921176407928230951693914371259661469222714349429211614996803121051685244246594854339057292231555267672146937472877501925581365364087085526619478711095244605646918510583476189890066844120003706056731115394852576262050561325907589446377465276658245812836733339539085615326520318452026893971024089021672248768532533385587175858759233820114781726732339308801374736763304544834873555208423991075853416779157064457190098470878971470791930316702464493963273320930248)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8118418710041246998094970964942949952558344805,194082054702122611539671224898350885480,4995938666646028311470615068642697745610713705,4463147875555550854472182024251179834969351566559774386843,8965890587716060544951399189964760136957700793,241814534634579192181435066,70890947829240887877385413711660348411799602080641,38972710721165571099304736151092519055390824609739329012902839,4757410976703621967802706404567551272229167508207056595937,25622194457477255859340716127375473830069952056326174017551649688770718706,7743833108707775111796606682537651548048359859246216914533486554815674380009019954556805872757759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 12661796728671876151770942659847361801746316658652045878316418689342170353178391658772660890934255637806855285434589962018825714217842047261923760773806301520556670188396375369950122356039781829193689959741608029163950916955668445502117217138544845837740724161950472698900997701163129408077476552778042302146192764291599819947294983276320834314863291353686050834077604520727032107088242729949506651492001024828399691248459200725991191433709137456509587570520293070809774486175425413905473283236754710396117610561785382927214167409647845831617944815742489583738209345383575836519522511951107960225205198371586944938708288952797202753640987450083362185042410874810140433068233270694073314012446709593599564787225306983314102869122861184871200477260712446738153067018265949765851585289031365959815269815941777706751159092596571837939133063090260226314125673016519597656372481343190200424419143162784505749026072670279348594518651792880545262240728018992589048084238386882171555685563553057629715866409578627364184534153030958606999203101651901500008579524278997230005542733612742080432508291729430045500545310328459739508432482426382569314691600607317138702067864140822488928729391009504134023443637858572289323870348702179873446126198981223501961180491145852759001635213541218670565126114814060080654264711482444587118877358402200108588135193414563166534637655910091803074612522844154555435963496609647459093317363329130925764486294985915253753588978614633322870019476086518927039603249984849290493570846320395958779877329933678136814209507464781107858879296696814840027578640986406087437815842740162624943607604545751928662967356744478645053062834504428289004578492926526205978345151030065844784999848618162953439208851439674768931729293608831712831367229828874743252381242143093776925665294836509447406794632646316773618499457096485682493456518143092031905256580013342780506733405137292509865397896378853253192120826623360056224477833075035022378177894943785500438490623157451825099315580055174491733862884057067128751832994289837080121892897062091951538749772820178702079156758476121598899072680583983407070020987056790427845147493039241782183943960078582483531647071649538016915724040858115489472605270454729135077138591318921405388102883111628035219013945815724085748777873550624606968370589161033349858231522728309370367820961482595504829526512054771721938602572757759273944706703317449452839833240978570435884274954547095090676380725033431585802398131486440396198492216686590618814754325064367170016059717112775413276581309156734273391508103425962234743047500954301419984428194431546885853165268223127359355214100429814640759911915542011833114132473257933829374257272447902423976630818800335923616744762753484051482319191482333533752)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [78660676666,2901833009528056919625943886907,8118418664842788948847305846794831853699607617,107117063234,78342692805502429215673597909908125558586980899241587881946308,17484731651550099891335132749698870647479020761,13069554380636555098536492925845561046829509853,120973865570073488644205479465109040416,1764144763983308965716583644083069691243810,3206679492853149007,2307782599648928689904576245076,7184919834223904109314158156018137885347824016842251513182,17306679629487579632509717444350713150933445990,3950015631285585507741287647502859347627489003580360780027602430995833,2307772928242533911253317987707,3141177737353443922492927817716232690122590734727221484729827703795090,383444346708139617126250257718455704898493561478131532748415970815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 217174963750131537414596744824775611071587458380525679819418274287405232626218270001392971250675533734302079828915487101939138304121226551182902119114109590236950824092842120046322585589320208012656940998836991230571769915841275533605277709363189775394273520075164969210134945652736903810359954936733798472633411029202768251874252081073445949956227982271346580452435396205766067777040437914937604113384971849468232721040641212991573769209557697643385078834097133368471773813253530226254249915691750906412498658578136070660660131061729199710758436845614508436068002040296420003772288434177767860698098538852986348862371030220369409666860063652949072359828178753570090523461004845108123064493270502765980094677098534551906058911893285318579889954681315325693976475784730990481582034121279043715673650552371906717473166514735668026377084419222490181493479949111686031113522510056505778110509253929253402441491668190119853391788694882212386497661227739591287814692331282929049787242728925785081753752351542744546358518039754582713707998599564172483082656328534908905624589808776993842955195429526111100086691296692783566922887425748527892095866434176258066829016752825862185370235801178244205642262236652969984141557209697838988199677801172736693154250802481502076611947398857263720647995625246692131758591773731163868358696783656713567696290962702521883455907530180677745246658222150821450988097609270399639827780724265422436165162960563830175948184788193470425541397102696689161529942193314542445297600749703604272626269891750157468112650271471500775963302726655625240699017605225779363088095438155945172754267818781370274304591654991772553783073691512385577212484835685828763714521190894125684630523240563956924480438283347682992911546140002518814036155543410433175178039241535884489848152661349176938413507559314346459268886751747196990060148908015966463616539726083562326704999546504843791524091232251576113064309916405567964393240478110669822415045156159030621824061634869233858913426829439049488322263539473269014184913429345135449319348613191947746809881519702599605270295608123743725030119262964980279230294961785530759301900122402596885424037143640882881020893110836859324952082105627768610895947601248700028039011898185974529134040199210010445076996297794944864530997279008785654317116239070115851745209544011801015251437519900259090548994495507201662013901428678459689308770051837020589324175414393448505832142271457573390775793316911663690392099988817144697017864535337574861985655025162612951367891968769579327274138816724019078679457647831353894197262528240449775804689921254781535233804565136197582874038323172119379409667320489907210905631790888620569230941630347913767937411265063218315697304578709951674777064072516943309903531412024350924219462179918692840226600641366013)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [224658193253807580974907175823156620835,1155436531570104356872884400310360255702052121914453594,991017906750042054035574419683352231948133,3327874209927227975060626616167,580738644617141353491541259608322954415474508160184195,34388009941196993671045,299850058174499982419799942,3206688293778599815,210803188940154300506173718405079956830718794653280522838546653040149164076961,525629641797538,398966330904315709062754214,15628762905094217234019972330659893465430750693472062743746004779454098153440190008486049796794058938601952774644003741445189533931286478,210378478413609324678426575,210378478251426954016534480,5203569223544626315173501118707861111367785023393631455369166550609880,250601418346273393385746588550580211304466811203398360040243803410005102047203,620742834869557687781642854981856970092516,136261853503215852272865463124572155878,11440655700090658363497479406792686,80271814639,1048828524286212731544302496422017820826080949706122346469517485287735067221868843413649161683338085073324434924274813101845244573630094540943346,11282026091599874668942203507865549636034983011870323507646729577193136660449612345474020154617855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 27581032981339110676083001816216956150063323337387592431131439083212134704059935820959255911308576667256757526110714548650660266955292899669095872960177648104992609462630774884831631026653218298696820169813631102606823403169307960296051183396566694555797464546863330762602030665641688159048443533825416511893254770717820556957322255015528457438320746182832829965152106382793912152028039866256369508926442292098675645724525492605657565874283571286398451120392342141283822473087202529026166482172284483567348226593899281206395684904309209822101129812271921915384902976952636793953171508926731464728604607470898268760028891051147235875808849255572685577142514574172300956436499387554912542856604186857090882662025153917037139082394601686022506574353887309665358151182147941976956667619096047539679410324350285108471180637260149400884246327190009632155099377616062492824112309054121461915065264346765906949660954902598530159548597189929970897251393671766111217358186460485206774331826730673421546092084117063538435702098387663847884804757289589568132163941963881655628816092266381622991641663531211699403997960000569988624834333652913062816728425358818181419258922191060449187857840255172325970713876877527444318512290628123531853956818124141003235878960748982846101878782841056597453830009350096491844805429696120776811146715106965525291904732252427799511055474673300113801996500888622604275890613593833076840927882504750764044097693653895920830126420329468671278863869597498678985797773949588924069493657660013234099684600649661409632996948823172302212010919273417511733460290515332502460584565591269112292638324957061096407642537465045417875341467044767200929725709552195874675391966452439558166568917036496876575912530357045281354024432972806245729285697826135920999829809925667348364051505873044686982361437741994986898685398118311874855235509115668442011209404847888386979240123357660381418076278234068220314366656399760011200484576782045336094456133649223249594444113859411223711737354616183336078957795624104196299990066654902536024173942869738672908861154419112196641974457595728961929976305264044068770236740608366870570785993450498633176452621468883721032773319038500295918535969808820861022283487441093804251477035673790966280047686294964211707118358343821999508006100126802797578601110303934253894311858326742779845576508473068594866695460058402311703597109436224966726683923649286014885448229073388245867130167630903704062261688745074814783294942676577507325795600757608984342492152883045164473846926641623908006993264328405988802989300115060411982729917983943065155169281023170749880718486470881453777503276824282212882736677571675144149397288466063817266458611852242018909927237323842641157673406803630887632360232576204447715657310321819347603750984121762006576704229283814885180968)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [120973865570073492923850104565725016530,949349288365359858796046491195067525185927578646044042401235106139507749239933461658603762144,164661093247040131575528152359636468236856986610958607717253637157875936801279]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17712411290019621145231495824704934916640487736937758578057736549898899901006641020832097990730471262235160274254021341876552603256532232232386413081617144124209652952928348425574460369297632507976745429399747376931851130559474565577488893209196988501205119977449352368817859631837186914749279099691799431212933803612565536443428733097216331821710539592436258172716390225963835341722492937966100173501672466634079340456220617215631426872781472116392901380669523864657383154455139450743238169359759199845332170453136134492713652772624205703680452458849869596340730750274229882967206222781653084856395931411233577101786857266232072027259968362605596372544035390831117961118962983581577647755354867198933819616029424149527419566803030412234807380860610010513180939837770218718306404684877444732384529324968123900581900408732133653560261869092499803115516286505392684535977526808187465986256740469018299846905813348876726928160971734097737420281016435034965316585667636688822166463685947245965871843153488178905660834751721143794986779317012698288826920767464971059261435740006305175218396820948337290937331398040593307226665080253648758850043927422815086183659629709380318957582565362583933522021369806643270108105840920935809492359288517722937807866883511070510577430576336383824576962498144117575327256891423225796376864099048946371299296689371379410099441592265257976780627974996436092501777673163090225641773683975189347119529894106972019248535565285279500573614054005830253793403417239410908100528016928133843816684530083543652793747832564666689808982996095904515590877066150529328290509909492272289538414180673620382113376564906189786609531632902682549042748269143946193937195127168929432055922617426783314014109074071433877701201470310179395811481927599469914645799214084062885144202063915182312770892209825269212181009756560833988416447472477861292409203129327889583191617898718715032104719636154197976524561789668847119215647922366238237812947159649553827899992714286790199661617830836396483051115842905366913885503877746457499508994005851858533867324228693394495827981420766523505532941361834773121798948509656624561783422544532247506270172478594624214309149693168035970568646045349633681632354150159970386687691352182189471314052600327691812962267580541160568495749131508540710211429728671647482503813399757214334189523479761747027225300061759660390138743335329371051072258481557642521252813374110564380586227941542798879439632233225670992388142943838686270004731145584881209466267832086986105457979998683918412210373783614970455348872119310314265544488562368181204105330922109115457876539141659850444174924140409819037042211418002415299704047210781919242009182114228408574034040)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1780509555103184938600738555764793391067708,299850058174499990204527206,299850058174506587274293863,2307798319817230951899246899980,2307798319817230951899245884173,47410386107588572761522109430045994142977774080531095709004573,14767317574471860397937251351671752,210377888045741370859795402,84776373142441434524931190434730211599253365994490,4463129926124485505341733586492748525770128054421930783743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 292353922059041697809764512404880716159123492131634262863870179588655985971710332052115020911748431238661723628063742977333432542621960562712956125056923581403147486465237740752735442549227894384628345191962292813367633020205887973689575161048983636513268127189350368756144223145700917037463186027393096311488026686263925545198951106430414015482296414162211277700777444214104959686401727638693600902292730378054931692822172950983371857357460149901779363031829935605478652415486688474162398199215574965406770539245144397070432758050136155887936987994600618481073291836979077965272823563807351788036701928914319582209723795578010894094625101741009259293289935648406061022166984598286586328115622691040517052407382665912859158225702014124206509673133161736525182434519164743411288070769291933741900394608036439105137127660190647917731690711091871935037906150743535322987124835713912165989513322996755520325961137039816777042494787498802373231229378125703452467504993981509905332156617878094010937727530086995693681308734509573495025507707930173407639672752986229188984775797208731165068841845816393829007590597213221058421895951177682395584742206709528024484954571923185168864038029571614386241401417392725866145470364729625400199221076960649128039126559834595561516882312666348663127858385044008120542908015231314594650974149784605073366336864730846690957569317986197817056986780286719253709712503696766400605746537309051566870920899559982442653307285590858767571378319971684822804668772127953555425456449605664786667070259883424441861455049415958033754107281082747939081633282170561769838026288192940511392147111267397907282301784893065213184509256768184857079078407040903315458374188450805212681409222531042898697052589904588801673506109818186021958726104120829009707085970923611387062827848510594003689138661762871996481874009557218304218492962273457448788611279229065408659987084260237162066199808137763401591349904815662249097269636938758251152071769340309132584419616796363150810886483885072769779208598549111854214626248213765199556352457817362597826236703789532475299314936850822224154860759982635995128716327639598022102554109702855142033856333938849209265475321781677005607957116893234961219855378553804479948818965391762458732542624241413321869229368632500929392018298179198445506003813559543680497120213732806211461478502715977392974774447188542392052360335125803375571432643795427200552121864882141118417705615382234868439408490840098050348163707669335423109327795909042285560963257076864274168782035306160887453761897717405123281381675800255955099177545665857268516430827830612502789009357843245902232255812640683608874369797394112144397298664817378076387466978139995451617563585429007894595192)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2149287585599232846682451489833,117650795887628795909121252493767652512,43593074461146181715267488030258224043712703294097232429987179,10972538378519518337077584224665938873926432115,15903211780334012134376081273009606,29074608868498182747602,978826479722982356967341085456282894010702763298797017,181851521888599664812459079324434403657139179728988256372968276465756041000447]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5093760280022141407629185834585644032378295966443495249562286930397894700230133687687732165377810313123784645373693558734756542707413579273323596948712339433786231271846912205498538631862894738316140718909089019175285235696637247400685965883674740819389824524481074595284641308663986188529817122810375984413673535400553351888354355674856983385349419349934286431897587588680488426525587091053263494762247782183713723122034839628446586167262381061235475068199383432308274873512442019656601390421953089111439674931360327663465066064630967702919208640313845762411814432156819214081468957587554727608883592621767380970684812117982416890648423381666839455189659995721665291944725963038304004882978782536718412730427125373149382403464908855295028841808840802555854293717018557098853277286080414840606880463265148117352148017465275980464788777235311861027287932072019417599931875282262094541045730868265356494902787515427889168130386904967507899607119484673920081903845834801832444195563750634770054765016919115371335248672505681968598525085873029432676097747669794572151813221017074599071745293115998441812234782922295690517108490988616537517298908835609339787123124049687900375241807607944999854487987484389569643674839029496156094564479947749403028588887365678893234740805929402058291927588808815742820861005177865154924011322529635007919577997060808261826154486505212639732066322924603094629897030181187183575727435034492018547151813470647674066320908383350375846878875538582998349964720794840672729792762541779247498573949026393122132330324260830427259460401973920700988577904696070288695919201552212141531939358061377920790731458312835608087111161563171157045513003113873094529872822672008603275797903281399570454828263298545821969727664065898239588859531580713350678283784886742037375975587833562391747522912765649718368679807837267765362840832183343052324109263460730783693197179085602937942994507861899935247630216154249485007784535587962727231595566512305630884360245540539944643117042281783627169372299285483474477933332164035122370222284332945112350552209305426212718248631346007354431365822028773217975010765259532693951365806928008246664023719550968094589422754668091051808705203142230221519866951732003815358458654564638169101086066208056050295277328096252241853440958796833364637429280006552402219988023582432688248295250166361504969003508386260003556031611540752998839536860940672266782879916906880240093187224311066170346289381553035204151499459266095993970273265127199850916012594998272609897715577478709451836387008626280300351824215114311743529447014132628731236714547779868789819057178204110186652144403854044977445108927803815389037459731467205285133392855773648866974699118887853474532173320469816453389181737394728382730716841981)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [288967659726572479690585847,288958951782433206418224984,299850058174499982415574873,543223976638298,239940420556702213877795582468715591520,239269558863598366089446624063407798113,20041387907849552893670035106117475,2446452440215818051567287351140,164844312875151818735133589492362327915,36454675853984705755004,29518375677939464025982,29960647259322869430143,290177471025944637277058944,13114139568054844349733741322330134376143370132,4287675356092544917,17217166311170768276828144778645938512563746717,288963674797513595832055710,288964117519351558617511840,256550171935043689971088459800204490661,73780429791458155273515108783303636907,288967659726592277073901485,2101743424854917020933369996797711448520627,220050179505673675859179444,152212833396269340876765866514603980725,3624938699202536194545957681078,66506085805852590798580014208523963016302354118583,1589920192119788418016951019405700812388280,1589920192119788427688357576322734210037689,15077067930208192223593474657494447778326525882,66506085702396114996452273164667393335585293940667,1437473691738930682978494520115981843642300,1437473691738930663635238594352153471694781,1437473691738613750985181537001779295893438,1437473691738930682978494520124778742069183,183448230735823941005168905839601661888,1437473691738930682978051708186220266993601,1404806584514461162110127165960597599893442,183448230735823941005240963433639589827,1764144763983308959671954546009923817715652,1764144763983308950000547989092890420066245,1589920192119788427688947872133092915689414,8118418677471834310760106811129250743813617607,1764144763983308959672544841820282523367368,1764144763983150493675519460417703332165577,8118418677472240087717289399662300743176959946,991017904559175289872400757024778116020171,544817854921544423821967624967166758995448720661985228,1502831170842971113889787264415646135760847,241811287485226657859712977,286546265808071318334224339,34387865826008917817302,13114079655758793593542636891650184420988631001,2911778842984184506757499008986,2446451223467497819668452915169,79097341804316843074160518948217632739,23853213107970162070365619144964068,1109328477035003517833720346598,224658030994515035282013981808232413167,7994287019675699461685656382049243045274045611299792369661,224658030826076598249312229246968182783]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3174341332918915951871408080281544228908021529029564400503688505481993127173982857546309615870764284209696139301914402446697608495829013912023716239417790686138101578718791532270057748128092780679352429972276909522244118715232215972443804750125146758438397018101301441144230474290495068635617775838959321034056833302929258762245656671143464234894958136696150104579818749523496372647364577446823045002207753663498495673859924324261809217738588114162284424149219091252363788734937610785569113612578966543608848929804138154918175697128916434354040221709764079295372211049135603761452853520949121520285477420418276014952677651443353387331823130715346528286803237935529040312781435643241478457130462938253772081741002979952865092182075454394462957743597594932021371135157692917390263569227898399579614979660860631804359125671878683155116114956879097325991209346504308438489314455363565094113362826438828424012423241602894849472405612961956967902829190805738190931694329073773406643957313972105586263634588010559715273730588563942740058138796309424160811775773314017144812382776825885598573988704865459567525724654348683956098714170332025256822500269390425793483338386391492113728013832000870723012648786321436101425800927773479288161774003292139064122835100697310715200901417910073927174312543156429537110127840767381627282668813398135873312709212726917108104463730847460244603692236437449618247813083046534573438994095388473117563877066732031724859790152256611241349151636832981633563741121784533646335511144460648119158882485089575187160672561641968243377139526077467573814180910158672807117701575969665048431194717840796165502016011878638689431211806157087726871688756322094926226906562395542109299880761354737130083010337701344368224096394474841140021914562888273800259137288889637649398191898156761204615092481080176863137846091444260300306079099282610476011959957984635032305070292362989351254205526905113731662462425890053564002186450225306768491301924092228132858914942685209806144214383450050030895130618522725346786263890926375557577085175830420843509883656736906497885036339885806745700284100816688944129255898795604583114418386432804655074458530916380215678572139424032868082232753022960968391935633373399195234306400947585073263452629743491243457512310759349678277452594719366914232165138388918777639730676447812710213892345221209603158264549137234252279892688883136560838598123112365991808284423689539362011879913800681166716591348269299247109320054717251197106539056022196440229029178419284494516215176037944315824776951427458634847211260015923839998403812400443733836154820560257966942984509016379859528103157208751495541538235769655541564843030873464037101273720567289278576585559848187528408629863523940066811252047819981201405180356704991608600331715115772140464671440778513106520187836172156279834808845181930884698880107243557782338143309661353722832534648238953715872840394780885646942362907062886179864341531848370511701325607529349629)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [258741414570666629983189169,1268705601448154690491313693155486851283125,78660286646,109798799543,299848877636953254110967993,132937566896058796151524306532256069828,1600843122769691009142176148514191517628617,29266761417074447574878414056413955362809125933200719474237620846141520100,874086503738870475335044881823340667839522811276573002,745380825600820977741305539129942775580803778245704056,85142774560289828227735604517811997433649963612538,533186467339076295793953583120946505876202344988578908046027536768,6498478581783949809319688142827701481676704860763161246113,697488512224237957120420385659437104996101051335981547,7777256795007471322438489152150423118785302133916078933667870171915871768111245977841151701629439]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 92355147909316528510272397866204936527190425486639187325861131844616557306760998352286189719985957421892154094046917954867117893897667078519100193234617826831188481625211686868131217679534291322433504080505020713308040317804457144409931650926107257239353410757870736793600159397854045029415787604113809488383989775848110947870237137524903906738732754994072862294052130807791990319744079289572423009638390982770031246923847543334702353086581754120870316748560122614677548080687103619872295587365435539564986993528873366062147806883980228231598489287136819575075780462324494799628308800884696183161692819793878783007223368022576905124288848495931975318085843308633209440721178527257815173266877123989840369988875281844102317819737546425081183676154155078957540761076829329161563869674643622757656170959026017652951369298046688143982320348605889550982811936392610148967243012173838119438352019746730332010858854788842200317149678946444864403887776430349144546939161996404332078766513145014030989509195769732020030050603582220732423306265307473291699337265365692573524675132627309973217087258071682261222550396457233088365918656860962991846322842292752323494179486058963584651473338792918746991032343963430563795927866350926662308948321995911846308359988973847770418021101639816379193185408562830453526761733193139916870753436739169937751027838926540816542754312818662503531474657996682162199611114660015539884126959598408758331757089669239949867285164417670951368885519443042033573487194330462408039534253327646714999495232121590265472119095985923385864273764140409843541673565787112580142975743068698004999405449001482529947025628365261179693454855604407511928482987247072031549527535816201641455463487954665537631500835388187472772040205397645403672411152424249831916587472177998572887119575089189875520110455919967511350670629808780870478518340954753103808354147786634142502190810572569668840842691508166072911811883236395282517990882638626499262656835798973409355087141483723419625523008522656280248501072062063612661375488075486615150767764820568056397213551157057893341724340006991441243092332480994178473919033131625866270044768126783792957257165834850426878878301774956998612031969246011066410333179422491573943649008184065677770048838758279476010990724017810296214935912793405393177517261719573681085574621844717148193090958845028545997413939145119007444001190820289281690205709870225457036643170999982010126859091755322319423510327177617081937996881641613736016276449312769940477404720780114361291247613560672488773344415733358702863471298057781727787145022385987230658790307382000184457269675712716667020205685690475162987873836398173018651014372508068375086083876159168194083506862126641435149829015410647660793641171177510453426060364960787556612218237601234826560728)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15057410814473197774001800799104038420262629337451973099349950190382573399630596487917,170161873994429165339270841783045405424,1437473691739653678649424593106091345394417,299850058390707948902660860,14541436274053201702067467942909499154259720957,154871289239276690745522015920269441914,33650626639592241412988,653421241829738734161958969865533416225664,2911769173643825057766522829697,16227730333982402643432837671697289,275661653210383425508916120,17217776141041113924211057305879576764040166300,90988870312594234023042946259324808544594958892005,292591632992110981030722534,141773777239762424962280248682949182369515748670439,9514606385564673812312967154149990059690660157316596448232,141775829049932661041799702933400801862120188034037,1822467788005838008686601452536,2258264999701097305330195512313,194082054702085134839263171393934998522,536493144516471059024064585495672693398873016445160513849486687231]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 24461056636746274345634575601873469442823674913438161310713274352245889591311282668550815012340154617815458281297421625358392262653464273321378127940372921579332196024097212077352013285922600099957602444688300262662719454312025395881377787312012042401635812611799387168588137127508473226749163674969512601238806826129699353650274791292314013947325652971933835219863301649846003781220436157845965878542223294285625753741398497055752302309649888904933015580296710204110893482357867964913729925260742295311586633575977543420195995671018804875553967490922604511856952904069486242675911445235030444930832368983864384801104190711113786522976191929723534410017366202939002675250002302032453234204034114310451031417760306378303315012918201223629076350806939092390536200004560865410428504803813197325717853888584929101387166253801549763299016526510963236890885945795123791509441474042935669178742768270592508663219580529960773550679178486020133366466342842645811927291560396351244964373710733708092186123433924161248502368159334387752948312572508037419607681261206705048239751426667066497094789671813054897450541943505466334005464232027000943568101285833611008594140393350947964035337353365949451417224016217731606593720755508058263440618328137739131074733004811742431251564334614577038387834114369691523493703293927606555975736633403553711157979690641661274140634102161609866515657367772786646696636979972979826177026937494897970219069328296685000376673441464895716553784583056546277228241258541437261939650923289301796046562692397669909851777113821708202934573951100686251512012976987802176822949333778388128910130935879320368348133561243430277421742652718867732378509258805391831444991676701731060773898597518113779888324446773281855529319461179593386654822085434748188019548809230555906821178024717538933707409659751919805916629128297970811101749170142280314668315640182600917484489744302136227523618561305741191237383178711427531382225776887585532886976699735834438819474739431776871765930288386034432487828462928645462210740881346651004254627760976025725766823700547574964619095493077667864191290081851762195846854777291998800620789277934603624977670742675435795554898398442294052612232925301155389568674081245237370299916999513829986665445356630444502424540958182103866469505227917172540475705264927183491619646807599261407469256429772478985111672963984954738940004415645283355411864002866264836765565029405507649388917068355875955062019753975085253886452378573469339339570075050509988631685711923893682154711980598614853329771597403454599732687192880664907596904106642800355849698328241579463044432795767224279103796570541650693128432015259918545204986037788778257474405524952689458776139734448116364653111244481597067144428036704219560862201493264164945361775893227948770949817699837)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [275664605211799976971320433,299847992103104144410393725,19959871974105394890050006848650464,6277790244431640858865377567087119307384993669845971516707,275662391080146373890981156,255110209641043477331000613,299847992103104142262910306,154873561047425342551645325628665118122,165507790661896742568284261055933595065,194082054702122611539671224898350890427,6081541003732583441093678724958839132835484069888447102424,2367223060953341775198581636570,108725059035,2205150711512567856551867634482050928688604,2446451224648341848697612746205,14541436274053201702067467942909499154259721694,1155448590475324392377483730338980751138227183640002019,17306369291963186640905770882127825993426419177,3329951672303686413954912951513908505865413560327731387725957501959664,78929206834533599479402942915899239169972032978420,162147046430192502498438991730312520497664970975498521085836639045769646248592565459959295]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 866351128007139365145021010555806824436468213388217033550240879103717371689736943024298070254442579774858988597589092738868356028152805993730136248236756322034042363194065259477252856636276877991178306329209116792837125014455461225484886536050415659584806761400873072066040590279011346928602432177498573467113486274386669014187576658323845030853654298858561832234026612724694703893233242561283075173399699772385208793610895807795788938880859730353667533564906458509843446731676379831270622394776450733821080124253969150861554228919063324701263792846674090306940774331984034319596094669071329317807729247971351535578262711482706986649394757372308647980086819207005868815238941051893092567498313069075003766676590912239269624879184754256750772200462653912344618368277291571384112530992503277947900187097769328638944721747438366152688164569589330099008384755661435050861229949901534202901956089915196818218703311920450035387891321589179934021795874590872420998722208802567638871559071363278617144172460637910918604203565359021266399587460317425415176673641056665187861987831417197964136244306255799896464664572475832555505650306788082890305048959639215356956690356362093733214228704446788730696887269381060857024471887570685933319412779342976304943076136581334401925072951593348550151907289209389126159549288298489606823499935833694855624171521102845486363867502009365052136411634217344133287842116308813211471437595717997154389260336823740021422058674860799104530706500057645618067497858742823635911064832631369887954952003615287654653106653811954697012070515711064010405450012744087380295184029485439079998708247569270080652441875890631715022951153735853250107880946732027401729438295231659150370027611234690868398201992758544115540091734406003921549637125514780331649313981261141002306462995975757029226900639732607935708715318644520549437518172438350451945353710413201278486179574278986238674589975528249319462833150985670747457968859589858314950321012397863341002791538459341678312135323811455171916745370110909519439114892059990085608152292471919210240396127235120035661668759050711323461564214439308049276145036844094609507581045525662753927131480219877430524767407030836454102671795031203180941712006534231040491824245766271911961188975437164806988996909662305484126078939111090462012068628849268004109515497355134373247318314234421241522110088839636885704476553799746377182983275175083517836169054648407511280518929485065092058587892810718099822421369250672043347327569403392000204999798931727409690162733628323253655062224920806084915291087531580252022245807490042503827861533963595797963244502449947378904960828135215073751510820564213216695382436467943747333841656481114313913317162473377192715075479706070905580784248244929295022332394712189484379590502764295736471517047306694958668161714494973)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [18905186674716391760282051030695486,275661210488525656475188823,2258205755545390260079846276698,3235572111908458062016383669464954396938464652886041265423661576633975,1780478317595236654149576124407204200791672,33650194223650679996174,23853292336129724693519632208969487,165507790939195311368209442633337421599,11419342833300327140951480471533534078157700911,991017904964714564985593590406022422740786,1339506269761682944482130079182133670592409,10393388756825802827737207656017046213616877554,46807661627594024700946892034613089602605990349955479741087743]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 490062887117738336013896208416796890616950229417421218212201994713199978716111191251425378465748343611439424418443832206250092008375582988685763076796153370300181974276779303342685052550926217318123975898411625683242220679120130157669386021276070844120842569136149942809970654575460908526605953901388929502874382241655445592375586828436132044188719689169288511295822975517896075729393746588585383056153439778588120847897372929720122270255330262663758250701417242236044594298742729923380676954364766797738092951044861137448860080579184908376321298540158873965730703096030061075118653156258340314030808293168837781032526282128740093080473709268897136552252482611211453830712620163579478545908295307170723102684177847045417128736082642652690815379741774562765723362846586603668519812720442861551887320739158604474508484387482385881292944233800543476210008872517456007713455308064822153159197715907811958925829085473825929456918143187376293332180746987844419616177360601912486262400166804850453568348795296600145639265177953547513588581149097814377145361613720803504008936227634997458713146259206041236355612488719660983437580562598131480030380115997694613945319988768178396742360583388359048027505835354015853954910224487303573031684365341647561658493844413118918995790294390669307696478266205510228971480113905646466792714874697971331628239286608221050211347725782558524699825536942818429398295441951050283283816099938833949769684875006306940059352880988590236786881080296503574990453415791103918079697978984513321274163467581155195479597210636370606087065487860271053644231410538392086293957347575368753442789946413509811753840420998616536478463301253170087327086350623502911159267473291716510627928818574051673877765157846267051728492875070103693123574936909841263288890018329279987194874029417406381306282461608558052351613114109350252617560447513629607525066425281588741266020042138946972505434633785673911046398266064266947413646355867921269763214368643477298607322919486036402307977740371433400371146343284265892064525690456964602506876917697298075973241938963240626245503435761556698204047605253380003433249919184442178251286596311156971880408859989939788121059556804679602433140007782488269075671966405025247067736448464077863717644980800463314487460556164001134984037702626011826210088120740467952955846841363972088895667468699934921665807531657491221096400910859825673089667795908131414141002359408028353867781060587987661411662061698435769250268475633662256437631390131278183227801612876685308923992692934051532262854866041996172420388379246373082448112394436383295172327050503160396561378398849349696163644031964688087669869994984796552424878592971746716457587168730438404690711111130762691775979471362804628227044111736597)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [544817854073936398635589538790704764835569202085708095,2307740283406265555786200924544,1437473691738782130173337462553232372089225,89892744084584093133331589953487295930612196786618,222564427350151037418712174918152978135042202690415252991493983243785780543999]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 772546300960278673649572157922930118573126477666843769942786785681632268563692595845940715734295971406010746120158216761356382967499605271837630877407139639113262866694095813832577153239699003755321065100658771882426422405134300080789277591856023429658277699194512938516232286644651850044287172001666574438287901554646393564005483258262037162508852552750172728111543679288294875001461390016615968402112315237006493683775553442266868819972385931338777346311116946333337861485839263764692296671220639060266504214994357314800887302676027310300671944657171877535457382287836024603667333754388925450196531418323705216201388621874832457123577848818604195320656489109012013026787527853896262173332042978018987987915161770048000769577441513033927284680331597942681699530659446347215996480166402918138423728694151581426203846015285116346709476792491618442774910259746710792841176945730690455034570699626624405170657975582665511037611948246287387954507387078242786481885273541994708053420501767373356572992877994557640161748426853820108967830494356496648217364202623906850289417807573065279643581902220256485951225269217574469265332471786708426446938125200160389705194077967339808370728416420071707672636251542552186393977825308193542793819601043233214110584741941551411653731721688362161320316339063509968995107208371366724348868440332839168192817477788437101224895881550369146737010180923556817557530998221991850442069622111338583626630108668020096573715983895825841875622293317958951209911025150457550361381900441863870651327170671822569542936571279785899416218327119470350518169881614489230532220044727587335798099774774629237544646309163363276173149752542231371818954592154260606386711772134863792828613480369716168345160833935920171686021914216306542492298080533004802201924177811724117247729388891224184491708116705196222552937921379355518785091884729692861697818245800378620624842835868383368888110969800814863096754562304050582014015119775010519743374163360451246007082874645992318606399192106970550619499373926645912256403450751756570759531377434549657563334734137772723343844863999613565063283866843341377755310438987481828481112588809045285902762784001625501069170118741747139175867999509839968013092671598257512862090836329793410174255406642959643126878836509864070656626891356582377858507259760191537015035625109025762302055283505680712325889111425723284595387350740055427906080603342265993045361368787997801754549276033055068309844083198614356404246572402219637854156942797057279114509583335933651931085552266811390409848274647755300668097287012741747589453066156684024750998332126279144440505718831145805435052252568809152592231764504130658130156978437411426556265921416896146823619982896164159212334093054217669122172950478441051848312592)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1350404611154284180420484125818252733760134,154873560869152304159864104499724829403,5713825895064362130811172544153754775179813540625423680247,2377133842644592566745471238904,79763334738629818529764328481677853433,10973273476839603858487563331101481165698319179,10973235361887869019827123056891316440731435989,1992848412708599958052383108317672411448280,706469805651732873343260726780380263994839340697240540,15664665297391610540609881576585143079227759344776218758790589373340150268932175119342,15057470107259893086428454291252298346192567375361380762388096066438566119873188152319]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1354612662420553525697251535950187715929659447077852391911398919854223954787013376505498269647330334715705268652943661490189931783790998322046500741223571145161892275688878368030952469022146429641781123497002435089857407271284696543971794863531048822863532326812625741553015148078587492749901141835490965759611389332654365044994363378161841695985332167868221562047764458272332800778625389104343512229100474596783489633892482526119637792034472392366913023803591033345612692601074279827041764818748075843139148887181957097497188012727906562518549855332497168292087325008738543012316406480555368667724296819322633866336149630625271300476881909318870774300258147557882759315751917021552146420007136198411062377251095663957194841366147531740131764787869155830068181003526411031019967807805267123129872486405805288422305095981001220981272752862164103407168261739678881870549245554525763648551717055454378754908254697117734781578420745495208050737333871236041390632439215108468773963480443474130318495633109192353955997998602991134663879948023305299695579815931048710432941436868808807635375075655526696986081274012899905493905045350910051193516217839876301636467625957430110186075357857337852076735474574023412048236108860875382671461448062911466081934943067622082601976054930469362675176376639895252528942965428495550873138431586619511586840632254474287878066958376800767522295646184909659508357462577274240864385032268287546589648521774894013437112445878685742214443660945254664041805394134367874920407716209927589481176161219348907713939956343534515475549655803889893725939894532012447091905222047556139139910690793499185892063860978527054739427033272458190102473341268279466790371778712598246031252042506996654104972149491085078140584142011011950846714638679107861255674942795790749958587652601973255148705412578818727299830681628994145552595778346209487108582346027067113954977578866260732550853616079248093436658016340047188808956165149422543099437645146694413952468888944646308351399840811643434829905994421347327776157920179167544888550530030452542254148858240273154567468460858192549022050631775271115501823552822771322608983096494139774757349358379536049091570170381239270707069120087808269093614886932973018270729338852542343387735698911637137843346567481097356240144378772946327580283656171888156471520367441858957441031210821354723995899548692864495764825835409422211633864553657248594971396478123126384671117061817355089337443467604435806711698368556717204763072322116502149407925764731206479969435087645036715336441391742483625300453596160803147558792155293994541134951470549180917940701662999162414624699793307541372546388226753830111456596544952186363046271000155157903397518835010675178374050314016767389134808499076626226495364350331077532931273136752)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [224373789172422358402547097317426979289588961309228238889928954930162177360975,131805290100587758990945223097185156788402357677560064122898591639378485133380934963512414,33650626639592237188308,281713366740963374803436911,46807661732363966063116659761635288609552178370244765012084101,2307740283406301584583219889630,736401358292071159830375229705812407288279715989898733,2307798319817230951899246806510,1339506266029640339574235558298398503421434,544817854564552796326333257173821320471364965880776191]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 565004791546468611628659001819918200097618908795193070434461335725230933168469885011639837537541806996818516815825233652295763368636952022281134748202534885361225560526123362386192037398468055787922990731325368571212563829565235791389016215904591850377967084902381374276228764791820735846620584455614769115590235858451983331873393928912094216251669257020911639342183840020387639632567524783471369816609941619858657263777807675821698484234360767067854082073260340933162420346367736918356346836889580574402955563051237099974625712856470257346028906869766660507344722002645271014216264986559785082260464958057669175966337637365626885162650255747644326997047325311113743090705595068047284546209082975783828713684972241215759138621376489647973321907563959000311655491313888762996014425050065095681171317667507888997381088325136190925161801727064615943382403034101734432656074842958457314057041581042680235060329437492342898380821012740483727295002134369317998696757493751120840124373275759894368383676104386162791221951631024846245315199458812156636482091853397800564699996726925125658508648181464084829078560203306203807361578583815746788690383005427768743368947025752821584138354323710926185688389770097067488054188244138995020176646768173249302905793222516843299312001777138616170685551969943935668563125913041224762207849230225292941901254335239965270334470536260601914346787624864545369122985800398285034518311185669260897802537470759475982229429446321548894898006804784357647795410293055679634912325854123349517845710963657873809188160598590691239881858722624756552742299485823212522252137976871023635943338148892961442154048237902935991348121987065593847557399396336118783535659100229493230162903037246737137636368325104381395694315485414564558339804418492314316202026987205040125832728541843436538548893921031311165776067909930237269979405551466572955737146488965245243702268032959634832672643630016465514310389452439460651672035428721746064396119828764420543830896960836610399967689348121016733001573207829932990765722715005206554576069057229012976974949690075075254227689363493423805982125901234760638668074869743678925368290042469961160612157454394496316879279029192403030355974514463526119106189880915761872625298371715457313328841808754162217316830877511435682031758860307745437050083951835453841388120012412433092871935502773127563713451921810268770224162945198558231745076307490522432877304076021835077224217776255539214326728224181438307061896982338424270782377210342582184540731645373492513485738005198598503247382543140137932373727717075881874745226438421031791494243826058938375690611932885793799153554829301995674584405004105796668834005533442706230915964056054046950079899202414183329492599469927596228382687384354357615523111571692296)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [355441753293967835296646731,7209556512744161045863301258630762411622980117141714585191,2101663661438999345121390696245214035003082,36455143913846968928070,154873561047425342553338679088556427215,745380824351843121713121189409153831621114475613407198,90988870312605533921419848547945204830024472348649,566099772778457652190755218196384942787908446960395783826901321712,770552581017857356616023874276003308000611587096437214848452141208850705782318925498068596155056558131199]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 21430794472826173637399087745022382333733938782896976424173044257367906472605048156380876921752629978461546974208913482283514998387611174960578254379250520028713497028414872613120018611442340798706092821306662281196233185754703221352780765453195530030087557630893603732812503162097436850846247181487118448762529678238647892613288544659612880293561099729823505680603425524027732434886352376718203205429928958666142746902186582641098549955782017593237187315499535284629828903302001674073026823985045227784775323006782450105954398176713013271958375355357929104014410852034384044705047850022045739640577786814809999877087336744536190096794276574580620694286507247462537484896970150105321593472062428239030747756267895232999329761872813599457649983610936384607193074012535332601481409565347516406627942251119025406092999558024539265219394765931525774163833742925327124058319760770577092175151476477070010271085815176503831811944818421692161470895193778240079727383017484629823714925281058740079911181859268415539691571342799584727212331890514745979819847842380731698076242796088144024402619165824529844003863801095206838611563008714279341739234838487348388152232463998978250934033985821181017296036840035717175295858855829624450001420735507786258536848994308671257822094666193050477006129623726074842711675649530977994980124132232665483884067238818973446164353912270065531149080774286975558425332619510323594011970099741489202209059622324349861632815163622066448529149386695080040785229524462025461778316349773505880965430325359472679735338434139920319167713088053230103317704123124458008604512346571863870430068877339182413235637737177349134454286976891454463024798331814874369330029088090440290350099180216230632410486528699509559366492911334037538298344285316644906401841369711008926561141440813440807389454576082356489597381074117151821145077711724155117364082681325765573907263695627303490596019459205132713993922713621520026673996328527350551747756597828030950232133452373256968571142498444265363844866680077947439294709933472066968457794638606124542837159410543257284659665410442683078279414684170679375195243882174362806646360841794644284005382841251972957270187208542829064360839263103002391543460496792981763913582542978966447352287415704704841970796248785295645236804911375302961539291744641479980119969758947252037395348478267233277120105893808245435723714045135696791364956230909894905819995211846670837098598258402927962913655780519112019463838074759204407367263807357923664199552078557087253101125443615760963314377365024489120449922572414502607493367510300382640017561706897546344102461630538497434914582301500092176523503001179213334423732576558300229248498562561207571078598477354821327637522071660969609180163886651634341388186575130447685748221)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2112593907710072629551039981576459030579264,228647256425191399509268808849381050477,1268724212100528222910316017524189025421580,1268724212100508406197395450807219183307092,4463147860574222396975945698322355085991512800309320829298,544817854609203306660958051283260964052533228605753744,1268724213479890532283658135027789200771541,721435580722932322677177504105866777512180515634301407,241811140073452040257554916,1268724212100647065154087414030579341347312,409777441748058878605644843414927288062143612324057110822500223487]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 27099627446813360496531759632076346856163237600806796036456400856701312748980330693255399043826265796295836026793001016543536485288035917981528388947101800750573164994145556961379175229642407140160525368504024502825371034803580499909950178347037163231687722616621458912628486805674495230869903943806506534132372941188875010542157749611545526370160363799759944865190469831930621655971772576807375023508576630285590590249198083973522350409290920954537350567109643619775313106696427713653872248919424538722592755345865774356892320427355639332475453562473972176302299876219459346593355865839099933850537681261204694187499668988018523595854960011618095641881879487536683342146283032470312377673974637829038739468678903658932308243408126450453573047117166508253875528654451489274728873237187937209672616205280821776359044109377098519279744733117315422730200225333001512406648730075748807714316506122495040723051304894059162218822745564459146163063898749399992547727540849532848755159604036949095377602494563436970403885758775778833985635103394484253387878081032374507847323562508142006139784559551035865650696870034278480038475979588397613832853052197671524334568611848363552790781459170941058034764462023877883977232842071391267743345059173764138234214230637659903186173604530986535458100261924209519446389897277644898579575887119259865585789476161549365532687465830133183258742471967955614137054930538924189735714772478024908078028264503903486206537478821583167444098655494140640411880839779295489959070319748871483712148810039205432344574250021670942357021763661742599796083615272708635356250129374640198135532476314577067414108111007375826577394799026386905232875437609228910165888232761943541370741314123888897579896941046859186196364724649258126797214795958828809769890090282552818137027551774065944000189023893647117727325382591405316729188279960472252986964349280475835050268869561693839480333475448686427889188499960089889470498622756650792676434259439870832714951253841834871650744479076805418227658317971233615061206887784170715072124518671390696339085858987093937377634701641270571788426694728432631404070651532902197611130779706101577483440436854484169525661282569145097310972936979367508947625388997842786625064551650028807538933516346085391958179781198825939133703456955010710051747736019957398027479336483692260312625379353258761883873262848361706458737973898660230998957146086479588982341703418393472384825354563337100446522718579863381517234404360352763642000684385661694564473602641694399677473819710121356871417321978703750892284392831892758025094862422766717375935687265132241195777659162631684081753265913811326174621202260784358255687981950751758141168618038475255062809250230981188773193432151994752904983723770244)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2258244445893407950330778667535,1502851111696648477577416413659099065371208,154873561047425342553356693487065909888,256550739921752849745975264750465403540,35273904087050425125694,85140588793235802955364743055795425154673106209676,129357971318349705363330450423425101682919334300616,1339506269761861219953428186510090582772735]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1082023986508095531104585650241825845653257973590996462330404432060011875872357479925782288640486674652067738282766717103224265821923253560925006535171233351887384155088669641880728877710605648785477563956632020170986429038134355831425716211825829553606355201470449415342071709338262631858937109818097525476682939460239038935366162124950443725900068076627532527663999785261204278421632450459169222153919346863647089308361871971298823284867839284717701210255211771419769223524893760817617965554451484971195057592700153506804549473831206873123174985274808839845315436076863681762168249493956397592564282787573553710245382067589850425140840181902574783079214985506725680576501723089826051276099448917126966746188629689960890023802766074431460659063696943825579783325349877248022216914511615397061303790682201136507563842908545070088656305307855961973123936112250061127050551894892893982618560174707230731849517154786673168576280993921150080911796627392964328174489633169636156434509296492559190036268518202066288925032152609090776424146363732403430916217491208529653890854260904450053564703312925928115698093317974890597991610044792005002616688506295343827897299425490897925711375632881505983315649452379376816112943863052434604617790531533834701902129295602082894328359554659104304313128921874238312885341142933903143941627146988790456613613428694332176742091944040424031131930382404417296272317144483200115134457857070858443822741623681372875046799923017044410872980328949016137648675037441506509495987199677488030418610062909149785118414521970162556952446566349357767724577441341554566678006547605283082116742338513210737394793064254498317946465626472949907998746027862694204511860916608880166698211289440296956453200761927000122268462943351317306444157670019989552191962685350700986156475627409263366967808302490748849316376392004780179850128639087609588811803806399251338023031251154407266706792844912008003113351708872164214165476589770479644695849579183565023004426338330450087762422719249997321536410441460030483056887139196003989502979602715773122992818384725097685949217981035242562673047807349013048373621764794792416021005400718371960239526531145992099027485387215791892572232766142147146939666105183647599459753004852621134958267540809881958652811117573628155945063074463435291391199253624006104977761391451798181187361174842128559665946065957875002150550031088285233584987164900219857725227884852514842126221602139306774385755823446090340369454985164578682645344586001486230592604787317904312253924016615440534685911632896377944396628308543436598623629991040365202691122128507157298286073580540415410532862024432497006496196125105875549026826508958496033215571758319928404880198651348986514755676839646900926503668240705261634790102781)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2307762045253465722875233586363,991017904964546187001788367644561009691840,2307740283407130246914656062801,298639065761038972306574753,2307795895176414932492125359615]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 21757635101088470808399780631977870478328209354094386933572335719936880751766838073840218580829868439331480566934692012734729331337656488079725776796057882093689601112213559198643093699584086660781725214310465605894946151089302405898852002856216309585408968306710053093802224845940787195166177037457051998973117319759992098952243061860845882439625553371546211497658835573204527626205006566596994264238059605274531236996669270212127532306218432504290476780823140105175930121334652491209853098885216321456165771656452853473098254904705449390775740358059864611877700990154193824066357535395181191505279434954702736298931299577316704372567148471199133828186021351564347465988902017759439767101581173091080283591189939511672893943458647142142875282059254908749555197114664098912690248635193171963771344118831858994811018871945029536504486679646445331969171542642491138923424628968183342974265104851880731762136852613956253211073400750173956194375808043163143780085889226082878320432194710288171348961454469612551935823413154781840338749006308892107261266061229194010342806093696845575759226792677273991303641101341259291161682016370108668211503058864498127847570657500398994904341671262983505838650832127949205902547341805214717492923866447067637205933647254189667077190943307607547393579735832760998404043353268375906876041108021030665974846678453441445023457893938562721079200018053735431383512393226182679747622206663285698938795304927505874168159923467485933898124711546450442972716556248737895357599346522986261331602052287506210835906578161367087335096892107576308692555785588075317064002694460357340031975087940209235216586321285907317501826651100956861457011818926723078424765194714986827072998266781556780062137441651360700014903238809199963754540241742233656232172011016942705820690458467271416018556843878144631484915476028160298302067152232010240719234433382616716097939057833605389392562932434256257476550404400751195884573305730224914853653176150931897700605163698714860621788506342804038741737209983634970565686143130366625053546054586745703984475838053923581654843159812557797888232973590965867280970524995227849459667218611253441839179962312593228444377307352602871436417622554722838425609134628059012324566843498990855744382054219637579317967691274355100384952591832443025679766865957025702117755042363484167660945184017655020476647255576659457766067218030248286038293136237371110222515279535147926016393017251290683153249274708140499772388550140235897575285294796943011533463553957737100456163149558704998820264958523694098634840557215620568689349103572881719394139672196409800634553933196339895642904219420281702338450089810080495750861585866064783179487245659462250995644825224019113435805746028451778556483754545114746956819984775538020346)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [281706577564173226031337016,2258222681834886373587254922818,141050965529992977484345898869534119794438188518984,147263507127399638479114919265928500342774212808266,4463147862401902373912561154477122515033187481823410867790,2149322647694772707891947785810,1965591925200227178273651910850086107827796,2456371678336679594406358765149,20041417615987626012520638660726374,36003229823987888628921397271324169009544759095951774738852514768043069038,151546921175599771932841249385346387794,235293071152584548433954134452302073689,16102210724333509682009309740886179138452541279,2258204546619570645450671574895,278079799997522262062485360,1822467788005838008686601457530,682505926627908319689775662799137541960785458362535859,151549598602244432165632188983403597751,72317803184974339892051393049017624740125288147497716000640954,1723414449649241340946451845059,436104510304436502621586948307400221356670390586204022816765267927,7945196280556003857861686183653726799256467934513522429918,3208867532174090127721401470943,1965591925200227178273651910858883006255072,406487638572643307562711129419049447474462452162511214314472689633,2367219439636569596457931788259,36454675851785141473253,288964117429286178174226406,305792752120556591545898544230803037147935182397772900608763092786917761503212,11017885855607955172953904958933756924944535538,249703971382065849191420733946164578230060036978963330391520870915874025263103]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 8867324628295320770843405675381403871766888526016913059123960911893373222090656395912419792427355519491572053454558522734657393155577972052908948757062955643545648310871341215697266808677276754583007014753146450430990948128679248545706141976113884657300755037299756577296452827615456487571080299209604554533076630216992704917971485753970941856028568798633647852782397878285263453873254680111132641902774384072494250278242955529483479622492237045085298446129915414293724801460790841672406594926101169660822561345476446849067929058334982986029770961488515424368899745893653460037129788823417187662552395228491547131177578744615433928834801834385118858236996057145592153497422357818850884780777409696995243410371113885899702589408408044565189821388694234031090378216395770200643570896447944756001593503720346074090282142576367808228931495242531097806565504206759380576171252937716164872203202193838124835329797146388828283610987000362939564695153191411193155116701908246227473601813314248689449047072113120008344157285006262466949979174178559785971654800831039149472371378807839334175290746157151067488227531239248939696954891384367428694172437224958203042990237627690816675647495922645585194631145881095828422176057545462679842716001383734858405666093590231560203297593848339390151738387200402930703708885564402680773303366081572512194811016772004290102430741659985280289322809467465202289372273748548403480477679022257046428033509889973224641485541357186762775237557775211030612266077784782011877374687901163234233433254650495587633094411599102404258813601760702739500304082570659788408676443485395031387885453704956120955636849026970889640707256186968492450221501537386533239837743251556094829504037132845826190165604559152176661946296895684497459035901471677092005430623344643004638111006110786299433120897396151472381989063734451829282038551040811069805311871607165213379516345964408562588971705532122627100487760402330707825558823307465924030341737025629747275561861549793683164001757584548579932172922288534353773531835684951488550999891296366145047003774584642465186416755690827842459677828236307932634145735208794230985492404443447902065002845271634771992530754238783321071835132234196496340185683836206376364336303418298237110357816897695008611207447057065417616895805759364152470032608950567353853208208242319340223907925570282415503233437683802402156309167813103094153909620210455869226667133429020778832408174133215985420410484662762363203884252807821735816672839532084550862252216013686541001957847153130059292730050100775183002480083595315054898890261961470759788346317444862216613037600095922439083187137225731874921323003104114336409531233995216014320434184993019277397683113434345835380578442620749237866207369778818153897651823920244507735923435595365528710583342022684956225834770470224481132940363498)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [21501156830929475211964737319752017,2258225100868936677812473319882,4367935946258041844358309457699730311048650036705914315188654594806245,16552080495164525556648185648435690,6057071964931473694705277509030452069830862162100929057259,1822467788005838008686601458158,77540842317200240004133755769761306763174403690021157593108977,7994239133942024228178439457759531559398993663532487365119]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 165323339252928298218118051624496001341777290292938126491425304227879624927573021380986100079772853497077791292407993714617440288465412150676907844726663177596952800666488563128370316658556445895620972029512386009351573916715760604814088837502223082489954335818914103832399324334182202185923451295340497510147922728336086770035012783417669672563687936261047287358786708348371429586693037473400179904039106038192807813060719967031039070846109890269748987091485145857543262015708669650781122936700532608632220163630613250001529569913046035014468034207859064239953336405170624390438399959980277719031692104996254417982764574406587604234700872670951159878814295365545090025767753224626722152702124508424067741459980711976228814482530265229211383882646240001751401723709024099753798248740452152906188418827366399159227830428719748437701083874501919718129643380744001850161110005820448982145688823315667654396711333795185427480434877230614123379910458050378702649810191407358209175890808844707838675738294271927266685737590684447189192716655617644032868690035202218679371296838574538799221706859372061877529114399830504635530920156106119947201256036667758423219910379709087450575865120573457305949479819664334940080068073153530263558912852438134113026731977949795918125118796566902566128712454972016563664252387328491591337378216745949464715060451355061020304036766912966581472082060399414536165976626225330668768984669927343535531407260553406721937031076833532449705720354325852205803086914036568609728486312325945551954131056614569395893246585739205890404239532742719496153663491311336849267417302730396600230276486950845784816674188333192272731523972323058597716845198158755248701864366214773571310860133163048798673298493801232360550236086025783491448417842931869324064867493377285436435193922747460727913011799187601752155493856161415062032440628653272931969676227310577537353860022900370355455234675861517955848476938174887511523643937973728580943405330131535573244870870623627169834302540730805979872716224803946662938765336834791342570177973301151835928885633368229831343316005969798406624585663344814769317325925019882175848924493662392228010196018182704802478883251856287121544351074404064835812004289385627558318954028013495985420178194451257650683347918253032766465930993557844113014559073516979806032574279538116750081521743721633115319527119294632796760532614892485117832053541715776699952916871059828861902399525338459186207832168631674095865463862274500047388925941103676590831618350335006718845292658355440716707201454833542813313307057296883154960269942990516780661033951930650571288764540925527297911144791239575695368150792919259942239103617219132742324408277893996686064299881921792159624918102678101329489945465965706484412857383011228364)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3872421529480125965871070073428,222469212403056396470735563,4463147862401813083817486852701283733309344907967200547532,94640349435853435787830977463073595924979571380954,118755126451813333938191777202892265749302458340072,736399532173249832949252722081656410908756382644065223,641798605570345593202678494498134950786761166864090627606860485590,1348903678640828734194202556746523705924253037147178056694026229032578803088708572,5257564817520898060153605780193282658480871642998079760201220511650806,3343425053976227184991287412953490894183479988568670378044244944933885,288958951782433207223538687]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 4712595795051383081690683210273480648666873563490379033424178535044942805953707015381939956044055935866384176325404500237854137449908734233514342318958226894434782745755545981415224773866234010560127066681375495875761229361907336859519783101648845606545125829631572681983054826378448928442476248509673259200427097504637640378751856552431787429266777322666111380860908322162544223768177604435263302105437386533610091991888315719119362762461167011948575716051811518480522754574491837568132714683549207316859070008676341019360302551237141076806691745215540127729188885822915405887027319619690914422991864302163058032158372123167062048969047737948299326744650158180155118098151540221886062815263316194031114236835165274886350982520085848053026148518123287757777385424794266160411318154210219770837717268805453791144971318565048345794347764365530569241361418510387039594663762527996821379083080515212565363736357343626306566500088351289242542619473618952759856287929767917852456198331087889047119529477694226478717495742025865047228856284596152012369191784540307570818029982748070375633756402221096103441386083735779528582936889188455079189793682514309328111894349861729850303399606941768321294993669579112374704138085857921028359196621731316816350540750394222752631475058534923065114526030161633543032459864258592193488392153372504877899147895023470758543674482119308358298176362646682361272715931163132383058593446781141997858249951909902336420716420415088928775762492288275344915375933339664540823210288370470131291474402970328023408494206751249689929076367177938074388626037963443521155432451266271356415266575322241985239169368013970010430803034384706205345960552879873595952823196335160121566781175039131277667360754026281985729603838031612096889254848418334986843357859443392267513958873746677769443853136929881921238062265236276365547174982623759636391705266707168805733390373438711961416639112324596446138475130692956323727682112922724187501471866942035341201249277329586774282388480294713764401807144067677216127452215939552784267641922471328530453447197075387135847138859105334327676998350247876198308879550489194151900176247955781941386250119759782240822797621088095091769592057451228220516516221123285897585858318856837768985125507026139082464994041377844567954301053803486998913775583194539160972468414021316725874179244049707135264823540358288026546626722297639857836043196018959585432336155270987309252314622400944049989584153102659624896633190401494439337522155864522754602710622129615520120341006389877544254069479076012293007806035833386664007338033279599484402051714730297256192886044762398967955340974037776302229074005638239425951195475936063902115128782424608561019734760481179266756306795172708152168213464388)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [65688055706970554169889560931251903846803821023675253291963503,33650770748151836333170,2456335406429678172064564663413,2089866464451782619200746673382,151546758837083887326799176832523850988,31584645370720751834349,4463147867517291919930948293676230686836039396604736918913,17525180543424707810186376931136900,736399532173249832946818832929218210457882712489743871]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 166873041525205492761515812895952663309570231635411807687040309929855297038310720616783206686423070107554846741292689828436893407371245970909649857399480104323286025549617444787043735043346394454319700631250209936336138495063236681873589873223666761245549200277264292888617026594741082258462642408306647340786071961712503943709759014282600846645903097122277155627256822109411653474192042612019150108811014897436558572093113727882888562099317531245305155098276008494953748568652432280273300161907779214225313593515341909367336594871297570368742979244184647684440511056083017219200843155261075959773885079816372765439032617739974439938245452141722138269771432023285433105990897506141875476545462393963549923213789860259816983097253928563297118224524558027499398874434763337291775226363758758146361105730691505393609638898065410062467678152786112454804357573952619594372212924133746008284090996429612462204260833707817222867969466274967070871563687539513256687037180731763622394780683907951181005640810716679209723069829322978536883311057452481436899849195611929509005665065191463019510812547929209930176937782485128303512189735404964172005708578028411342990455001143267977926847316436246607411625439283965447616360017200990281661114733047763391466147846975650819158152455613768563638329873814859109724581519888757627187680294463678262700772172698892648421627833121574877290861240531290989034723162735437917701994285365200262266104787983409450114943259835534941980138842830359429634929296212504322994397983929774999037304129566248344361769614633908824196865842797305969647525485774939531682504696289842193290274069859561161534180574269879548578941715000727199871641282689775396363806083852468752953485118065522333510037769508327605228950296577709017319036619259697957999095032963669970112715328426173309494140754216837959650813905471799395739420277217699961600375875506155777683988511352934210942734385333132362298716818548057015366283466736456469355760609357700402141743675332729975753707717450747594094114931063526439857890448978121935134141682399161092666956122535576748780655086301118870920267577303994821147713246060924110584269624044890593510217511268719101947854641066452518379735491437412750987543260374938166644751794440017315783006960604345206964624353024574973796311406967110380517123530444996208042118097926062045940774429999059477301239253479270656992672747657599323112375047457501888098146594118650138607849823050668066785796411819180635863891859736756111389098404444831035413659176459806348510964194441806661653714022692915242234245806064484592980003613160270916519893654186571092136852562961894562813256904550731885296456759519478453587316784956117541559170918349327522152623147633785796315830025300053323447847666177435780425751451009648)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [163511108952601805408784285091919976011,544817854609333991042538752394171935108170687086548557,638501571296354451428768270376295983630383563734866988925865645664,9679606996192432063611625354427003376398391177,206276747225118097243744013815247189012981601378215161697788805508818893232047,682518715882353940641166794264971101924104853174769626,45802638842821896068834036902919785362381773550924436521310207]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 5872566212823245148545595750831565151175941843918036445232390775939562512030405517846918603104275372761284959591956276117646615451903738129735804848604569660152519800550174588301112385501336319227467611141070156109030762259826537228139741999823164773117011657090301854569585998634403125688291188279541198928575945170083401630126461457773364221534409797009839364382880159260577293075018861840364383138813016635953348608468640122276128868167043664792394115025444928338338903714462002265059547909460124417937525747818841997788073236143377191093883847579111144337168839603008116852210330684036609379510823929871534543152124672095935007832758474835513649025375577778967732493218304899937529379181339729219383275197709279383348255684817445144144272207901700219627145809557764552835149840608132079894558162052780338129505419856683562459056391942565521826657135489266940646296728804009374022904747979568435399067684486189710911383533612123535544596232966046567988790622798145348565787693258343730037794692497336080375741758183596925721204181018677881290243592885064106302671323414912876809751316282394901180897345921148016275174529051622105526846737419134633412656485744833733900817340025901223133959007222490002333403080602500904230516976691208534944289063269965554912796309212059238274998459024313476800713839374560750846871587133258993608177756227845300086539087703938012504015401013553429447781129873162068557451006197231909616703716182143352364534935873180220036504013393610733258654701569951362535014826517592987349536218259052380256230758597395880902950736259175286003457022340292290613868043623378584767564267083013642850678156433948184637317614709098241231299025306390137292515338952882719142622558047211311769017700746404932845740088972679501593055722194574003761708220299364200343982593289489815566427222913444145673896665456403535536120900122493589036646982011306692866007458736319560795682944302998739728846033960505769769668653632102330691890779648393458062899009833828231280601582388867194107822366834063360870263230119936328848472719216374883257641588591514398769815348194554211195805918870558391293988686400298856537204416633786593559682982635137565600282629981272849145156454907671625979481768091151324067929071342866053119229529254967170092840667748310215681126258226286334728175572788158445396082261486654376616477283508548944439261498367296640143858761862247903916258369222974803483087143039392987111635276351325728169421756111433126075070046245468676194355025486281038394186751040310202678293587766176750964921571453055915561890404933172454343027735502265949159740803210714382640892655181999679375626619584766713290187459015547624524534816196545083441104889803152424014478497878227854329886998666632060201755225924197262192732942641427437573088745469)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2268144337218874883913774684181,10170223400529965323025641491501400125245642947,2436486047491963118774219331945,143238222619064860596122389371681859536367227460003,78929206834533599479521816592184667514489920510374,45803055630716966326406262831314409687482009576834553998432761,17395931659463092747767657412835619406359091711]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 40519801069856205018154281301529766044021125687268990450679878286533667623355582651377567558705388663088389733508892708968209780493182880690244428110249825579836810584652248474161731595360319987481528334670797993311339524994582078665186538503937126967947206007303888137428111991566604326108549703421490539463153907641882580909198913287169400631587312796782261148876046118979730512229487650744709335485250817345863285249492145812241316278947456594007033365968654491025563036259705483949108374046387811521544061067882761366191512327097854082387901807542577744541509658968154226244530012326027532280507330446259919193936453097930158571674347449683977125298407539493927413192568139178104402344061785665869023029716707020861121506075297332152355070648205353694054383064826388650001208314493881782740955537346855521594408345203206277834261268391324824592895915109960504647617925839090631748487464494033187939086314597487737359178354453743487326241846784851645793553725237066966241809666699812233279181031685013372538014394612057541980557516995839334183843726940310098990458782141181172386361112427387538088382068369785603083584064265116302157273424785668809391539955619392400381650476855327811995632908247362321908388311826503677886380017803033639167711047345205910963132659367621392470826628795995439028171866017041294776729699168777566975187190864069672537948244956671213032461051669683934314776556850486614450645324598701799065573405120662754957290005047861715027995936812791178153835175418092129344304287366767296197332338855585615205756874843296159398380281810856544178500634280853003623968679937127788994485230159309690196976143695942726271926563172428576170682412596785084215277995657332159275596464771484614769623658775799621007893699780002611518481413342045430807060959176771626414940122635764045934229095129622393374172242765132403734992805591713457494650077960161070771076147152814945623500826979782095016790439345006697446575759169534465098706550101569575534649308851255087907476011358679592036562400850110531178304488449783009878322962963838091407529417596050240558323432981633300229173986877050858361059688769155388943887185722859339588035313113189191752422238064479542381448355001612539542918544006825541890769192121444775802946834393980560746385069579752302567781269451475918405132286500664469481612425298701684826655934369965029586477064581293307832376952432602702632943442636700060026288179047014124019557248818978730663000830968908473011138343840503383427536985470109131091289060265059836547076131471116766048106427579139949446852650137853218203266596896457890829214859726489979859266177526694935452743129885659003927974611175211572290366648913128771569306646862342354511686713714029641970306424084876150521412168026613355728194424758121)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1241471048393391227955452138055226947230509,1241481682866483824862295644408710323985386,2446393195765972232917345360877,5298036005925818969433432833176998524513084990995884679405139069918207]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1894166388355848373232045499414570093649535052105412698243001204215976581183710529870671901140366194912391664820330428552673506607363789143414289489737550518427906821919289373778062942403197497441059821870805867066306652572793787713879892792034141569163150185448174931733441773353173674389154203323107621883775998167202955885079097327972311742044692983364805146207529602822924702613486969447477439628522885447705472254074638417017092744556945576224518269555215363393415383302611417515473935937368616076616967935136817521206740560810687298895659361569884113826659788315095656781944917805146957328622386155755888534674117882679158629815706554428784218754679927588185764215918491703905305257435152956334037683228667173810509653244871541293135215854477491410614982169782269382672942067538091510701500993550254671386339546375838947825253708947811939099352859502741198994120699482977741909202013954744749075185938417381163682100709739821294574630324141904913624751073652022572942403074903001395150742782856496941910251161237822743627029691109300426286506547774163904627349352044293729402976497670840994072548439801892363915505662186847214912824599800138039280928280180467936347362484693535574289148113703995300844158372692389290578888863181718737451222475413774068216530984104577186548417317736228700761811164583045923142976780534539974400711525040188563933011178791806642061591318121853421410432352367761257303628806770691219382348125126349768143806827417187514090980126676091265101023448398618867436597292226688074952944466528981655958135018410125163315896968619612381009770541996632043044254698927242651876297530137321458275642790887527938470159559616195081534266860175856891324603861183836660129578486790623337120890667476004388670143132901788103384810705384767032178710788824151928692252109152455647477026265905773345378505055778313019092003957093812925258578972083910725448265605151910787294358475242358053075598104374036268895173160949069265043140119898315783415876023753959486001773174953091838048484467980683503607128852070325347552525012352492537063843247654959378866312559604531840218379892223507953646156805162892149927201579510848668302645711396734644397524075912245726611526304957635835899561842532685638260435370359883524688807641278825738821377611182183051936108132543396272832864608676339324340490652328236371885271168778994262813834232173503998874680121814921909384679294122689672894359245457486895587604975302307672644841981300192290093107229151786238803712054940398480992922975676088077067169464288460661654638921304043743039948978583298572630116693079145048370667966353982634547881583306326703710441894395797840821125351883129216972579197509006851638017966605480699781190590729278404904221388227921881942183218746883578444)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18499360209604966552567578555210854,424589996925219365323088460400836420663552641540062430820961574218,151548056990537562552181605404292373891,1083580030142065843537766366097301383110047,2446389566036691823978594622881,10170321391881778834643042822310216378360225241,5203667965068005109150629215717997248380387332810183915182949430156769,27278964094572072266219283427670320616594469058470951537895217054542421489,311221720390796192548067809378791631251554108527570800481029802890990314708479]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 35979074551269485154225461030287154892492093134886211033590639801649627572051997250196088120224944105293388458035926269820952293203340035126429285574612920609222935148842351612451288711526934384176601446959434633938941747411797183156474621523342517170842531000867657678761873197384118400119782131491511220528982018722552332456259245484154778292464797827882645797857483499771266693809418944929428202380546020001316109092879832317850124393598147980693423677782643367795454539356424366330627085068618038984762435856923415589991735300441337035147317877639685069593818953267880006916180260037082771133611442695718176150821880250890424950346798467510836126072124907278587154818229810554648683739958850675831821236946394004490886746278824393476380899666443232036446081932090879545352318467526375974077685277805514653130532413753210202482834057316708412632615373556514094625410132549591240307075325659711013995037802737765478432168153813545006000438892830908160770573153162436774134359569192674537053480522201528888804308048013144291491626941765342326940533160939293801010786341029040629090950146664739596059388414772823308234397177708180545722664832505179104734279480136779039194060598152810388652198472698987790067122084637623127237718524833195545093176565625764840345270581472862968315728391555731850717266885643535193905918600343717228233753043466278961347317538682310660347133399478430555087395484914531592258060878963556565543830484786175424318839742622302335541542534145615979376019412304966719563714248839431141486846023597119340374533588418629731688666201536678641702045163414815603496113994845781674198691464896407111688383685770352905248610954786061424453166967332052154057271771577072537316899342812103697735974280668768392201005499110565148543759996954205995856215168127475231805698958192484823630141443614915641270057111177552832333993927658623454657577637424777071157827196222929977366542500611168067795792059137305137222255112106755755780287971979048310678116942297208064839001549290454927620292037372849927249858147047674671195976007102003711420407674959995673718156861759302030555210687521355795843953524910047429040462478695456297734582132715871021020286526248079004939501175519841178034425578851319252113076692684628502747053471556110334900075729210031584614406828314966908524135860429907655861124244975476988091854872642623570611757907848394575714569046293798053854566493886770565366743698768150708013964748644487778956055670443665693043356337972376036040801454500214318861361213768422023661051340307077643361133727009703345358032430414828031635344250429116172457074891494258289718224408470302923628083294967384295496785706105338980890499553522524255015659255190597654516405876342079310558235877233231733784815487676925325886649840269414641173817303018282420045)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [26861593964628324802418,26861594248302324768627,2112593907710349936587043587103021068607348,83314514616958787284020007604384821740830334541701,736400263414772010374393629463006623832984394420936677,18662075100354957774264725305450478,46205059965765748449755954608472553234659482611471226230759423]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 202710035931609102118335230119480958798211905035729962094789554511084908815775505348976595730296142475292222971644777028822176059541930150594411354223584106070637194480109387343666262355638022553463584998311122669532059989418306043148090903214753145304059141910696398444008207375855767627678317929196263740585424680681883674742122952903022876630028450476552659587678533093750693259884654835357630628920407853892921205730127725387103838161190996160705298709835811372382335747820671261315736302538416698151044524497306195428285757315826357430087731271170375769701250151404077942277825809179323315671336938251917996571618273560348275266276530445986168770405898270486567407477101573991941940719708312758309795759014658153811710038643426754395431494854950332116698319323986762530689341471787792837372683547692580641820426995625136093092422139119325577479965610944315476145543350968970940789542400092562703685509578067847577679619836494760057527417438708442522638000383200890276486714040252241846469030187084932725128214770830963396801957470457790010108268196753563507577709843331118665636354864283727848898563075776837474104129469776399273697923429386043448745926837451951845296125306908667115173066758069663216741936125524383071939278596286838371458328255365859928053918948862682564419100902666966945629938913423084031442043062238232424465434322343692908259682230709815602588114691316389490734570807773198925522848127160044128282443438518818845108756716830141320699555183358142154755215836601840816277347636730125596862175794955504386074203021892060738416497649069099529221076973273553357794991492635287449628057758410576230729321731293998601570824958378790236805127018887619952705942911222747008399049931698652383767489854701992578296300838823869511685917634684549822570014650586744335040314621599591214982805919210251798470572631431107580038045966334700051082604735226519287406201405191352167410864800498076341065935071134589593027953483323263955831874302803049879144118508510781107921423443108930940017769864870112271142905837576215500714166115731329155475628807332910823656772399247728013260708258225067268798314320164181468233952407882202607692819686029470623594952866894566753391415016863824038731087886892167199904857326314060721569521272903027199274218052791735244527166969896322530047394865248980161409313923298480457306363628827874486352086723579111292179598173058468037544487602211044945051400034318386636590189949072894207286689630165063323342726665040922369274113588862427310979559475410470112914279143909877856578124374413435819337174705655209376713184894550522859497459306823899939253493749086827021756660751865338269677640804235138188449844847798843717925454986184513459299068460856055844641292287618759337528428180317088619427779949064278434119842918819423673612165)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [24827501724967712157942657170726950,2278029722465146024750788010094,163513705259497084310875956995300942029,151546758866805341000434853336305787088,620742834869557687781642854981857775411409,3188867431326441682,89891182798305927547957432939754304927123500130519,3218789186375973673728985555161,278079800105608614460678363,66506085702396114996452273166438334829650564767966,142142052040037405710326610025239487224798930755812,164175804080132691234276137239954383082,1802651058704544566252447097067,164843176961165508486948556678875209964,164843744898347393660279455568779174125,18661619486434476685366909957726446,120974352674762467915795543515919180015,2278029722465146079726369399024,18661619486434476685366909957726449,18905008401678296730454276973158642,1802651074939895335438774591731,11062215088870727128869677417475396704246587639,132937566896079358369397541707016724728,132937566896069685929768913350355738873,132937566896079357336325830383753388282,120973865679020679305954155113545621755,1802651057523952945535035793660,1802651058704724714635588428029,1802651065788274434542009737470,1802651057523952910348247687423,1802651057523916881551228723456,1802651065788274399355221631233,132937566896079358369397546105063235842,20122052026400937627575234580603139,151546758896515901943283979933884768516,151546758837092362205946497480377393413,159526264978025844995333328437753831686,20122527453407119030413176993112327,1802651065788418554128132104456,1802651065788418549730085593353,2268126202148556884453267661066,1802651056048177355654464594187,1802651065788274438940056248588,1802651065788058226573107847437,1802651065788094290556914917646,1802651065788418514543297487119,1802651057228805005168894796048,1802651058704544531065658990865,1802651058409396625886306099474,158861650960303376839742662554908254483,138920553289857701157309203744775627028,130943724932139144970047541533261324565,130943724902426166175937488046032052502,158861650960292493850944912285613056279,19391786232165936820629011004023064,20040823339482790274195323045175577,120973865778047406979971998426333602074,1344950783900405075224360699854281920373019,2268146755070514148356496187679,553800246437923485114901075937508414115798921104482603,2268144337218874707991914242473,991017909265308430483256749328225114939824,2307797106906139859645978894776,10214732320830294999825748413532488100127072767]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 11979232782451569459612312021334813192137737047425307855849803107097466824738011320409251532691312586748069277947356845481293811597795505557327336294947995536909527190642335319369139753660854393784527167796246114472251825473094659395511344433313890593889101376890216008489912624832887112966129193162974625094338664572256787915848777475848733649985485485482932387134860710244671195371328786456060993224075805385804750081562712622909994728839501397036387458724349957794647024021665541837972593258559881120510301627534505906424497378075312409164124064032558567733973377397454508224890350034735256864687243995313823287240643181269116513621743975114266169070718481210725044822346954987251844328038483180055055584568155664599858690699768537873408454394912753288489225403527291094677444921220118139445509430300724742815676514432091412048204976949349718398212004216519727695774048279662622448574425661917908969036195622497959974604154037595377167210226615224861309709010607576285414176231628837665396537076271179279716764643386254023241587420049684940528113083865939195377340572633540811358819858188507678080411005281256161558935338847818918308691119573380019347837076484478119326423935077187231500268161286114770778698387598650365584753582439764574592277935416586702330940921977912834535843154432239933366099068404607982773088940129431931806512443859234266981547315947549048592351469407069854489386937732395642515751892027143107275372403226917251645799156915728834876632799322022676128098119833232904324042428394301172449990068852511979372212917310784874455733729639427147533298164514555772095265642718737382641320298038265040325002208758674646237577147363592402935905280165511406740015164083037923173268640568050642197731098207840130319136666769631077393549161750675701704548579309636850018639094560765689610603128274498154798436305031976906126391504014211590541517444629272267435824095621331817610828140075202214903197279195833458826882356035273825821365642189392605694713581893951413047504255734645033150762555285142101493487116109848139453487173652266135258598259753141739898888922617226971162783511353819553706871492774050992886689893403910846897445391867779698011940648832152569133241822539689882909306758018180541468413919669997816129923915955908797639679154687684189294207941460215468176621478614696102122352197567259899515032904685266944596522031822316228292803556873501828977840320577955290461625789165964073330688804064091832408226104337741329885463777971999048619904333673897514579347935938260091728423239828842809269983618095251594119300220075885663183352816505263546312752791166826801685117819919557948462984341322251393901561645185204298289326039020299220326456845273065739935745932424805013048673277767066402094007086780106867355091270534892330439628709413538180652703658594481918996061855686396755023466838345608174368551543959210844867488391421572892910995784746551520084138917583334855544436163493479574269339493857963714160314099424997933101975442985776465183426560947604413287930287391371628454219668697418622635725047416)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [33797714146200308310828,802275825372391243853797385023,27156886279664869729101,8118456825655973063577517051605286148636894039,2446451226861951152898068341595,1980924113036618514473700189102,1802654702750425906042724836273,220050622894339067646206898,1802651074642531410751785427955,1006409173785916620767704883131272326925232867519980957992982505194752638982665859392019325951]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1667389892839069826194958614718160497928592486618311711401999225685680498704059802119769338389130398312899195777068873868549987619053162924110752870107942528083860323496633749661793656893602513221693076487372417461026563887137098245541264065362564084464198069174591952365115862959469845153934459938385678387932576593118815339820188827735618486297529299404677831782633654533891632117683308985285923532032496203370541526249700734930676276856484789490203800321791209468857298384263575933598092491709933714069013273686410710309670433908967217136749748361805094605412496926961259353084474740404442683824175758746214422434950732597647209227703935285910404641113723122535989490854709170287074072917946590983987166433504975294814137901116020614371360432861450185240177800519628326186879199000338248766590061650911080103602661557922547420236003230219035332843523594235834103019561585952644388558014291415861220372886310055088765807575443107171924573770771810107365066078717147861257557632774537597789015625460219324346108460884392789923969663972081773626684164670599919154192667632879734712319823110116490786478861693813350153068314920812582622095016865484620628412075665727594835795254953401133951808129252091250854277185097588004784948244546882598951589665919644768445826789388612046060909045720015326153328557342811460073812655230312840925976557396422452785558168619035138469332309207341096439628298891882433651036782604935475241410671969420256716402727138274592502286326877879935457774688480141329872714525744658548948514737342450002031051212451627274722626436872074051083834671072536553768733481274859221584266499043517789332960345739211989980974863971191767885205107399511000853934834640184587252294903027695283738001434474243873404316336872126576400004034835492959957163859643727207593213404911796806414368994066179378234590621066854396839227720424656427738769081978410276826709910061694195686107369146432075785756818949312975569807393785447631163364896776938924948823055296399835696144072714556286552149007754853126395379083910162030211566304571418850371597228676765039900793971867369632556390846269345251271545609371826370751691674006700856690329893603480851364954333770523325452352610817340737074179275447999623421509118796940691834366217351548273338120132871893121942836443018913854773362440270379660528428225859593011504049134879268588446696954216794849359611344514776925576889803631290179713256224841699971918501842513443262467503257059920686662538567631653197048625668567940640315010099405174938145088430638936440580886680265132822082471521323301441617174928584250296759759137063199063065032354616177796343102711229987388356523136394890490193505333891717311315884464522861326460367024710158727145342764094687198049955467534532607077085065529175641285794861263985090668852327555621225218197103853677479856850552)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [27909784144669503071228461379675195,26861594241705255003494,26861594235108185236839,16227730333994062174840033873651080,29075347663330663097832,26861594026200975959529,26861594024001952703978,1802651074938291911034919085567]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 43788660489694512645759351257067881510008446154561592686839645451959904086758557630930000428286827498864805079019751735554270719582774313110019064338641974656468016430692945866672986712842990550048076439307020826519852987500008939134953734503854136000777847264195515974908399302230958186666709946497782394838169636220469327550105675192985850780414721299164713494831491001227442844925094833275977313529374843994058209510857069689612068991489666132350534566168045639032300899757692525780723013507275990376469590342414287655388969722865201844697067045727870613004055869420934237172415167214134211142318410479694956198488113904943257464627633336423875308070078145265614901059900978828502461715299336670456435733813785444000062692627630937107368401908083872232476816820163557177916619450768346128346593269146110510556685666549217249939481852367190493207666484090946471905984893474564736343294682102130613994235632305574820490916880493762539560633169300135650045038979456669819070129554685379003758010291481449124689636904690824115968058840284878298508699567486451478291491335682426856112334816144093777609305490431985277141628908120460906254910679716957240577887746243679731353607944896082820276673201569326044710131843483962362238955806314315131320017202926027686535845766749802565415583663541844276103939009306081164664977237286461342425276999956650199334422190383038771135077567580910860876357156634014372029809155935305141184092038243914474549080830693774481297674061827357921301783365424727253700439477597049003045410831387875223766692209868348626750802494214691044106184332291983490907463640915010146080713376377313550970103261253838310120009112633948511002928231532630276172961443280297637881026609903108069283719907147073167367329506188111501093736998716487553009983696711679248146649088765843198673579743364644926267348523308989699342762851465118843081917430615490007255410460346182256326262114004166058022617549525358280599412064135745698101515693382912497152054311370454340717855146465830490602584525881684620074179810293493102786229520981495138414373361426342122277758904335403328242279802954642814207113738882473011531360511898392263225808025974850303259567557583290501706999407527060963630369736260634488757577759934893282215141556759142152048270023841909872330960627324935391145262861896867832057186761893759830061717107812880637297259933094870187790772676606977661792094772370406368945543357328879072484766134328380531173465747486582377027503566696295820841870209851503852444440923637910756472892889567549396357738977288628042286560163666783679229648722965601165287047475445564811161729111523427862439579565313185460743932824053294924657353562395342642005994436955865389384988276197382618866363596983993984249107128119818049303184414893545765315408507541371553970835831246003212237)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [3279003164409751199]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 160 s43 26112 (Replay.Compact.unpack 160 26112 886371849374439305981795558619616637070640455843349612939527917134131326185699879238097802113798263928159431346666448251835302535613125693805929528659494233622050445183774045260385013068695081396819720878108566589436454465776243867049377290700566295352081378567991635328024619804156545504145306308811151974698574622894313837499620703535919845212851173505227603815992037906122518837341386734843284331652121732647784596205340927220521411827339312501327599047185539511517098141511838694515825898275253354478992535364601881263464121940854487314210235492575173455656591419550994665453366723440313947060778133130980913647313094640308921987128497943155242919174551532196700848597735200195720584561700335380502967888728844267402014135794735574928235874343943848645053071459545114333119642175127510278863474649584737655110263813220449141896704575139210570531882528959490822762082497818042471767840153)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert123355.Roots f) : Sat f 6153927406289584946845237280900460315468999287520628736 := by
  have h := step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))) 26271
  rw [show get s44 26271 = 6153927406289584946845237280900460315468999287520628736 by decide +kernel] at h
  exact h
end Packed123355
open Q7.Orbit123355
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3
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
  have bit2 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have choices : ∀ i : Nat, (6153927406289584946845237280900460315468999287520628736 : Nat).testBit i → i=12 ∨ i=21 ∨ i=174 ∨ i=182 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6153927406289584946845237280900460315468999287520628736 : Nat) < 2^k := lt_of_lt_of_le (show (6153927406289584946845237280900460315468999287520628736 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6153927406289584946845237280900460315468999287520628736 : Nat).testBit i.val → i.val=12 ∨ i.val=21 ∨ i.val=174 ∨ i.val=182 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3] at ok
