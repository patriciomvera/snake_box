import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123457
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
def fstPort (b : Bool) : Nat := if b then 0 else 38
def sndPort (b : Bool) : Nat := if b then 53 else 56
def common (b : Bool) : List Nat := if b then [] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8,16,32] else [6,34,36,39,46,54]
def exclR (b : Bool) : List Nat := if b then [21,37,49,52,55,61] else [24,40,48,57,58,60]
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
    (degree : ∀ p ∈ [0,53,38,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123457
namespace Q7.Orbit123457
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
    (ports : Ports p a b c d e len = [0,53,38,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123457
namespace Cert123457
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
end Cert123457
namespace Cert123457
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ Valid f 1361129467683753853853498429727072845824) ∧ (Valid f 168 ∧ Valid f 524424)) ∧ ((Valid f 34359738504 ∧ Valid f 34359740424) ∧ (Valid f 57167437642717661861846934048537059524608 ∧ (Valid f 710509582130919511711526180317532025520128 ∧ Valid f 178419572882921822670824281165484162776301568)))) ∧ (((Valid f 11692013112258518022467017200265248454518188802048 ∧ Valid f 743176689355329604204010142630981773819904) ∧ (Valid f 178452239990146232763316765127797612524601344 ∧ (Valid f 11692013144925625246877109692749210767967937101824 ∧ Valid f 11692013798267769735078959542428457036962903097344))) ∧ ((Valid f 11692191507331070525982118655183442203593653878784 ∧ Valid f 50216813883093624519370162566013971322272021602058469638144) ∧ (Valid f 50216813894785459212055797666658317698256104572413882138624 ∧ (Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ Valid f 2097704))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 137438954024 ∧ Valid f 2105384) ∧ (Valid f 137438961704 ∧ Valid f 590295810496144605224)) ∧ ((Valid f 2975429016356685924523747567383381240971264 ∧ Valid f 713811682219520298560974767508049904244097024) ∧ (Valid f 46768052582424759922875946478703839931325894098944 ∧ (Valid f 200867255532373784630581128083003357147058157525185157136384 ∧ Valid f 716425050797473105960373484493125884108079104)))) ∧ (((Valid f 46768055195793337875683345877420825007305758081024 ∧ Valid f 200867255532373787243949706035810756545775142601165021118464) ∧ (Valid f 46768766032046541039295982328440765673828761206784 ∧ (Valid f 200867255532374498080202909199423392996795083267688024244224 ∧ Valid f 200867255579141836850945449602000778500731415149109674246144))) ∧ ((Valid f 8389256 ∧ Valid f 549755814536) ∧ (Valid f 2854715888385684530240896205644606058566516736 ∧ (Valid f 187072209798858547294839782911950972131745166524416 ∧ Valid f 2865692036413086321318370816981925173995241472))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 187075064120019387351081406190642072116952607752192 ∧ Valid f 803469022129497992312644859991591048864059342492389659901952) ∧ (Valid f 174224571863520493293247799005065324265984 ∧ Valid f 33686048)) ∧ ((Valid f 9444732965739290559008 ∧ Valid f 2199056941568) ∧ (Valid f 9444732965739324113408 ∧ (Valid f 9444732967938313814528 ∧ Valid f 9444732967938347237888)))) ∧ (((Valid f 29642774844752946028434172162224104410437116074403984394101141506026860716294736 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361442896) ∧ (Valid f 3213876088517991969283246547190774287948721332283008387907584 ∧ (Valid f 11462768145652345285273483267927700695980965888 ∧ Valid f 748288883100026298786523441546249237803442380996608))) ∧ ((Valid f 748300301070678910724101877003176846326716860203008 ∧ Valid f 3213876088517992013841180801286140447696845927828465068802048) ∧ (Valid f 3213876089266269434173061447727378615759827237931211468832768 ∧ (Valid f 3213876089266280807553112698345180798976146288595579518844928 ∧ Valid f 374150150649674330647486262225282291260432549150720))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 1606938044258996007034925275928505547572116832011306653450240 ∧ Valid f 1606938044633134717200865599149124631603607487062679853465600) ∧ (Valid f 1606938044633140403890891224458025723211767012394863878471680 ∧ Valid f 1606938044633140426186191905117913849332071291324317093068800)) ∧ ((Valid f 1606938044633140426169858351505708803085829310167592218918912 ∧ Valid f 134227976) ∧ (Valid f 14637586295471088944340522113284941383991296 ∧ (Valid f 45675413380286921971238723685360805124878893056 ∧ Valid f 2993155356740902872686923910975610601216110479015936)))) ∧ (((Valid f 12855504354071922207822910434935078193750286927223103313412096 ∧ Valid f 2993201025879476313586789883434668200979429538660352) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783150608))) ∧ ((Valid f 182735104638945483819667198318852193041774542848 ∧ Valid f 11972804148108506615666935785979281361776624583835648) ∧ (Valid f 51422017416287871552436536864659552917077986665804595921420288 ∧ (Valid f 5986402075801943544339407841337532664657873825955840 ∧ Valid f 25711008708143935777965958668835716406886885316671859494748160))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ Valid f 25711008714130246462172591823267386340157062292534197684797440) ∧ (Valid f 25711008714130246484124887878070968495106284967172428542246912 ∧ Valid f 11150372599265311570767859136324180753022976)) ∧ ((Valid f 604462909807316735000576 ∧ Valid f 604462909948054223224832) ∧ (Valid f 205688069665150755325166566958961251100004590835569653014593536 ∧ (Valid f 205688069665151486075941676267454472819097637027328214649798656 ∧ Valid f 205688069713041240977182037639693715575128440873903984251764736)))) ∧ (((Valid f 205688069665151486031383742013359106659349512431782757968904192 ∧ Valid f 205688069713041971683399212694091571134473362470117089206075392) ∧ (Valid f 44601490397061246283071436545296723012091904 ∧ (Valid f 8590074368 ∧ Valid f 562949953561088))) ∧ ((Valid f 562958543495168 ∧ Valid f 562958543487488) ∧ (Valid f 2417851639229266939478528 ∧ (Valid f 191561942666775563440936264140319908418044339226148864 ∧ Valid f 191561942664162194862983456740921191432968359362166784))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 2923050837969924577502038722081694422145389559808 ∧ Valid f 191561942655799415413534473062845297080725223797424128) ∧ (Valid f 191564865658899852647507359939217481847759470338244608 ∧ Valid f 822752278852164963733109782120346205060919982098510090147463168)) ∧ ((Valid f 191564865656286484069554552539818764862683490474262528 ∧ Valid f 95782432857412970107848719143175012664192719713730560) ∧ (Valid f 411376139330302972092037212099789656191964655096416490414407680 ∧ (Valid f 411376139426083943396068153461254585142212355173085152888750080 ∧ Valid f 411376139426083943394761469172278181442512996680547162956759040)))) ∧ (((Valid f 411376139426083943390580079447553689603475049504425595174387712 ∧ Valid f 178405961588244985132285746181186892048367616) ∧ (Valid f 136839176 ∧ (Valid f 3746527915612080055285708376801784187150401536 ∧ Valid f 46563958696790876487034287460286638278632800256))) ∧ ((Valid f 48704830235849816308621716414460880983206920192 ∧ Valid f 766247773465848498438273628331719983886406180050829312) ∧ (Valid f 3291009114642412087342842434373801124722037123344196345656246272 ∧ (Valid f 713623846352979940529142984724747568193470464 ∧ Valid f 9007199827263488))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 38685626227668134163120128 ∧ Valid f 38685626236675332880990208) ∧ (Valid f 38685626236675333384306688 ∧ Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616)) ∧ ((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035510288 ∧ (Valid f 3064991276551087771080217818756653197093564360612118528 ∧ Valid f 13164036458569648532059063514822327804317921754924725023033786368)))) ∧ (((Valid f 3064991093863393993753094513326879935545624720203317248 ∧ Valid f 13164036458569648349371369737495204498888148493376785382624985088) ∧ (Valid f 13164036461634639431103136565176157083157936032626825810409422848 ∧ (Valid f 3064991265133117118468280240321196269485041086132912128 ∧ Valid f 13164036461634639602372859689891342810152252366566242176339017728))) ∧ ((Valid f 13164036461634639419685165912564219504722479105018302535930216448 ∧ Valid f 1532495638721564234028592107224456377993468318717050880) ∧ (Valid f 6582018229284824266475552105899647100005090656909048649927884800 ∧ (Valid f 6582018230817319807341435519740123392139984426534068863820103680 ∧ Valid f 6582018230817319715997588631076561739425097795760099043615703040))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 6582018230817319801632450193434154602922255962729807226580500480 ∧ Valid f 6582018230817319807252237983463871634589256967437194326087565312) ∧ (Valid f 2854495385411919762116571938898990272773881856 ∧ Valid f 36028799208390656)) ∧ ((Valid f 154742504910672536551817216 ∧ Valid f 154742504946701331423297536) ∧ (Valid f 154742504946701333537226752 ∧ (Valid f 12259965071950406459377834129627749521586374169262555136 ∧ Valid f 52656145834278594093982309434346274071872823752911016818949226496)))) ∧ (((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ Valid f 52656145846538557678919026055702157123898878854304645769437642752) ∧ (Valid f 12259965060532468473873120961284785077940164344531648512 ∧ (Valid f 52656145846538558409491438759565371240609009466264968705356070912 ∧ Valid f 52656145846538557678740663650256878018889916420073210143720865792))) ∧ ((Valid f 6129982537491675681260482378499965259308151300203479040 ∧ Valid f 26328072917139297048507627168744702349622502374970472625046814720) ∧ (Valid f 26328072923269279211971160824106607518162077453470553480615690240 ∧ (Valid f 26328072923269278846595773269452360907302530930374674199798087680 ∧ Valid f 26328072923269279211881979621383967965657596236354835667757301760))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 26328072923269279206262191831354250933990595231647448568250236928 ∧ Valid f 11417981541647679048466287755595961091095527424) ∧ (Valid f 8633974784 ∧ Valid f 44040704)) ∧ ((Valid f 144115188119896064 ∧ Valid f 618970019642690137493602304) ∧ (Valid f 8631878144 ∧ (Valid f 144115196707733504 ∧ Valid f 618970019642690146081439744)))) ∧ (((Valid f 144115188117799424 ∧ Valid f 618970019642690137491505664) ∧ (Valid f 618970019786805325567361024 ∧ (Valid f 8625586688 ∧ Valid f 144115196701442048))) ∧ ((Valid f 618970019642690146075148288 ∧ Valid f 144115188111507968) ∧ (Valid f 618970019642690137485214208 ∧ (Valid f 618970019786805325561069568 ∧ Valid f 144115196699345408))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 618970019642690146073051648 ∧ Valid f 618970019786805334148907008) ∧ (Valid f 618970019786805325558972928 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748725630278267044096)) ∧ ((Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872304971776 ∧ Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687868010004736) ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872303923456 ∧ (Valid f 1942668892225729070919461906823518906642406839052139521252121894748797687872300777728 ∧ Valid f 2937989375435218415158481668111785738243883925504)))) ∧ (((Valid f 14986274997984442271605295927018703997343105024 ∧ Valid f 49039857322694544240879683619921896555019350841894109184) ∧ (Valid f 210624583337114373410822156140753443388902193480317921440640794624 ∧ (Valid f 2937275925813437298738445818374859995741016817664 ∧ Valid f 49039860244984195056332540086762419002860642585567821824))) ∧ ((Valid f 210624583337114376333111806956206299855742715928159213184314507264 ∧ Valid f 49039857321981094619098567199886046818093608339027001344) ∧ (Valid f 210624583337114373410108706518972326968866343743392178937773686784 ∧ (Valid f 210624583386154230717816975761867568317182944371392825782324690944 ∧ Valid f 2935135054274378358916858389420685753036442697728))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 49039860242843323517273600265174990048686399880993701888 ∧ Valid f 210624583337114376330970935417147360034155286973984970479740387328) ∧ (Valid f 49039857319840223080039627378298617863919365634452881408 ∧ Valid f 210624583337114373407967834979913387147278914789217936233199566848)) ∧ ((Valid f 210624583386154230715676104222808628495595515417218583077750571008 ∧ Valid f 49039860242129873895492483845139140311760657378126594048) ∧ (Valid f 210624583337114376330257485795366243614119437237059227976873279488 ∧ (Valid f 210624583386154233637965755038261484962436037865059874821424283648 ∧ Valid f 210624583386154230714962654601027512075559665680292840574883463168)))) ∧ (((Valid f 24519930128557987334452531298125571495490178155072716800 ∧ Valid f 105312291668557188172621793284389411182615719958139463454446059520) ∧ (Valid f 105312291693077116826475927905837031856774020272139786876721561600 ∧ (Valid f 105312291693077115364974377687220045413335834179756269753451151360 ∧ Valid f 105312291693077116826119203094946473646756095403676915625288007680))) ∧ ((Valid f 105312291693077116825048767325417003735962380926589794273000947712 ∧ Valid f 45671926166590716193865151022383844364382109696) ∧ (Valid f 576460755121995776 ∧ (Valid f 2475880078570760552616820736 ∧ Valid f 2475880079147221304383373312))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 959111146396692494153141344461256751910502793216 ∧ Valid f 196159430189944223368273459546407746973259339288706809856) ∧ (Valid f 842498333348457494542454670967768498622328934674453621683693551616 ∧ Valid f 196159430007434924663498839756079428629905148723763085312)) ∧ ((Valid f 196159430007257215600198048852920315874919982093012303872 ∧ Valid f 842498333544616923590600740171274053322107906088116851866203062272) ∧ (Valid f 98079715117897626197369937403689178366510195403149803520 ∧ (Valid f 421249166674228747294152849997117456941649772217107336600643174400 ∧ Valid f 182687704666362864775460604089535377457528438784)))) ∧ (((Valid f 9263120384 ∧ Valid f 9261031424) ∧ (Valid f 2305843018474717184 ∧ (Valid f 673193984 ∧ Valid f 2305843009886879744))) ∧ ((Valid f 9903520314283042199866179584 ∧ Valid f 2305843009884790784) ∧ (Valid f 9903520314283042199864090624 ∧ (Valid f 9903520316588885209077776384 ∧ Valid f 9128910848))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 2305843018342596608 ∧ Valid f 9903520314283042208321896448) ∧ (Valid f 2305843018340507648 ∧ Valid f 9903520316588885217533493248)) ∧ ((Valid f 2305843009752670208 ∧ Valid f 9903520314283042199731970048) ∧ (Valid f 9903520316588885208945655808 ∧ (Valid f 9903520316588885208943566848 ∧ Valid f 3152076529341112397317224563529210008701295919104)))) ∧ (((Valid f 784637720074698000974233095277653722557279691691108859904 ∧ Valid f 229076042272456377237747590061428050434619080704) ∧ (Valid f 784637717152408350158780238810813200109438399947435147264 ∧ (Valid f 3369993333393829974562450140556760395114497950914215529527382114304 ∧ Valid f 784637717151697513905577075198176749089497733424432021504))) ∧ ((Valid f 3369993333393829974561739304303557231501861499894274863004378988544 ∧ Valid f 3106407390767671497451252104471610245382236274688) ∧ (Valid f 784637720029739698653995359024317714519620594895052341248 ∧ (Valid f 3369993333393829977439781489051975515328002465324397724474999308288 ∧ Valid f 3369993334178467694362402960685096213288431624352467407464812249088))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 784637717106739211585339338944840741051838636628375502848 ∧ Valid f 3369993333393829974516781001983319495248525491856615766208322469888) ∧ (Valid f 3369993334178467691440113309869643356821591101904626115721138536448 ∧ Valid f 3369993334178467691439402473616440193208954650884685449198135410688)) ∧ ((Valid f 1684996666696914988834071953739039456312610456200550513670713507840 ∧ Valid f 1684996667089233847295738107682201387099143261224555688427121541120) ∧ (Valid f 1684996667089233847272903538395480937166157031695755806767591718912 ∧ (Valid f 730750818665451459101842416358141509830113755136 ∧ Valid f 10880024576)))) ∧ (((Valid f 9223372047726411776 ∧ Valid f 9223372047600582656) ∧ (Valid f 9223372039144865792 ∧ (Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556671012864 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556666834944))) ∧ ((Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023556603920384 ∧ Valid f 124330809102446660538845562036705210025114037699336929360135801263923052023552376061952) ∧ (Valid f 3702280514879259931465193804751990383776844742656 ∧ (Valid f 3138550871392766401411742723306910440864269115736096505856 ∧ Valid f 3138550871349948970630563926875161861780784261644614107136))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 13479973333575319900990116132222484552089900864999892779964401975296 ∧ Valid f 13479973336713870768680602018754967343931617501112171511923653738496) ∧ (Valid f 3138550868472617622135348806661657347370602066696996913152 ∧ Valid f 13479973333575319898112784783727269431876396350589710585016784781312)) ∧ ((Valid f 3138550868469774277122536152211111543290839400604984410112 ∧ Valid f 13479973336713870765760453239478573427286364407618504462884554145792) ∧ (Valid f 1569275436063191432917602683741220098510222970008790630400 ∧ (Valid f 6739986666787659950883275013713562996348589600119777229168684564480 ∧ Valid f 6739986668356935384728517956979804392269447918175916595148310446080)))) ∧ (((Valid f 6739986668356935384707109241589214994053573628634174168102569246720 ∧ Valid f 6739986668356935383268443567341607433946821371429083070628760649728) ∧ (Valid f 2923003274661805836407369665432566039320455020544 ∧ (Valid f 11307843584 ∧ Valid f 11274420224))) ∧ ((Valid f 36893488158693392384 ∧ Valid f 158456325028528675198362189824) ∧ (Valid f 10771103744 ∧ (Valid f 36893488158190075904 ∧ Valid f 158456325028528675197858873344))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 36893488158156652544 ∧ Valid f 158456325028528675197825449984) ∧ (Valid f 158456325065422163345244422144 ∧ (Valid f 9160491008 ∧ Valid f 36893488156579463168))) ∧ ((Valid f 158456325028528675196248260608 ∧ Valid f 36893488156546039808) ∧ (Valid f 158456325028528675196214837248 ∧ (Valid f 158456325065422163343633809408 ∧ Valid f 36893488156042723328)))) ∧ (((Valid f 158456325028528675195711520768 ∧ Valid f 158456325065422163343130492928) ∧ (Valid f 158456325065422163343097069568 ∧ (Valid f 3847859779535267839333138973635838887687884898304 ∧ Valid f 3836486399484017221530955757316788223319834886144))) ∧ ((Valid f 12554203474609803325665199006700005518084953815524891951104 ∧ Valid f 53919893334301279593170471972032881507558961530961387888804043423744) ∧ (Valid f 3665216676359302035803961440982848806953905291264 ∧ (Valid f 12554203474438533602540483820973011201751014399158962356224 ∧ Valid f 53919893334301279592999202248908166321831967214627448472438113828864))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 12554203474427160222489233203170827985431963734790912344064 ∧ Valid f 53919893334301279592987828868856915704029783998308397808070063816704) ∧ (Valid f 53919893346855483063761145795038097489198833759076563400275120881664 ∧ Valid f 3117153562360213441477579628714242674582930587648)) ∧ ((Valid f 12554203473890470488541395226646629389482408266787987652608 ∧ Valid f 53919893334301279592451139134909077727505585402358842340067139125248) ∧ (Valid f 12554203473879097108490144608844446173163357602419937640448 ∧ (Valid f 53919893334301279592439765754857827109703402186039791675699089113088 ∧ Valid f 53919893346855483063213082681039008894872451946807957267904146178048)))) ∧ (((Valid f 12554203473707827385365429423117451856829418186054008045568 ∧ Valid f 53919893334301279592268496031733111923976407869705852259333159518208) ∧ (Valid f 53919893346855483063041812957914293709145457630474017851538216583168 ∧ (Valid f 53919893346855483063030439577863043091343274414154967187170166571008 ∧ Valid f 6277101738772134591679524791701062271354830556325415485440))) ∧ ((Valid f 26959946667150639798052468914863366042130540277793047592964991221760 ∧ Valid f 26959946673427741533439127377953956934715065158177130389067519754240) ∧ (Valid f 26959946673427741533347805826365974032950476391850635348700529950720 ∧ (Valid f 26959946673427741533073774269366429735787285485716332282515042598912 ∧ Valid f 11692013098647223345629478661730264157281820082176))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 721554505736 ∧ Valid f 245532275074313949193586559604042544161650812911616) ∧ (Valid f 3051615418749647552144661438419305941901041295425536 ∧ Valid f 215679573337205118415796186192115421052612056396682897494520329404416)) ∧ ((Valid f 3191919575933414232292215182360069111788010819551232 ∧ Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186123377143971856)))) ∧ (((Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124459475730448 ∧ Valid f 3077758760035500484610121444999227815697192471062642688) ∧ (Valid f 3065786138622496616939938328880446853187608888253349888 ∧ (Valid f 862718293348823539215483105270356085753247471137323519566387198558208 ∧ Valid f 1538908610050502304881295531211683647502708262473564160))) ∧ ((Valid f 431359146674411775623282291889174454202990507028882668687011946168320 ∧ Valid f 431359146674410243127741426005760613726698372135113043666798053949440) ∧ (Valid f 431359146674411769636971585387240619111432447638401413895220541521920 ∧ (Valid f 431359146674411775249137872737907825013582205268928209374001506549760 ∧ Valid f 431359146674411775617436285345295360400910783113431530327296507379712))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 187072209578355573530071658587684226516509121314816 ∧ Valid f 36172283286388736) ∧ (Valid f 10141204801825871243519423676416 ∧ Valid f 36170118622871552)) ∧ ((Valid f 10141204801825871382057888776192 ∧ Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144) ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494556547907584 ∧ (Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494539368038464 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744493457036279872)))) ∧ (((Valid f 12260911379988101291957772204974073620346650021756665856 ∧ Valid f 12308790173627061671558124920093859052070578371864559616) ∧ (Valid f 3450873173395281942543224631089317417574257377470776398246656507641856 ∧ (Valid f 3450873173395294154617065906141157460652129981497083360074036408221696 ∧ Valid f 12308053576801846896487350262938170045428671781862899712))) ∧ ((Valid f 3450873173395294201759262719886761990230187945593508442095796514455552 ∧ Valid f 6154494468924891115248983250677215889255501422510735360) ∧ (Valid f 1725436586697640971370994426904938178707919319021751419335564832276480 ∧ (Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647101347311883911048000423213180927620762213429836513280))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 748288838313422294120286634350736906066036485259264 ∧ Valid f 565836171444224) ∧ (Valid f 144118074293878784 ∧ Valid f 2886218023424)) ∧ ((Valid f 40564819207303340850780720594944 ∧ Valid f 144680886808346624) ∧ (Valid f 565698732491264 ∧ (Valid f 40564819207303341413593235062784 ∧ Valid f 144117936854925824)))) ∧ (((Valid f 40564819207303484965831357497344 ∧ Valid f 40564819207303340850643281641984) ∧ (Valid f 144680474491486208 ∧ (Valid f 565286415630848 ∧ Valid f 40564819207303341413180918202368))) ∧ ((Valid f 144117524538065408 ∧ Valid f 40564819207303340850230964781568) ∧ (Valid f 144680337052533248 ∧ (Valid f 40564819207303485528231555104768 ∧ Valid f 40564819207303341413043479249408))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 40564819207303484965281601683968 ∧ Valid f 127314748520905380391777855525586135065716774604121015664779060494252482977974103023026176) ∧ (Valid f 127314748520905380391777855525586135065716774604121015664779060494252482905916508985098496 ∧ Valid f 192544071708522474055826254601373990141551176941830144)) ∧ ((Valid f 982129100460591332896396700878589988213851993145344 ∧ Valid f 13803492693581127575851640824840417665935094151926115299533835116478464) ∧ (Valid f 49232354611364571352629548605496620944884574096975724544 ∧ (Valid f 192497303656302109734307257180020316883927252424720384 ∧ Valid f 13803492693581127767366815380681936067345954631067842195247235548053504)))) ∧ (((Valid f 49040792668756509469906618747596125544731236772027039744 ∧ Valid f 13803492693581127575804872772620053344416096730572442041909910599368704) ∧ (Valid f 192356999499118343054159703436079553714040282900594688 ∧ (Valid f 13803492693581127767226511223498169387198400887127079025360266023927808 ∧ Valid f 13803492693581127575664568615436286664268542986631678872022941075243008))) ∧ ((Valid f 49232167539155167221627882054331326508457063202934489088 ∧ Valid f 13803492693581176807037050879547047960920751782374033768383186057822208) ∧ (Valid f 13803492693581127767179743171277805065679403465773405767736341506818048 ∧ (Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ Valid f 24616574834127726794194457465269455925323135994801684480))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 6901746346790588403986205963806525200217315284302851349984024104796160 ∧ Valid f 6901746346790588403916053885214641860143538412332469765040539342733312) ∧ (Valid f 196222285493252101342574523552525037403307969986309390336 ∧ Valid f 196210324563852185233091944595854087343075105834377674752)) ∧ ((Valid f 98112645170309575288630902205257137536196201422457405440 ∧ Valid f 27606985387162353262384193758334941296979600159232586818841388704071680) ∧ (Valid f 27606985387162255182669578341796455506496903526031330817547699602063360 ∧ (Valid f 27606985387162353262378347752134066829033826406488217284772895622430720 ∧ Valid f 27606985387162353238438950932653877028857468846595501422808720568483840)))) ∧ (((Valid f 649037107316853454164583805616128 ∧ Valid f 649037107316855760007455580356608) ∧ (Valid f 649037107316853454164446366670848 ∧ (Valid f 649037107316855759444643065888768 ∧ Valid f 649037107316853453601633852203008))) ∧ ((Valid f 649037107316855759444505626943488 ∧ Valid f 220855883097298041404439906967369367655634598190255755838819914674601984) ∧ (Valid f 220855883097298041212877964361920853510657547689159072670558569589899264 ∧ (Valid f 220855883097298041401493519666510267372535969567499729271193554667962368 ∧ Valid f 220855883097298826039163674949211157952831352611154821008995122830901248))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 220855883097298041401446751616903271628969779545544772998645610014834688 ∧ Valid f 220855883097298825847648500393369639551420492132013094113281722399326208) ∧ (Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ Valid f 220855883097298825847601732343762643807854302110058137840733777746198528)) ∧ ((Valid f 47890485652059026823698344598447161988226335056592896 ∧ Valid f 713033290612736) ∧ (Valid f 704237197623296 ∧ (Valid f 242632655823127178868502941188226441791199297054703616 ∧ Valid f 3138790507193810255407586733398484031545344666179223945216)))) ∧ (((Valid f 883423532389192165031288250841332747605763743088632973227747047852998656 ∧ Valid f 1569420695417413359248093089100595324757046665653696593920) ∧ (Valid f 441711766194597651815023214922462032461719501545528022764939529095741440 ∧ (Valid f 441711766194597651720738821294970823402563385617335172600896008883273728 ∧ Valid f 191561942608236107294793378393788647952905340226371584))) ∧ ((Valid f 36894194033884135424 ∧ Valid f 36894191834861010944) ∧ (Valid f 36894053296395911168 ∧ (Valid f 32592575621351777380295131014550050576823494298654980010178247189670100814660783383039246336 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289243510624288768))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 12554443671490460136227991458424959418751557380753372217344 ∧ Valid f 240200717143210046809673255909657983391788548315152384) ∧ (Valid f 12554442923201666424296094399384608139451196613638922174464 ∧ (Valid f 12554407753626221091957873684666510583380066316555196039168 ∧ Valid f 12554407005337427380025976625626159304079705549440745996288))) ∧ ((Valid f 12554395781004852678691564821326644043026114591878815940608 ∧ Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280) ∧ (Valid f 1766847064778390606906526383586756095875042571451388902944594915586211840 ∧ (Valid f 1766847064778390606900914217299405428669140421693758376149116134621184000 ∧ Valid f 1766847064778390606882955285179883293610253542469340690403584035533094912)))) ∧ (((Valid f 41538374868278621075531766721150976 ∧ Valid f 41538374868278621642985319769833472) ∧ (Valid f 14134776518227074652757583185035181139382514960083198092969610393268781056 ∧ (Valid f 14134776518227074836657048088941844142384158218120300127218305055301042176 ∧ Valid f 14134776518227074640497618858286476234103983728013010370200884307847806976))) ∧ ((Valid f 14134776518227074845852021334137177292534240381022155228930739788402655232 ∧ Valid f 14134776518227074649692592103481809384254065890914865471913319040949420032) ∧ (Valid f 3064991081731777716716694054300618367246485443621945344 ∧ (Valid f 2458965533983244288 ∧ Valid f 2458965396546387968))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 153122524771647488 ∧ Valid f 2314850345909485568) ∧ (Valid f 521481209941628438084722096232800809229175908778479680162935031784458169982705796922024656896 ∧ Valid f 521481209941628438084722096232800809229175908778479680162935031784458169981552875486137286656)) ∧ ((Valid f 52871096160586789459715952377214809819571247283525648384 ∧ Valid f 836742612080827711252550859341983461176888189702088163328) ∧ (Valid f 836742565313488940510010456764597957240556308280438161408 ∧ (Valid f 56539106072908299383408085336548709170136961524088620915722959153610620928 ∧ Valid f 52104895158206239619430161381554302148818506712275222528)))) ∧ (((Valid f 787702754773832891631436734413702710285813285360404267008 ∧ Valid f 56539106072908299334368228029553889549022836595807870024648054811926724608) ∧ (Valid f 420286925466853028622399853425194188560329892537869271040 ∧ (Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840))) ∧ ((Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640) ∧ (Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912 ∧ (Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 9403516571705409536))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 9403516021957984256 ∧ Valid f 180144534859022336) ∧ (Valid f 9259401383637942272 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637481138028544)) ∧ ((Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930603637206264315904 ∧ Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679925991951462714834944) ∧ (Valid f 2085924839766513752338888384931203236916703635113918720651740127137832679930602511581235380224 ∧ (Valid f 62066069407922994148924974361704093875457924721201381376 ∧ Valid f 3199850876400185514607802122761504163080153803078726844416)))) ∧ (((Valid f 3199850689330830431637640512451962147334826277392126836736 ∧ Valid f 61300008709699628075319330919787526967875071119475081216) ∧ (Valid f 226156424291633194247961901732583619745663739648208165923214148925564911616 ∧ (Valid f 3151577079793554932599352581096727408050835995043343368192 ∧ Valid f 3150811019095331566525746937654810841143253141441617068032))) ∧ ((Valid f 1606438544250200032644629996127199181539906037945026478080 ∧ Valid f 113078212145816598699769584296319569964883005646180508890239339691371397120) ∧ (Valid f 113078212145816598699769490761642028479802200491409501017575576848071393280 ∧ (Valid f 113078212145816597130494150451076626698641609725322190834099973711745515520 ∧ Valid f 113078212145816598699386460412530345442999378770451217563784150047208243200))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 113078212145816598675249655643892595923855413092833847921789008872816508928 ∧ Valid f 49039857307708443467467104868809893875943767097951125504) ∧ (Valid f 37082639331768664064 ∧ Valid f 189153383372816384)) ∧ ((Valid f 189151184383115264 ∧ Valid f 2658455991569831745996765304910249984) ∧ (Valid f 37073634331537178624 ∧ (Valid f 37073632132547477504 ∧ Valid f 2658455991569831782881246253074612224)))) ∧ (((Valid f 180146184151629824 ∧ Valid f 2658455991569831745987760304678764544) ∧ (Valid f 2658455991569831745987758105689063424 ∧ (Valid f 37046612733772955648 ∧ Valid f 37046610534783254528))) ∧ ((Valid f 2658455991569831782854224655310389248 ∧ Valid f 153124586387406848) ∧ (Valid f 2658455991569831745960738706914541568 ∧ (Valid f 2658455991569831745960736507924840448 ∧ Valid f 37037605534551769088))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 2658455991569831782845219655078903808 ∧ Valid f 2658455991569831782845217456089202688) ∧ (Valid f 2658455991569831745951731507693355008 ∧ Valid f 8343699359066055009355553539724812947666814540455674882605631280555545803849240526886646317056)) ∧ ((Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722126319548417179648 ∧ Valid f 12618568283489728859722629421555645817916697932059780317184) ∧ (Valid f 64365561005205645473344695426947336448893106969173295104 ∧ (Valid f 64364812727785313592698254188779273467583004222773264384 ∧ Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704)))) ∧ (((Valid f 12615504040696835395428206847787979550286366517652875116544 ∧ Valid f 12615503292419415063547560406549811487305056414906475085824) ∧ (Valid f 904625697166532789362151612788371362109584482701662106107722828877234438144 ∧ (Valid f 61300569934891849298275680421113005837251589815868063744 ∧ Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064))) ∧ ((Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344 ∧ Valid f 12606309067451640062278056765625077695184654082919773503488) ∧ (Valid f 12606308319174219730397410324386909632203343980173373472768 ∧ (Valid f 904625697166532789352956639543176028959434400538760251006010394144132825088 ∧ Valid f 52105596689696516148125598258211150735539155082766450688))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 904625697166532776798753917058652814710149674410061769538205569053525803008 ∧ Valid f 904625697166532776798753168781232482829503233171893706556895466307125772288) ∧ (Valid f 12603244076381326266102987750619243364573012565766468272128 ∧ Valid f 904625697166532789349892396750282564665011826771093983375678979737227624448)) ∧ ((Valid f 904625697166532789349891648472862232784365385532925920394368876990827593728 ∧ Valid f 904625697166532776795688925988339018535080659404227438926564051900220571648) ∧ (Valid f 452312848583266394707128604733324948358031200955703484543833011434469457920 ∧ (Valid f 452312848583266394707128230594614782417707980336619453053177960061269442560 ∧ Valid f 452312848583266394705596109198168050270496693452786319238012252857816842240)))) ∧ (((Valid f 452312848583266394700998622575570383695421652371335391687156035491266035712 ∧ Valid f 12105684594464915456) ∧ (Valid f 12105675798506110976 ∧ (Valid f 2882312557744357376 ∧ Valid f 4119348013893181177433827525173896236589554604793770541056))) ∧ ((Valid f 3618502788666131111105941295369006371681923829781298711800220260676807950336 ∧ Valid f 981563393970273739945111987083638183130186252122845085696) ∧ (Valid f 3618502788666131107967390427721337915930619834371330654771426382809038585856 ∧ (Valid f 2158138342024900574711025799654624184816093418672105717760 ∧ Valid f 1809251394333065555651434982762813171835073951958325422421426246613624422400))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 1809251394333065555651433486207972508073781069481989296458806041120824360960 ∧ Valid f 39784799108190961664) ∧ (Valid f 39775791909473091584 ∧ Valid f 2891310961308729344)) ∧ ((Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515259093883977063202816 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277252397674621042688) ∧ (Valid f 13538065608009262174737637637845831328087941405369941622784 ∧ (Valid f 13535000617110218101687283808566991313810239304582565986304 ∧ Valid f 983862137418588351732421656205959099972765893898864164864)))) ∧ (((Valid f 13341918151399841415624475142956741364375239819129832603648 ∧ Valid f 13341906178961116105534132083146052356674278175187432112128) ∧ (Valid f 14474011154664524441288279304864416882526517301575662257516940798719581749248 ∧ (Valid f 7161357648868348994820090052554199922990384117392164782080 ∧ Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640))) ∧ ((Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400 ∧ Valid f 7237005577332262221036464497295926348714529884419115387704883814066984845312) ∧ (Valid f 3138550867693340381917894711603833208060401094268872032256 ∧ (Valid f 46729349733596266496 ∧ Valid f 46693461674065657856))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 46693320938724786176 ∧ Valid f 170141183460469231778380624652461408256) ∧ (Valid f 46153029718781198336 ∧ Valid f 46152888983440326656)) ∧ ((Valid f 170141183460469231777840192697176948736 ∧ Valid f 46117000923909718016) ∧ (Valid f 170141183460469231777804304637646340096 ∧ (Valid f 170141183460469231777804163902305468416 ∧ Valid f 9836002323665518592)))) ∧ (((Valid f 9835861588324646912 ∧ Valid f 170141183460469231741523165302061268992) ∧ (Valid f 9799973528794038272 ∧ (Valid f 170141183460469231741487277242530660352 ∧ Valid f 170141183460469231741487136507189788672))) ∧ ((Valid f 9259541573509578752 ∧ Valid f 170141183460469231740946845287246200832) ∧ (Valid f 170141183460469231740946704551905329152 ∧ (Valid f 170141183460469231740910816492374720512 ∧ Valid f 15901173732024462794326208753711608089228037131777056178176))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 15888913768428286502124793436596248032117228728627553632256 ∧ Valid f 15705062193279281079483164032580966960886826609735123337216) ∧ (Valid f 15705014303524379839121791793338210930082980033965521371136 ∧ (Valid f 57896044618658097727490506807137582947091332667056650533453630528094119919616 ∧ Valid f 15692802229683104787281748715465606903776018206585620791296))) ∧ ((Valid f 57896044618658097727478294733296307895251289589184046507146668700714219339776 ∧ Valid f 57896044618658097727478246843541406654889917349941290476342822124944617373696) ∧ (Valid f 3347018151736753325681453605640873704185314328446555389952 ∧ (Valid f 3346970261981852085320081366398117673381467752676953423872 ∧ Valid f 57896044618658097715132462765595055193289622240116557276752118246805551972352)))) ∧ (((Valid f 3334758188140577033480038288525513647074505925297052844032 ∧ Valid f 57896044618658097715120250691753780141449579162243953250445156419425651392512) ∧ (Valid f 57896044618658097715120202801998878901088206923001197219641309843656049426432 ∧ (Valid f 3150858723236670370477036645267476545040257230635020582912 ∧ Valid f 57896044618658097714936351226849873478446577518985916148410907724763619131392))) ∧ ((Valid f 57896044618658097714936303337094972238085205279743160117607061148994017165312 ∧ Valid f 57896044618658097714924091263253697186245162201870556091300099321614116585472) ∧ (Valid f 9519886245467103026968189311380941080399672224717303971840 ∧ (Valid f 28948022309329048865412608552396253960772273628618782866683074183896802263040 ∧ Valid f 28948022309329048865314552783023663103350751268053462302512468922875835842560))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 12554203470773361527671578846415332832241604377075488129024 ∧ Valid f 48566818381563428864) ∧ (Valid f 48423266143440994304 ∧ Valid f 48422703202077507584)) ∧ ((Valid f 680564733841876926975171918057023995904 ∧ Valid f 46261538322303156224) ∧ (Valid f 46260975380939669504 ∧ (Valid f 680564733841876926973010190235886157824 ∧ Valid f 46117423142817234944)))) ∧ (((Valid f 680564733841876926972866637997763723264 ∧ Valid f 680564733841876926972866075056400236544) ∧ (Valid f 39344009294662074368 ∧ (Valid f 39343446353298587648 ∧ Valid f 680564733841876926966092661208245075968))) ∧ ((Valid f 39199894115176153088 ∧ Valid f 680564733841876926965949108970122641408) ∧ (Valid f 680564733841876926965948546028759154688 ∧ (Valid f 37038166294038315008 ∧ Valid f 680564733841876926963787381148984803328))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 680564733841876926963786818207621316608 ∧ Valid f 680564733841876926963643265969498882048) ∧ (Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146655065133323124736 ∧ Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244146654783662641381376)) ∧ ((Valid f 2135987035920910082395021706169552114602704522356652769947381890189140664244145502143633011245056 ∧ Valid f 16526431912697745448536414340788934236144482693627965865984) ∧ (Valid f 16477583617332645241176242029298518130916635384108363546624 ∧ (Valid f 16477392058313040279730753072327494007701249081029955682304 ∧ Valid f 231584178474632390863619362072765852711608916567201252421183851057544349876224)))) ∧ (((Valid f 15741985757717018589164235456266369722779640605460234502144 ∧ Valid f 15741794198697413627718746499295345599564254302381826637824) ∧ (Valid f 231584178474632390862883764213150226059596909994169104013046856278896220831744 ∧ (Valid f 15692945903332313420358574187804929494336406992862224318464 ∧ Valid f 231584178474632390862834915917785125852236737682678687907819008969376618512384))) ∧ ((Valid f 231584178474632390862834724358765520890791248725707663784603622666298210648064 ∧ Valid f 13388072606947013302725814422563494816741257313786221559808) ∧ (Valid f 13387881047927408341280325465592470693525871010707813695488 ∧ (Valid f 231584178474632390860529851062380220773158488960466229107008472987222207889408 ∧ Valid f 13339032752562308133920153154102054588298023701188211376128))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 231584178474632390860481002767015120565798316648975813001780625677702605570048 ∧ Valid f 231584178474632390860480811207995515604352827692004788878565239374624197705728) ∧ (Valid f 12603434892946681481908146581069906180161028922540082331648 ∧ Valid f 231584178474632390859745404907399493913786310075943664593643630899054476525568)) ∧ ((Valid f 231584178474632390859745213348379888952340821118972640470428244595976068661248 ∧ Valid f 231584178474632390859696365053014788744980648807482224365200397286456466341888) ∧ (Valid f 14540413474168359243488546908495015261214855982129086464000 ∧ (Valid f 115792089237316195438111398481394765459427628655931894467956156970386283560960 ∧ Valid f 115792089237316195438111302701884962978704884177446382406348463818847079628800)))) ∧ (((Valid f 115792089237316195438086878554202412875024798021701174353734540164087278469120 ∧ Valid f 115792089237316195437719079624394599549018794735185100149666042774763213946880) ∧ (Valid f 115792089237316195436542123049009596905799584218333662696646851128926207475712 ∧ (Valid f 1054553091544962368327134882034255465612902711529411943858176 ∧ Valid f 13106588423487389434891850574592974984529425164900358208618496))) ∧ ((Valid f 215679573588289187772803351252310881252771319732125794486844408201216 ∧ Valid f 3303914835810367099960387470427751339624685881057837235801423872) ∧ (Valid f 13218873219329986380392622916859946213672957102231476712293531648 ∧ (Valid f 13167451201913698691575291018940770480423077434417865158146654208 ∧ Valid f 6609562151699700923811593618736307995180216012218346545128407040))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 431359174218332651591427433109202597684169560033198843724749497958400 ∧ Valid f 431365730525553228271751644314539349627587850621413477519517527572480) ∧ (Valid f 431365754629623892156605777443970734745026888454458384261410057093120 ∧ Valid f 431365756211453529474049329930589669393358825312251956266346754342912)) ∧ ((Valid f 803469022129495137770981046170581301263462680132831240257536 ∧ Valid f 155358773736687023062777856) ∧ (Valid f 10141360151154838933257397993472 ∧ (Valid f 52865851249054391579917239894885737879076695190963210092162318336 ∧ Valid f 52862687589779756692812266657016441215202979603819200218767818752)))) ∧ (((Valid f 3450926036032654859590977297294483427281108357735978253225768603615232 ∧ Valid f 52862637372965873599366199526844021433994974096925395772822781952) ∧ (Valid f 3213876088517980551083924184682325205053850720531324961030144 ∧ (Valid f 618980054671466235445641728 ∧ Valid f 40564819217338369623992498651648))) ∧ ((Valid f 40565438186767716503771242562048 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152488589753575461093376) ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602488250110548836919329628209807616 ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152193441848396108267776 ∧ Valid f 13803492697799339941049361197851701397297769775961555969004879640264704))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 210628600682225020871525084497143581064789789556381684556034473984 ∧ Valid f 13803492696995870918919866060254944922990708967993702271118548546879488) ∧ (Valid f 13803703321378340777760888111867567002312701432869227995118208064421888 ∧ Valid f 105727383852114837123469047878934240643905758585280131461241896960)) ∧ ((Valid f 6901851662798276571970368792582608747354126632245005426899019628544000 ∧ Valid f 6901852074073982274505692439103531755920430215271334148182560913489920) ∧ (Valid f 6901852073772681391207131762439413863606462227298421086848287256870912 ∧ (Valid f 842768298939893003949635271100876773868384493307348399230818451456 ∧ Valid f 842716927139290599354264039000237242326435111630390905572364910592)))) ∧ (((Valid f 842716876922476716260818625212209310747076955802743370121385869312 ∧ Valid f 649047010988283464060339880992768) ∧ (Valid f 220855883161575562968271798617330891321898319103032454300593533761880064 ∧ (Valid f 220859253142254319699706583571536224148729540358530958512033132946915328 ∧ Valid f 220855883148920925869732250197437939844711663608170105724554040183881728))) ∧ ((Valid f 220859253142053452444174209789881072037003222925907647921891329030750208 ∧ Valid f 302231454903657293676544) ∧ (Valid f 102844034832575377634685573909834406561420991602098741459288064 ∧ (Valid f 3024675732278007759372288 ∧ Valid f 3022314549036572936798208))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 644603024911706571669504 ∧ Valid f 2596148429909655655935519913672704) ∧ (Valid f 2596148429874237907313997574569984 ∧ Valid f 2596148429871876724072562751995904)) ∧ ((Valid f 1041295852679825698551191435837073366434387539971249757275291648 ∧ Valid f 1029243817347883271484626720144514646915471017517878811010531328) ∧ (Valid f 13481001773923645651109854399248913680884186421186307227966398005248 ∧ (Valid f 883423533417632513117402526718314997012086014052019395081790515239190528 ∧ Valid f 1028440348325753776358006111697609377184977775157311595345870848)))) ∧ (((Valid f 219347043041352172611477825604568695244280708651351222018637824 ∧ Valid f 883423532607735738810871427845166102472140062380829086215262926247297024) ∧ (Valid f 13480179825114007177583914685638681176212996314354987329431141351424 ∧ (Valid f 883423532595683703478929000778601386779581342861912563761891979982536704 ∧ Valid f 206491538687280250418292501465104705994870943837413060089217024))) ∧ ((Valid f 883437012568213809776696839148373915548747580132862732551241135370010624 ∧ Valid f 13480179021644985048088788065030234270943265821112626762215476690944) ∧ (Valid f 883423532594880234456799505651980778332676073131419321401324764317876224 ∧ (Valid f 441718506805156565739326016424243352515628419719639616577853234907971584 ∧ Valid f 158459356787810677499315093504))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 158459347343077711760024797184 ∧ Valid f 53920973196667021630799194372565314608543183765492966998992543023104) ∧ (Valid f 53920924988525693861090928113702544373665108099403153515207483981824 ∧ Valid f 3533694130588422883580866758383776694937994184570492238251765402848722944)) ∧ ((Valid f 1031654224414271756942541153680087637102325758553849723275444224 ∧ Valid f 3533748050478543308771938111862866810014659133654292913409162024398618624) ∧ (Valid f 53920921774649605343110421631268756752586186126433711246344825339904 ∧ (Valid f 3291009114642412084309938365114701009975143137824076760094867456 ∧ Valid f 41538375071378158723501671984398336)))) ∧ (((Valid f 41538377508572611066594088192049152 ∧ Valid f 14134776587338266044157033776452053794028592384279858021583203870982537216) ∧ (Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736 ∧ (Valid f 14134776534682170426692323520939150638508761886163639140152203956103151616 ∧ Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312))) ∧ ((Valid f 14134776574174279802401268532658411019885174005749299915358120676469768192 ∧ Valid f 14134776574174229585587385439390706295158033329550256842695751856241508352) ∧ (Valid f 13164036458569648337239753460458804039900572551296307040379469824 ∧ (Valid f 9951877347067627366183337984 ∧ Valid f 10561176550449210828938805248))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 10561175960153400470235250688 ∧ Valid f 657656236166168629747908608) ∧ (Valid f 9942206530806520691491340288 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269119402974031486386176)) ∧ ((Valid f 227079628910326433818099371039267349628146692442158768710299418624 ∧ Valid f 3386448378967042034755640201549380319194999554458632106339628744704) ∧ (Valid f 56539109666690251736179516090226087211732987582314937203629819994725941248 ∧ (Valid f 3593781953189513996067166318551606482822824273528463169121553481728 ∧ Valid f 223788820662939554107573875419414191263506535986265831832706613248)))) ∧ (((Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408 ∧ Valid f 3383157570719655155045114705929527160830359398002739169462035939328) ∧ (Valid f 56539109456065668399065142695103655690745102885053889387256345054295359488 ∧ (Valid f 28269554841572749088323554442780110891284017638733805567669920738658222080 ∧ Valid f 1805118599814990794431250226561220765258988473730086595302071992320))) ∧ ((Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400 ∧ Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160) ∧ (Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712 ∧ (Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ Valid f 783383931110279705217990656))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 40387793781685531468592316416 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866115518904106087081836544) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855167484740919886550678154322015944704 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424)) ∧ ((Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791720059074890338021688700043264 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739861279815625647570387206144) ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739556630509082761018361249792 ∧ (Valid f 266571738286035378831959502959702701569319782171538928135240155136 ∧ Valid f 13743254062746712864081157108104403337377926521710558008960348061696)))) ∧ (((Valid f 263281532640415096242787335575634171140655571541768659804960587776 ∧ Valid f 226156424554913923358055046842743134620505939359433537079837362173998268416) ∧ (Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640 ∧ (Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920))) ∧ ((Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960 ∧ Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240) ∧ (Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728 ∧ (Valid f 210624583337114373395836055367340864638409160820740912646071517184 ∧ Valid f 159268723179309705992490450944))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 812407595513996544692977664 ∧ Valid f 2658455992382229896588644925963239424) ∧ (Valid f 812398150781030805436104704 ∧ Valid f 159230046997815003598190280704)) ∧ ((Valid f 2658456150799869298889651979460542464 ∧ Valid f 159230037553082037858933407744) ∧ (Valid f 2658455992343553715093942531663069184 ∧ (Valid f 773721969286328411135934464 ∧ Valid f 2658455992343544270360976792406196224)))) ∧ (((Valid f 159113990119131999197418487808 ∧ Valid f 2658456150683812420206647578688749568) ∧ (Valid f 159113980674399033458161614848 ∧ (Valid f 2658455992227496836410938130891276288 ∧ Valid f 657665090603324010364141568))) ∧ ((Valid f 2658455992227487391677972391634403328 ∧ Valid f 2658456150645136238711945184388579328) ∧ (Valid f 159075304492904331063861444608 ∧ (Valid f 2658456150645126793978979445131706368 ∧ Valid f 2658455992188811210183269997334233088))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 35835915874844867368919076489095108449946327955754392558399825615420669938962518977415882573280345849856 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958303888566419897470980980736) ∧ (Valid f 35835915874844867368919076489095108449946327955754392558399825615421999166958226522036331044073444999168 ∧ Valid f 54196338099931242204416064996708896232111388470507586379249786814464)) ∧ ((Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344) ∧ (Valid f 276444765629962615093452804211282563885565913182037378133628289024 ∧ (Valid f 54183177277348761074059376327172622110396731627988505305928668545024 ∧ Valid f 904625751349706840219320876459199523352109183271843490140780115404819267584)))) ∧ (((Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904) ∧ (Valid f 263283943047481484736764134675008442170909070662956304812510019584 ∧ (Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144 ∧ Valid f 54143685167973052129047657066791245698277145967213299389208301928448))) ∧ ((Valid f 904625751310214730843611931447480262970732771152257829365574198684452651008 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688) ∧ (Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328 ∧ (Valid f 223791833671772539725044874293632030051323409887750388092143403008 ∧ Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 904625751297053908261130801090791593434458649437600986846493125363334381568 ∧ Valid f 54130521131514482480721835294872434573285750368043826711392575029248) ∧ (Valid f 904625751297050694385042283121658491051921646160862230196101520868725751808 ∧ Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128)) ∧ ((Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800 ∧ Valid f 27203482948572222547901935058771034729061424996735134064217570672640) ∧ (Valid f 452312875786747730007502449101846656860778265498980927811271468955646033920 ∧ (Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080 ∧ Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200)))) ∧ (((Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667037200384 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461682679755557540039833182325425982930944) ∧ (Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679684435331622188523454464 ∧ (Valid f 3618502792878622773728880749483890153928095029750936593277397794783972294656 ∧ Valid f 1809251403602199152635827312180792133401268269618795033042455251537698488320))) ∧ ((Valid f 9269133599142530671442879536277220117315093795437122423596179783680 ∧ Valid f 1809251403602192724883650276242525928636194263065317519741672042548481228800) ∧ (Valid f 1809251403600553648078506106161473127302006277210744872688013593856473825280 ∧ (Valid f 1809251401917202485938912325036939653545836710613406082144861393650846793728 ∧ Valid f 3369993333393829974333376885877453834214546573131854602337144274944))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 170874411047610146069669740544 ∧ Valid f 170835725421382477936616013824) ∧ (Valid f 168398530969039385520408363008 ∧ Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670144130369896795676478135074816)) ∧ ((Valid f 573374653997517877902705223825521735199141247292070280934397209846751986670142911772670624130270031249408 ∧ Valid f 58145549037502136705587991034846537444069954548028178051286448472064) ∧ (Valid f 58132385001043567057433438986052441504805553265192644789836651167744 ∧ (Valid f 57303050704153679212187334518043536850294254388913320538708952219648 ∧ Valid f 57289938089712525851538912107370032963457673212484052949172892991488)))) ∧ (((Valid f 7237005608090059110429878046848086872584847139341474408136874330892135301120 ∧ Valid f 7237005608090033399421169903095022053524551113127564354933741494935266263040) ∧ (Valid f 7237005608083477092200593222770810848187799169709273766719107700167236648960 ∧ (Valid f 7237005581130112443279238252272415637898397898092060287641069538517020835840 ∧ Valid f 7237005607668809943755649300147758614183346842453624328579445574603387174912))) ∧ ((Valid f 13479973333575319897333507543509815336858186292527418409348577099776 ∧ Valid f 200546890827141411848245477376) ∧ (Valid f 198225753253481323832809619456 ∧ (Valid f 170141183658540242480257955014331334656 ∧ Valid f 198071010748570651300594712576))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 42245308303523409195519967232 ∧ Valid f 170141183502559797530300040377041682432) ∧ (Valid f 170141183500238659956639952361605824512 ∧ Valid f 39769428224952648647869202432)) ∧ ((Valid f 170141183500083917451729279829390917632 ∧ Valid f 68242570689294722131006151310166259811457144661539028290276432019456) ∧ (Valid f 67452728501780543230771766102538731569065431446034909955869099687936 ∧ (Valid f 57896044686058170067731757141766761015331888685726265918063427404198509019136 ∧ Valid f 67400072355946264638153557907362347812007826314692776910069910470656)))) ∧ (((Valid f 14375333500827721135021080149968833680342303364158157883696367009792 ∧ Valid f 57896044632980775066778935046016075062761990797003137836186675332025776340992) ∧ (Valid f 14322677354993442542402871954792449923284698232816024837897177792512 ∧ (Valid f 57896044632190932879264756145781689855134462554611424620682556997618444009472 ∧ Valid f 13532835167479263642168486747164921680892985017311906503489845460992))) ∧ ((Valid f 57896044632138276733430477553163481659958078797553819489340423951819254792192 ∧ Valid f 53919893334301279589334030174039261347432745170109673637394308399104) ∧ (Valid f 680564734040566303232052748984845860864 ∧ (Valid f 680564734039947333212410058855986233344 ∧ Valid f 680564734010855742289203622387266879488))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 168978815362454407532320391168 ∧ Valid f 680564734010236772269560932258407251968) ∧ (Valid f 680564734000952221974920580196663820288 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043696563287464288317484302336)) ∧ ((Valid f 9173994463960286046443283581208347763186259956673124494950355357547691504354122758099824089680890011058176 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043695354361644673692604563456) ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043387078277642943253054488576 ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721038744803130322767222182772736 ∧ Valid f 231584178545402250848412399478376730309966499849578632188084170778723236184064)))) ∧ (((Valid f 231584178542242882098355683877439189479456386880011779326067697441093906857984 ∧ Valid f 67610491251213713862986377047578223385138020912585095464579512664064) ∧ (Valid f 231584178542032257515018569506966356698750851851781358800699165257897149988864 ∧ (Valid f 231584178532132902098174193954439058821824025377397850167614982760680053014528 ∧ Valid f 57500511251032223939986246389945861882524091754132380784165658820608))) ∧ ((Valid f 231584178531923100267115740184064300251047963188012551344746701328103105363968 ∧ Valid f 231584178531922277514837079583966226041118490349167429642246450577483296145408) ∧ (Valid f 231584178528763731517059024583126759420537850218445698482730227990473776037888 ∧ (Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328 ∧ Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 62450600335593742014837430796043108620934722089208314388428179374080 ∧ Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480) ∧ (Valid f 115792089298081799092467812036358650206374366369472964602257112616272333373440 ∧ (Valid f 115792089293026809092377067074858584877558185618166000023030755276065406451712 ∧ Valid f 692137227724613253217337389088768))) ∧ ((Valid f 651572408517900208179801592168448 ∧ Valid f 221934280964184934045231241980788344966923618211669268038667768675958784) ∧ (Valid f 235522094084428856501743417584646238826436739000629716569143988241563648 ∧ (Valid f 235522094084227989246257811852598082458276611589961362251550128978526208 ∧ Valid f 221718601390847728926920673912486776814917038970935864515447929635340288)))) ∧ (((Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287924553844139883883577374408704 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287607641194082826533478076514304) ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612267642144240488213459905001029632 ∧ (Valid f 226173678657500170596130854056958840945122596644168240290180016035380330496 ∧ Valid f 113530384371318449358478259972155163749140296876945094352184312332036341760))) ∧ ((Valid f 113530384371318047623967288760691067436403976622123757643549124613510266880 ∧ Valid f 113088672605123853276082529133074223297970190938555483454767168761395937280) ∧ (Valid f 113530276531531780755919174840199604848404367364196698032007645897278095360 ∧ (Valid f 113523482624971658794690918752397675901474610803802217807742407787495292928 ∧ Valid f 13803492693581127574869511724554050904942782763548076451172942950170624))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 2658506697593850319716639727979331584 ∧ Valid f 2658506697593840874983676187712159744) ∧ (Valid f 50706024018573909027806441897984 ∧ Valid f 2658496556389048493881429953376944128)) ∧ ((Valid f 904643814250693101976590336614512757295484439361368853822969676687908798464 ∧ Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304) ∧ (Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264 ∧ (Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568)))) ∧ (((Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528 ∧ Valid f 908173194788786340409478302874135755110416307537217529653603478098524766208) ∧ (Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368 ∧ (Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680 ∧ Valid f 454095655936471725881666274708280730900169214829849391624614638988201820160))) ∧ ((Valid f 1782807353206944446386373508369132810425678392293460548477234250126458880 ∧ Valid f 454095224577326658409473819026314880548170777798141153178448724123273134080) ∧ (Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712 ∧ (Valid f 324518553658426726783156020576256 ∧ Valid f 110427941548649020598956093796432407239217743554726184882600387580788736))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 42546329495941694441632453233670619136 ∧ Valid f 42535947437525825242834195234418589696) ∧ (Valid f 42535944902224624786375427425384267776 ∧ Valid f 3809763983428391210663985235976918049753012152638053378449713371537211392)) ∧ ((Valid f 14474287224518396050497870516320479562676846127563957320394404501958093176832 ∧ Valid f 3755412730947415520837936533561486474314959669482211584327808493274791936) ∧ (Valid f 14477765704677178494646737633275067183504881486485931195218206414166888022016 ∧ (Valid f 3754550012705488717780794877896044633088320484141400781809462548476461056 ∧ Valid f 3754550012654066700376479810491716602839327867010302076505434577138876416)))) ∧ (((Valid f 14474232873265915074808044467618064131101408075080801478600282597079830757376 ∧ Valid f 221718601390646861683314153488664199365916461880585458581617490081611776) ∧ (Valid f 14474232010547673148004987325962398689260181435895460667797764251135032426496 ∧ (Valid f 14474232010547621725987583010894994361229932443278329569092460223163694841856 ∧ Valid f 220855883148720058626172497823222358139277276539774656063271545283280896))) ∧ ((Valid f 883423532389192164791648750371459257916338096867076892875068348810919936 ∧ Valid f 170143789750103905434246588252261711872) ∧ (Valid f 170143779608899103608411517016124424192 ∧ (Valid f 57896983256161466916530248781896492973244345352453620034283498304733920100352 ∧ Valid f 57896931493063865987301843021227525895553451969136328756384334585802241605632))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 886874405768275516398407369224027945283334660645183817530667443245023232 ∧ Valid f 57896928042190692592019997194335246816067549441926441118353045090137697943552) ∧ (Valid f 11074195643593812052038149155586048 ∧ Valid f 231588816448177434106007126173315265867644016476510426578680237232104652406784)) ∧ ((Valid f 231587946828137738494969909394076618962437007636779933109974286754052453695488 ∧ Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888) ∧ (Valid f 231587933024645867666120995127585971892977381409814480137133993218935680401408 ∧ (Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168 ∧ Valid f 20769187434139310514121985316880384)))) ∧ (((Valid f 7067388259113537318333190002971674063309935587502475832486424805170479104 ∧ Valid f 207691874351064511698136886566453248) ∧ (Valid f 207691874341393105143471652982489088 ∧ (Valid f 11339976339040063540710603983016689664 ∧ Valid f 706152372770407964037064534171582464))) ∧ ((Valid f 706152372760736557482399300587618304 ∧ Valid f 10675362974972905718373401201228120064) ∧ (Valid f 10675362341157277010815617486274166784 ∧ (Valid f 10675362341147605604260952252690202624 ∧ Valid f 41539008703250141699861752383012864))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 296830306882768567369993980124810310659017294675103984964429841817160122368 ∧ Valid f 3689176671257266480169925181551213861047786376676292384557913748298990092288) ∧ (Valid f 70674098270708710388450257365837436790144744972180138649444096880586784768 ∧ Valid f 70673882594426382297974312114026678998214056884990230056131407778402009088)) ∧ ((Valid f 70673882591135373184098147800149685062278529388599912916673617612796592128 ∧ Valid f 3858793989475991375809921741622534038567224830776351804537587943623081590784) ∧ (Valid f 240291200813151277937970872185346856517652510985049650035805603102493507584 ∧ (Valid f 240291200809860268824094707871469862581716983488659332896347812936888090624 ∧ Valid f 3632637780863931518828378018863561164698352281073427958222602198686508253184)))) ∧ (((Valid f 3632637565187649190737902073611750406906421592986238049629289509584323477504 ∧ Valid f 3632637565184358181624025909297873412970486065489847732489831719418718060544) ∧ (Valid f 14134992201091420956427149426373982648779961282125803720819858165920169984 ∧ (Valid f 14134992197800411842550985112496988712844433785735486581362068000314753024 ∧ Valid f 14134776521518083752075039860686230920913745698545577988049378898129977344))) ∧ ((Valid f 45401443731028532783870659902700519424 ∧ Valid f 2866147865949910477176502107320090624) ∧ (Valid f 2866147865911224850957841172984233984 ∧ (Valid f 207691874380078731377895186014142464 ∧ Valid f 15449310734422192577876353346496079502395519194280412169815324624102667321344))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ Valid f 975299579757668149933045211491822798453487805129642283250364101357893320704) ∧ (Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ Valid f 70674745309428722006870320455931302977997606317946897990421121611599970304)) ∧ ((Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584 ∧ Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616) ∧ (Valid f 173505791824799800034975065337218727936 ∧ (Valid f 3364618505535370129122973594960265216 ∧ Valid f 3364608364485310808198434155697012736)))) ∧ (((Valid f 3364608364330568303323790418353586176 ∧ Valid f 170847345974434770115002663190283681792) ∧ (Valid f 170847335833384710794078123751020429312 ∧ (Valid f 170847335833229968289203480013677002752 ∧ Valid f 706162514120280888226032008761966592))) ∧ ((Valid f 706162513965538383351388271418540032 ∧ Valid f 706152372915479062426848832155287552) ∧ (Valid f 59040961516634490757355469284825365124891201897995683104591592822394182434816 ∧ (Valid f 1144920348849566440851870497859342336768935790729887170056078399699729514496 ∧ Valid f 1144916898029049191404255373830370212098044781334848632563075374064773103616))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256 ∧ Valid f 58136339270341131375890714681822921983300256368349852283226608028594473009152) ∧ (Valid f 58136335819520614126443099557793949858629365358954813745733605002959516598272 ∧ Valid f 58136335819467957980621080928771917955654396919012568671502280360309829926912)) ∧ ((Valid f 240294651735689809939500770827927070507099251689017811198090580265063677952 ∧ Valid f 240294651683033664117482141805895167532130811746772736966765937615377006592) ∧ (Valid f 240291200862516414669867017776923042861239802351734199473762911980420595712 ∧ (Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464 ∧ Valid f 683887803831339216609152847702313140224)))) ∧ (((Valid f 2824650055862153533405553085674160128 ∧ Valid f 683223230398884935995540367016049246208) ∧ (Valid f 683223230398265965976041792066675539968 ∧ (Valid f 683223189834065728692343634309622530048 ∧ Valid f 2658496557008009068935267340588679168))) ∧ ((Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780887728225158152175533162496 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780578243215408864700846309376) ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335157498478124573559785822319804416 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850669914052810859949264761855602337802878976 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254252101031151170983173721828303568896))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 232714974399583250399202855287363008110720463927499468552886106309701983535104 ∧ Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584) ∧ (Valid f 232714960596090556818124320275158992000137026130150334105988795636563411206144 ∧ Valid f 1130782121668790554319464631179012348964397663506996217874725843245773881344)) ∧ ((Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608 ∧ Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088) ∧ (Valid f 961178606942759239758003083311708282028397006756071244792362321060254711808 ∧ (Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ Valid f 232488817975291617205065233064575622984162013093568199220122340367846403473408)))) ∧ (((Valid f 232488804172009548207274772568459734485478449055988045070150328265306577829888 ∧ Valid f 904639500869850941260377420595643332989384626924861332008270574528766148608) ∧ (Valid f 116838069601516658028916641750581495919348978016018797728452679152856895324160 ∧ (Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440 ∧ Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680))) ∧ ((Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040 ∧ Valid f 116809800048480203879667828919223463444829471826103192772060633279591151042560) ∧ (Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312 ∧ (Valid f 180816545804092717414516764718558871552 ∧ Valid f 180816545801616837336522464921064046592))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 10675362343623485683405921754978189312 ∧ Valid f 76002693338506980321355125291957382876835047308001625102559012354803332284416) ∧ (Valid f 18106648719848882609765792216844262724069923394656582658333418958486268542976 ∧ (Valid f 61528737397813230217919051643918292611379918833668331960719255654007981473792 ∧ Valid f 61528682184684954226757209659454738616645662683347715360831207243848678899712))) ∧ ((Valid f 61528682183842455893604911595102228169046167644271794173130012961453692157952 ∧ Valid f 3632637566026856515167876584341618463880538770002672916605613847531615158272) ∧ (Valid f 723100678744101551715430450113762295808 ∧ (Valid f 42535944912128145102964277449418866688 ∧ Valid f 249676913273846143680116134337170894173427882870774575662450180717837847363584)))) ∧ (((Valid f 246114949591252920871676206575673170445519675334673327842877022616031925895168 ∧ Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488) ∧ (Valid f 246058410485180012573914178772572732148492669527874266338229925648148566376448 ∧ (Valid f 14474232013917615060166038729530293327830154030797781312132329192460258377728 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818726921024078983219286509833309650944))) ∧ ((Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818725622949864349516991063227654733824 ∧ Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874818394614025132754255672244086666952704) ∧ (Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874813410009040939319732282967610615660544 ∧ (Valid f 9850501549098619803069760025035903451269934817616361666987073351061430442874478444554103140519760523588419968827392 ∧ Valid f 293098725881956619669052606670934607135507543396506510932928187242262126657536))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 289706379517582121756252675469508203585118774314505322533334703335780296687616 ∧ Valid f 289481106516822877754230805038163481474350770117653681116174198545115487666176) ∧ (Valid f 289480223106770461895641333286746617558602671712523815517965423982566646480896 ∧ Valid f 175610905180959356548813160966882096626509144017645024495997357080702290493440)) ∧ ((Valid f 175610905174219369883594776452062013045713183705037654994387802821542396559360 ∧ Valid f 175610463469193161954300040576353581087839134502472722195283415540267975966720) ∧ (Valid f 175497826968813539953289105360681220032455132404046901486703163144935571456000 ∧ (Valid f 173801653786626290996889139759968018257260747863046307286906421191694656471040 ∧ Valid f 59818815943643161126811451392040858964198106707806377060565361933905169481728)))) ∧ (((Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784 ∧ Valid f 853364373452372315432772807887069118464) ∧ (Valid f 853364373293915990441137620847400321024 ∧ (Valid f 850705917460802483723858681913927532544 ∧ Valid f 683223189991903083737978992318604115968))) ∧ ((Valid f 304858859945121545763620483968186132394937381502506797510134420395833786630144 ∧ Valid f 303954234301874906321175115237139788288872971094580769448657302982979185803264) ∧ (Valid f 303954234247955012999428039118579119642505288593721813435780868909700034330624 ∧ (Valid f 290388382484586578104333277437101629750310288387095478243118465607247230664704 ∧ Valid f 290384848844376914669975390431434174087317894766576015850283367357051865923584))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 290384848790457021348228314312873505440950212265717059837406933283772714450944 ∧ Valid f 289483756841339938661887908706055285644245877979169450181641348194392629837824) ∧ (Valid f 289480223147210381905782945581827161334885801857791031775929815870918113624064 ∧ Valid f 246962815380383341386136271053176208642341650516960804335486773354084442308608)) ∧ ((Valid f 232492337919848373726849064522091705997714557401549485068470818565497886343168 ∧ Valid f 232488804225718816970744101397863581688354481280171066662759286242023370129408) ∧ (Valid f 231587712222681840962656619672484693245282464492764500994117267079364134043648 ∧ (Valid f 268223286083901693356861450084948732056274133574427982836023488293134925824000 ∧ Valid f 268223286056941746695987912025668397733090292323998504829585271256495350087680)))) ∧ (((Valid f 268221519236836914978808968522834669901594095513738773633167722131397667717120 ∧ Valid f 267770973235318426974765227660145225680058087120035490798846712550068049674240) ∧ (Valid f 260986280506569431149165365257292418579280548956033113999659744737104389734400 ∧ (Valid f 239275263774572644507245805568163435856792426831225508242261447735620677926912 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640))) ∧ ((Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840) ∧ (Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040 ∧ Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640) ∧ (Valid f 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240)) ∧ ((Valid f 630432099142311667396464641602297820940561378016953038744041038792379757164829601931436228866360933264957570220556288 ∧ Valid f 10086913586276986678343434265636765134159698802928660239051631455811352982324160148670860130038740687058548287894192128) ∧ (Valid f 40347654345107946713373737062547060536460938562646123280035920790272067302834017898237016613790355899198038584449826816 ∧ (Valid f 645562469521727147413979793000752968582485733756995384099721707479486353713031172889560146288822660141987844515562520576 ∧ Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048)))) ∧ (((Valid f 645562469521727147413979793000752968583375017002337972480574732644353076845344286371792265820645694387168617351197229056 ∧ Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496) ∧ (Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856 ∧ (Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648 ∧ Valid f 165263992197562149737978827008192759957344004352598520955027131556954387672408137311178820050085297763115166041906490638336))) ∧ ((Valid f 10576895500643977583230644928524336637258360265212950966696219648204139697594266346881131646077948182380937200970784149864448 ∧ Valid f 169230328010303641331690318856389386196075484176640443595011930514061529594308989344926542151609616545802828086976390142885888) ∧ (Valid f 676921312041214565326761275425557544784290280693208420005622205284805177263796102938671855769310955308752878922194329320554496 ∧ (Valid f 173291855882550928723650886508942731464777321096326320399613115627337645384889414724812078485787766134711770162896293649727881216 ∧ Valid f 2644223875160994395807661232131084159562280350062018198216286305171033584995473458699430700479093127836944596606360120983552))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 2707685248164858261307045101702230179137394243039900767510999156568039531323981500575373679819794038724180184203001942301999104 ∧ Valid f 173291855882550928723650886508942731464777565872606740841476051479537905148271651668073799055367443863075397264836229505998651392) ∧ (Valid f 2772669694120814859578414184143083703436437324037434780063800658305745381216045673268049804777998298329379657541152078095661924352 ∧ Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016)) ∧ ((Valid f 40347654345107946713373737062562974879966766185505589619919750712830833690838658793046303492262734720090388130091237376 ∧ Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136) ∧ (Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432 ∧ (Valid f 165263992197562149737978827008192823614475431193760500710089961611668980667465138516805134989317863536313420610527907807232 ∧ Valid f 10830740992659433045228180406808920716803211822728594257543241572827036753747158639208142055173812783112232080288399790729854976)))) ∧ (((Valid f 693167423530203714894603546035770925859363898340995954553403450864706499221537839309201843557364412080517100402821310045516464128 ∧ Valid f 10086913586276986678343434330821916376803968013829416376094864265133893370813245936878546540590739996473271363387260928) ∧ (Valid f 161390617380431786853494948315373393388310166812416731581016310937437464973362534684709328959348816057170722846165434368 ∧ (Valid f 10576895500643977583230644928525379599674358184304668952746846326008951011598538492563353070945514000786938220793939632324608 ∧ Valid f 42307582002575910332922579714098389511437782966590167478409988499180428990941483092172435172051847673471316397995060830928896))) ∧ ((Valid f 2644223875160994395807661232135256008993151759361802653908457587571456572215473220742059657399138912292280161674357031043072 ∧ Valid f 676921312041214565326761275425561716633965928382928646324250228767465363633253045962435054305908729456835316427198182501384192) ∧ (Valid f 693167423530203714894603546035770930030958948376981648470396665016061800784813675987831042828850534802120704655664467220841365504 ∧ (Valid f 2772669694120814859578414184143083707608286754908844079848256350477027781639032893267811847406955218375164112876717146092571983872 ∧ Valid f 10086913586276986678343450953035483266210431964346233796620658445115985684853051127784613272342146065300793819909849088))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 2521728396569246669586125564788681397285402691023059780763016115937020774972064859331490817778357181080377061640503296 ∧ Valid f 161390617380431786853495215248567732259366911429539740745930535121855770957648818044553812357474337044812701118557585408) ∧ (Valid f 2582249878086908589655919439001391364443466092206936784024673681878712916598437438009846331057603554015971924843008360448 ∧ Valid f 1652639921975621497379788270081927599571011707410703048211621988186014478090778364562973026099288212118978030062558395760640)) ∧ ((Valid f 10576895500643977583230644932796310709096295092218542920893484953595901704494287073097110582679884009122740492446297906741248 ∧ Valid f 2707685248164858261307045101706502153208987401586485917602260569673171529948644578039869089176718246187294885554541599788105728) ∧ (Valid f 693167423530203714894603546035775197833181110664118933836032234257884532360451119065533495609250538963799364021450938881417412608 ∧ (Valid f 10576895500643977583230646022149699028760437113679613067365063400975208106387199746088330572011944157249421004156962244395008 ∧ Valid f 173291855882550928723650886510036356827168823173174787061713784471090416453298207658211285684713700130686638646699479827822411776)))) ∧ (((Valid f 173291855882550928723650890988432215820385738325873097085043530031704826207150671239976602309092465991408841446842709782525116416 ∧ Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232) ∧ (Valid f 169230328010303641331708236814326808629756058377100539691095064754225759752774904444056148207536554208546397298352152582815744 ∧ (Valid f 676921312041214565326779193383494967217970854893668516101705339524969407422262018037801461825237892971496448133570091760484352 ∧ Valid f 43322963970637732180912739545193620288628013762285378534592968420267435811659179559912407805712150349059300718291876982684647424))) ∧ ((Valid f 173291855882550928723650904426900668887211001670526780495709198761577809615047880639911208091843693072374513732107669412167811072 ∧ Valid f 2582249878086908661327750921692746612167858771019440412723315268049432738816492425470985231045288083623982956664175198208) ∧ (Valid f 661055968790248599023587139782460774566242835942471436184541451185914576353110997056030550317480435099779291809714786009088 ∧ (Valid f 42307582002575910333209267041096105487969252321626758901817093521208005779591124737735474827652838831254589888740260642291712 ∧ Valid f 173291855882550928723651173196269730223716268563600448709022573359037477772992068638603323746868234691687959437406862005021704192))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 161390617380432933602802943285944047556054263095296867834410793924352345170472268125790878822412649474020503311139995648 ∧ Valid f 2582249878086909736405227167038767679740153443872693911113153940681209490811260888091083397522541866445179727035590770688) ∧ (Valid f 10576895500643977601578633856444908730141042089845195034926900637736741649681692248298410375743323022121607817281379225305088 ∧ Valid f 2707685248164858261325393090630150751230032148584112569716293985357312369893831983215070388969781685200293752879376681106669568)) ∧ ((Valid f 173291855882550928723669234497870652036870203778150952643681346308327177986841502150713495764517431509551510833512604244803321856 ∧ Valid f 11090678776483259438313675084561262734317841188070428717377444694978398577471492392870612719799567020268029403994039168321389068288) ∧ (Valid f 2644223875160995570078952619047698104053917126525638564979869635257558518590731149405269399063082871239864040484444949184512 ∧ (Valid f 676921312041214566501032566812474158729026693750092482235321640815151465579628303891098264047572673415782900306008270419525632 ∧ Valid f 10830740992659433046402451698195837330493322624081452010447527136230024418969370575766004536401599448674783917010367053972897792)))) ∧ (((Valid f 10576895500951805756639976797370266638036846910280684971604892026483838702001651234542849324937118512677747795844175514042368 ∧ Valid f 676921312041522393500170607294403474785068767338276154010530877663084876268203487826333573448170125639049689517067720684732416) ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ (Valid f 43322963970638040009086130959104528796195111674729986172501793958405551280505121029700939917335082581726853959675374611608895488 ∧ Valid f 693167423530204022722776955367639771789110051215936995978082945664957420297448626429694941347992796198302919028754336759024713728))) ∧ ((Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840) ∧ (Valid f 2644223894861997494004900838270604209385425634396994512371318515071769867068106269049362147465994266832822668503407428370432 ∧ (Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ Valid f 169230328030004644429887558462528906246143405741395861772102814924222029258618565416997043178274246048425808098809293721042944))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 2707685248184559264405242341308369699187217388324235743825154188777940267606054133385723611266780939863176062274898989609385984 ∧ Valid f 693167423530223415897701743275377065379159340650856683662255127876989301098108528620879350131340601657475245198171296271238692864) ∧ (Valid f 11090678776483279139316754933811940953265798373310168840551553555181819205369204615020783373021864019522692286303434690629891784704 ∧ Valid f 22300745198530623141535718272648361506045952)) ∧ ((Valid f 5708990770823839524233143877797980545547763712 ∧ Valid f 91343852333181432387730302044767688728764219392) ∧ (Valid f 365375409332725729550921208179070754915056877568 ∧ (Valid f 374144419156711147060143317175368453033018242629632 ∧ Valid f 23945242826029513411849172299223580994113167528296448)))) ∧ (((Valid f 1532495540865888858358347027150309183623242721810972672 ∧ Valid f 6129982163463555433433388108601236734492970887243890688) ∧ (Valid f 98079714615416886934934209737619787751887534195902251008 ∧ (Valid f 6277101735386680763835789423207666416120802188537744064512 ∧ Valid f 1606938044258990275541962092341162602526925360265662480515072))) ∧ ((Valid f 6582018229284824168619876730229402019950286275648153520189734912 ∧ Valid f 26328072917139296674479506920917608079801145102592614080758939648) ∧ (Valid f 421249166674228746791672110734681729276818321641481825292143034368 ∧ (Valid f 26959946667150639794667015087019630673716372585054836818697154199552 ∧ Valid f 1725436586697640946858688965569256363117847845443509556396617868771328))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 452312848583266388373324160190187140053165105595943369152034994591191007232 ∧ Valid f 28948022309329048855892746252171976963402566758140375625730239653836224462848) ∧ (Valid f 87112285931760246646623899502532662132992 ∧ (Valid f 1393796574908163946345982392040522594127872 ∧ Valid f 356811923176489970264571492362373784096735232))) ∧ ((Valid f 1427247692705959881058285969449495136386940928 ∧ Valid f 22835963083295358096932575511191922182191054848) ∧ (Valid f 1461501637330902918203684832716283019660227510272 ∧ (Valid f 23384026197294446691258957323460528314563640164352 ∧ Valid f 93536104789177786765035829293842113258254560657408)))) ∧ (((Valid f 1496577676626844588240573268701473812132072970518528 ∧ Valid f 95780971304118053647396689196894323976452670113185792) ∧ (Valid f 24519928653854221733733552434404946937971883548975562752 ∧ (Valid f 392318858461667547739736838950479151007550136783609004032 ∧ Valid f 1569275433846670190958947355801916604030200547134436016128))) ∧ ((Valid f 100433627766186892221372630771322662657932835016603905032192 ∧ Valid f 105312291668557186697918027683670432319204580410370456323035758592) ∧ (Valid f 1684996666696914987166688442938726917107273286565927301168572137472 ∧ (Valid f 6901746346790563787434755862277025452471391381774038225586471475085312 ∧ Valid f 115792089237316195423570985008687907853610267032561502502920958615344897851392))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert123457
namespace Cert123457
open Q7.Orbit123457
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,53,38,56]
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
  if b then [7,11,13,14,19,22,25,26,28,31,35,41,42,44,47,50,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,29,30,33,43,45,51,63]
def which (s t x : Nat) := if x = 99 ∨ x = 99 then s else t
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
end Cert123457
namespace Q7.Orbit123457
open Cert123457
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
end Q7.Orbit123457
namespace Q7.Orbit123457
open Cert123457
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
end Q7.Orbit123457
namespace Q7.Orbit123457
open Cert123457
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 53 38 56 = [1,2,3,4,5,7] := by decide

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
end Q7.Orbit123457
namespace Cert123457
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 7, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 35] (by decide)), ⟨(m.upC 3 0 [7, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [5, 6, 0] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [5, 0, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [5, 3, 15] (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [5, 15, 23] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩, ⟨(m.upC 7 0 [3, 15, 39] (by decide)), ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 27, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 43] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 11 0 [15, 27, 43] (by decide))⟩, ⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 43] (by decide)), ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 4] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [14, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 4, 28] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 5, 45] (by decide)), ⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.upC 13 0 [15, 9, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 9, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), (m.upC 13 0 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 29, 45] (by decide)), ⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 29] (by decide)), ⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)), ⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)), (m.upC 15 0 [14, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 31, 47] (by decide)), ⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 7, 47] (by decide)), ⟨(m.upC 15 0 [13, 31, 47] (by decide)), (m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [7, 31, 47] (by decide)), ⟨(m.upC 15 1 [14, 13, 11] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 11, 7] (by decide)), ⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [19, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [16, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 23, 3] (by decide)), ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 27] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [17, 27, 3] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 27, 3] (by decide)), ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), ⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 23, 3] (by decide)), ⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩, ⟨(m.upC 19 1 [23, 3, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [22, 16, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 5, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 6] (by decide)), ⟨(m.upC 22 1 [23, 20, 18] (by decide)), (m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 7] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 26, 56] (by decide)), ⟨(m.upC 24 1 [25, 28, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 9] (by decide)), ⟨(m.upC 25 1 [27, 29, 57] (by decide)), (m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [27, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [27, 24, 10] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), ⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 19] (by decide)), ⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 30, 12] (by decide)), ⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 25] (by decide)), ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)), (m.upC 30 0 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), ⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.upC 30 0 [26, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 14, 62] (by decide)), ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 26, 22] (by decide)), ⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 14, 62] (by decide)), ⟨(m.upC 30 1 [26, 22, 14] (by decide)), (m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 29, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 29, 63] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 15] (by decide)), ⟨(m.upC 31 0 [30, 27, 63] (by decide)), (m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 23, 63] (by decide)), (m.upC 31 0 [30, 15, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27, 23] (by decide)), ⟨(m.upC 31 0 [29, 27, 15] (by decide)), (m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 15, 63] (by decide)), ⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 23] (by decide)), ⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [30, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 63] (by decide)), ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 15] (by decide)), (m.upC 31 1 [27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [36, 40, 0] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [32, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 1 [37, 38, 44] (by decide)), (m.upC 36 1 [38, 32, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [38, 44, 4] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 53, 5] (by decide)), ⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [45, 53, 5] (by decide)), (m.pinC 38 0 (by decide))⟩, ⟨(m.pinC 38 1 (by decide)), ⟨(m.upC 38 0 [39, 34] (by decide)), (m.upC 38 0 [39, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34] (by decide)), (m.upC 38 0 [36, 54] (by decide))⟩, ⟨(m.upC 38 0 [34, 54] (by decide)), (m.upC 38 0 [54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36] (by decide)), (m.upC 38 1 [39, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 46] (by decide)), ⟨(m.upC 38 1 [39, 54] (by decide)), (m.upC 38 1 [39, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 34] (by decide)), (m.upC 38 1 [36, 54] (by decide))⟩, ⟨(m.upC 38 1 [34, 46] (by decide)), ⟨(m.upC 38 1 [34, 54] (by decide)), (m.upC 38 1 [34, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [46, 54] (by decide)), (m.upC 38 1 [46, 6] (by decide))⟩, ⟨(m.upC 38 1 [54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54, 6] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 44, 56] (by decide)), ⟨(m.upC 40 1 [41, 32, 56] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 1 [42, 32, 56] (by decide)), (m.upC 40 1 [42, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 40, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 40, 10] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [47, 35, 11] (by decide)), ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), (m.upC 45 1 [44, 47, 41] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), ⟨(m.upC 46 0 [47, 38, 62] (by decide)), (m.upC 46 0 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 38] (by decide)), (m.upC 46 0 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [44, 42, 38] (by decide)), (m.upC 46 1 [44, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 38, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.sepC 47 (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 63] (by decide)), ⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 63, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), ⟨(m.upC 49 1 [51, 53, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 34] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [48, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.lowC 50 1 [48, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), ⟨(m.pinC 53 0 (by decide)), (m.pinC 53 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61] (by decide)), (m.upC 53 0 [49, 61] (by decide))⟩, ⟨(m.upC 53 0 [61, 21] (by decide)), (m.upC 53 1 [52, 55] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 61] (by decide)), (m.upC 53 1 [55, 49] (by decide))⟩, ⟨(m.upC 53 1 [55, 61] (by decide)), ⟨(m.upC 53 1 [55, 37] (by decide)), (m.upC 53 1 [55, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61] (by decide)), (m.upC 53 1 [49, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37] (by decide)), ⟨(m.upC 53 1 [61, 21] (by decide)), (m.upC 53 1 [37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.upC 54 1 [52, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 23] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 40] (by decide))⟩, ⟨(m.upC 56 0 [57, 24] (by decide)), ⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 24] (by decide)), (m.upC 56 0 [60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 40] (by decide)), ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩, ⟨(m.upC 56 1 [57, 48] (by decide)), (m.upC 56 1 [57, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), ⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩, ⟨(m.upC 56 1 [48, 40] (by decide)), ⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 41] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 25] (by decide)), ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 25] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 42] (by decide)), ⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 62] (by decide)), ⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩, ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.upC 58 1 [56, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 63, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [63, 51, 27] (by decide)), ⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)), (m.upC 59 1 [58, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 60 0 [62, 56, 44] (by decide)), (m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 28] (by decide)), ⟨(m.upC 60 1 [62, 56, 52] (by decide)), (m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 29] (by decide)), ⟨(m.upC 61 0 [53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 53, 29] (by decide)), ⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), ⟨(m.upC 63 1 [62, 59, 55] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 5 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 3 (by decide)), (m.bitC 9 1 (by decide))⟩, ⟨(m.bitC 9 2 (by decide)), ⟨(m.bitC 9 3 (by decide)), (m.bitC 9 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩, ⟨(m.bitC 11 2 (by decide)), ⟨(m.bitC 11 4 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 14 4 (by decide))⟩, ⟨(m.bitC 14 5 (by decide)), (m.bitC 17 1 (by decide))⟩⟩, ⟨⟨(m.bitC 17 2 (by decide)), (m.bitC 17 3 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), ⟨(m.bitC 18 5 (by decide)), (m.bitC 19 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 4 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), ⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 4 (by decide)), ⟨(m.bitC 26 5 (by decide)), (m.bitC 27 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 29 1 (by decide)), (m.bitC 29 2 (by decide))⟩, ⟨(m.bitC 29 3 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨⟨(m.bitC 31 0 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), ⟨(m.bitC 35 0 (by decide)), (m.bitC 35 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 42 0 (by decide))⟩, ⟨(m.bitC 42 1 (by decide)), ⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 4 (by decide)), (m.bitC 43 3 (by decide))⟩, ⟨(m.bitC 43 5 (by decide)), ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 4 (by decide)), (m.bitC 47 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), ⟨(m.bitC 50 2 (by decide)), (m.bitC 50 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 62 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩, ⟨(m.bitC 62 5 (by decide)), (m.poolC true [7] [] 0 0 (by decide))⟩⟩, ⟨⟨(m.poolC true [11] [] 0 0 (by decide)), (m.poolC true [13] [] 0 0 (by decide))⟩, ⟨(m.poolC true [14] [] 0 0 (by decide)), ⟨(m.poolC true [19] [] 0 0 (by decide)), (m.poolC true [22] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25] [] 0 0 (by decide)), (m.poolC true [26] [] 0 0 (by decide))⟩, ⟨(m.poolC true [28] [] 0 0 (by decide)), ⟨(m.poolC true [31] [] 0 0 (by decide)), (m.poolC true [35] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [41] [] 0 0 (by decide)), (m.poolC true [42] [] 0 0 (by decide))⟩, ⟨(m.poolC true [44] [] 0 0 (by decide)), ⟨(m.poolC true [47] [] 0 0 (by decide)), (m.poolC true [50] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [59] [] 0 0 (by decide)), (m.poolC true [62] [] 0 0 (by decide))⟩, ⟨(m.poolC false [3] [] 0 0 (by decide)), ⟨(m.poolC false [5] [] 0 0 (by decide)), (m.poolC false [9] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [10] [] 0 0 (by decide)), (m.poolC false [12] [] 0 0 (by decide))⟩, ⟨(m.poolC false [15] [] 0 0 (by decide)), ⟨(m.poolC false [17] [] 0 0 (by decide)), (m.poolC false [18] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [20] [] 0 0 (by decide)), (m.poolC false [23] [] 0 0 (by decide))⟩, ⟨(m.poolC false [27] [] 0 0 (by decide)), ⟨(m.poolC false [29] [] 0 0 (by decide)), (m.poolC false [30] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [33] [] 0 0 (by decide)), (m.poolC false [43] [] 0 0 (by decide))⟩, ⟨(m.poolC false [45] [] 0 0 (by decide)), ⟨(m.poolC false [51] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert123457
namespace Q7.Orbit123457
open Cert123457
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 53, 38, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem finishSet (cert : ∀ f, Cert123457.Roots f → False) (p : Path) (a b c d e : Nat)
    (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,53,38,56]) : False := by
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact cert (assign p) (linkRoots (h.model cut))
end Q7.Orbit123457
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Packed123457
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348900355)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 40133315338245) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605869319544422404)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558))) (.fork (.fork (leaf 7379454317793767399556) (leaf 14844279480323)) (.fork (leaf 78624544874627) (.fork (leaf 85221614641283) (leaf 94017707663491))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 94018647187587)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017453136196747268) (leaf 81000834017453136398098436)))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 7527046286980976582788) (leaf 1171471))) (.fork (.fork (leaf 43432789811215) (leaf 43433863667727)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 18143082815497) (leaf 26939175837705)))) (.fork (.fork (leaf 26940249612301) (leaf 26940249612297)) (.fork (leaf 44532435656713) (.fork (leaf 97316511015053) (leaf 97316511015049)))))) (.fork (.fork (.fork (.fork (leaf 88520417976457) (leaf 97316510998665)) (.fork (leaf 97317584773261) (leaf 114910844559501))) (.fork (.fork (leaf 97317584773257) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (.fork (leaf 1220629) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 83418980840616371656237060) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957885309074) (leaf 7822230218758660702340)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782145171)) (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)) (.fork (leaf 7896026205551489900690) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 31338296188951) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 48929945346057)) (.fork (leaf 48932092846103) (.fork (leaf 18143619751945) (leaf 31338296188949)))) (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 48929945329673) (.fork (leaf 48932092846101) (leaf 31338296188937)))))) (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 48932092911641)) (.fork (leaf 48932092846089) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 101715631349911)))) (.fork (.fork (leaf 119307817394327) (leaf 101715094462601)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 88520954912905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 119307817394325)) (.fork (leaf 101715094446217) (leaf 119307280490633))) (.fork (.fork (leaf 119309428007061) (leaf 101715631349897)) (.fork (leaf 119307817394313) (.fork (leaf 119309428072601) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 50031738740763)))))) (.fork (.fork (.fork (.fork (leaf 87421711769739) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102815008776339))) (.fork (.fork (leaf 102815008776331) (leaf 120409073901723)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 33537319477275) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 18143888187405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537319477269) (leaf 51129505521685)) (.fork (leaf 33537319477261) (leaf 51131384602653))) (.fork (.fork (leaf 33537050976269) (leaf 51129237020685)) (.fork (leaf 51131384569877) (.fork (leaf 51131384569869) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (leaf 88521223348365)) (.fork (leaf 103914654638229) (.fork (leaf 121506840682645) (leaf 121508719763613)))))) (.fork (.fork (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (leaf 121508719730829))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 34636831121431)) (.fork (leaf 34636696870935) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 88521357615255) (.fork (leaf 105014166282395) (leaf 105014166282391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 122608365609119)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673)))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 123705863954585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 88521223381137))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624741008) (.fork (leaf 8265006124671490523280) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 21442960056323) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 88253503491431971867082756)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 88255274414894044227608580) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120685952419553286) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875364007) (leaf 6715398561535624495238)) (.fork (leaf 8486285992611741450374) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241189) (leaf 31339370061863)) (.fork (leaf 26940786663433) (.fork (leaf 57727649128487) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 31339370061861) (.fork (leaf 26940786647049) (leaf 57727649128485)))) (.fork (.fork (leaf 31338833158153) (leaf 57727112224777)) (.fork (leaf 31339370061833) (.fork (leaf 57728186064937) (leaf 57727649128457)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 97318121824421))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128104984289447))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128104447402121)) (.fork (leaf 97318121808009) (.fork (leaf 128104984289445) (leaf 128104447385737)))) (.fork (.fork (leaf 101716705222793) (leaf 128105521225897)) (.fork (leaf 128104984289417) (.fork (leaf 128105521160329) (leaf 6789194545579406164104)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 102816082665643) (leaf 102816082649251))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810658)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 59926672416805) (leaf 59927477755949)) (.fork (leaf 59926672416781) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 130304007577771)) (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 130304812916909))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 26941189316623) (.fork (leaf 97318524510375) (leaf 105015240155303))))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 35737416622121) (leaf 35737416622097)) (.fork (leaf 35737416572945) (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645356941328)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878470707)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945683)))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163411)) (.fork (leaf 1482805) (.fork (leaf 33538930286629) (leaf 33538930286613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638464533) (leaf 33538661720085)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 101716973740181) (leaf 103916265447589)) (.fork (leaf 103916265447573) (.fork (leaf 134702859493557) (leaf 101716973625493))))) (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 34638441930791)))))) (.fork (.fork (.fork (.fork (leaf 34638441930775) (leaf 31339772698647)) (.fork (leaf 34638307581975) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107957911) (leaf 105015777091751))))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 101717107859607)) (.fork (leaf 135802102669463) (.fork (leaf 105015642841239) (leaf 105015642742935)))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (.fork (leaf 94300641436780481642561560) (leaf 106115288719541)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 9150449853405433594024) (.fork (leaf 9150449853405433594008) (leaf 9150449853405433495704))))) (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 34638710399019)) (.fork (leaf 34638710399003) (.fork (leaf 33539064422427) (leaf 105016045559963)))) (.fork (.fork (leaf 138001528627387) (leaf 103916399648923)) (.fork (leaf 138001394393243) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 35738222026805)) (.fork (leaf 35738222026781) (leaf 33539064504349))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 95509714830349899516968988)) (.fork (leaf 106115557187765) (.fork (leaf 106115557187741) (leaf 103916399665309))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 106115691405495)))))) (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356260897))) (.fork (.fork (leaf 70922862583869) (leaf 35738356228145)) (.fork (leaf 35738356228129) (.fork (leaf 70922862583865) (leaf 35738356162593))))) (.fork (.fork (.fork (leaf 70922862583857) (leaf 70922862583841)) (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481)))) (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 70922862567457) (.fork (leaf 35737953509409) (leaf 70922862534705)))))) (.fork (.fork (.fork (.fork (leaf 70922862534689) (leaf 70922862469153)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 106115691421881)) (.fork (leaf 106115691421873) (.fork (leaf 106115691421857) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 106115691389105) (leaf 106115691389089)) (.fork (leaf 141300197744825) (.fork (leaf 106115691323553) (leaf 141300197744817)))) (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728441) (leaf 106115557105825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 106115288670369) (leaf 141300197695665))) (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))))) (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (.fork (leaf 109414629007491) (leaf 111613652263043)))) (.fork (.fork (leaf 124807791796355) (leaf 116012101427331)) (.fork (leaf 117111747322053) (.fork (leaf 117111478853765) (leaf 7822338331541218279556)))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 8412670172896167501956))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630687948871) (.fork (leaf 118211393167559) (leaf 118211393151171))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 1646665) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 128106595147973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595131529)) (.fork (leaf 128107668906121) (leaf 7969930299079227113608))) (.fork (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)) (.fork (leaf 8560262142083443753096) (.fork (leaf 120410416455883) (leaf 120410416439491))))) (.fork (.fork (.fork (leaf 120410416439435) (leaf 59929625468941)) (.fork (leaf 130305886871693) (.fork (leaf 130306960629957) (leaf 130305886822541)))) (.fork (.fork (leaf 130306960629901) (leaf 78)) (.fork (leaf 206) (.fork (leaf 5436465223) (leaf 5436465167)))))) (.fork (.fork (.fork (.fork (leaf 5302214727) (leaf 7449731147)) (.fork (leaf 7449731143) (leaf 7449731087))) (.fork (.fork (leaf 14027448523) (leaf 14027448519)) (.fork (leaf 14966989007) (.fork (leaf 16040730831) (leaf 14027448463))))) (.fork (.fork (.fork (leaf 13893198023) (leaf 16040714443)) (.fork (leaf 14966972615) (.fork (leaf 16040714439) (leaf 13893165199)))) (.fork (.fork (leaf 16040845519) (leaf 14966972559)) (.fork (leaf 16040714383) (.fork (leaf 71939277558301698440085646) (leaf 53331750412361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 123709085573325)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691523) (leaf 133605361377491)))) (.fork (.fork (leaf 133605092909251) (leaf 133605092909203)) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 51133264076869)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 119311307530389) (leaf 121510330785941)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106587159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232775720983) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 119311441748119) (leaf 122610110881943))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 9076798002144061571270) (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 9076770979996205891734) (leaf 9076798002144061472918)) (.fork (leaf 9076798001593970114710) (.fork (leaf 1777753) (leaf 53332287348821)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 53332287348809))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 104576584825608357357961290) (leaf 104575551798932480008470554)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 138003542139035) (leaf 9224371956933029675210)))) (.fork (.fork (leaf 8191345281055680184474) (leaf 9224371956933029675162)) (.fork (leaf 9224371956933029609626) (.fork (leaf 9224371956382669815962) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555816989)) (.fork (leaf 53332555767837) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 105181121531399715324264476) (leaf 123709890978005)) (.fork (leaf 123709890977949) (.fork (leaf 123709890928797) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)))) (.fork (.fork (leaf 1826911) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 69825364451407)) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (.fork (leaf 69825364353055) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 122610245099727) (leaf 140202699612367)) (.fork (leaf 122610245034143) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 70925010329689) (.fork (leaf 70925010329633) (leaf 70925010313305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010313249)) (.fork (leaf 70925010280481) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123710025179297)) (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 123709890961569)))) (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441489) (.fork (leaf 141302345441441) (leaf 9445746397716005191888)))))) (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 59930430971941)))) (.fork (.fork (leaf 59930162274341) (leaf 130307497681093)) (.fork (leaf 130307766132933) (.fork (leaf 130307766132901) (leaf 130307497435301))))) (.fork (.fork (.fork (leaf 108203214782563847118798918) (leaf 108203214782563847118569510)) (.fork (leaf 108203214782563297027211302) (.fork (leaf 135805324288167) (leaf 9076870068535266394310)))) (.fork (.fork (leaf 9076870068535266394278) (leaf 9076843046387410583718)) (.fork (leaf 9076870068535266164902) (.fork (leaf 9076870067985174806694) (leaf 1908841)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (leaf 66527500509225))) (.fork (.fork (leaf 136904835916005) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144)))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 108) (leaf 236)))))) (.fork (.fork (.fork (.fork (leaf 8389533805) (leaf 8389501029)) (.fork (leaf 8389500973) (leaf 16175177963))) (.fork (.fork (leaf 16980484331) (leaf 16175177957)) (.fork (leaf 16980517101) (.fork (leaf 16175177933) (leaf 16175177901))))) (.fork (.fork (.fork (leaf 16980484325) (leaf 15906676909)) (.fork (leaf 16980484301) (.fork (leaf 16980484269) (leaf 15906480301)))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 69826438094895) (.fork (leaf 140203773485263) (leaf 140203773452495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 62129722695729) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856689)) (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 139104933028083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215895)))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376855) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 70926621139001))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 70926621024345)) (.fork (leaf 70926621024313) (.fork (leaf 70926620893241) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956299961) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 136905641238745) (.fork (leaf 141303956185305) (leaf 141303956185273))))) (.fork (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 138005018534075)) (.fork (leaf 70926889492541) (.fork (leaf 68726792364093) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 139104127525053) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985919))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358953151) (leaf 141304358887615)) (.fork (leaf 141304358756543) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926620958785)))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304359002305) (.fork (leaf 141304358969585) (leaf 141304358969569)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358772929) (leaf 141304224751841))) (.fork (.fork (leaf 141303956250849) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))) (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3252619)) (.fork (leaf 3285391) (.fork (leaf 3416479) (leaf 3449251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3244301))))) (.fork (.fork (.fork (leaf 3260685) (leaf 3195157)) (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3326229)))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3359007)))))) (.fork (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3195173))) (.fork (.fork (leaf 3227941) (leaf 3260709)) (.fork (leaf 3162407) (.fork (leaf 3326247) (leaf 3457321))))) (.fork (.fork (.fork (leaf 3506473) (leaf 3211569)) (.fork (leaf 3244337) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3359031) (leaf 3424567)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3211577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3195197) (leaf 3244349)) (.fork (leaf 3277117) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3440961)) (.fork (leaf 3506497) (.fork (leaf 3375433) (leaf 3490121))))) (.fork (.fork (.fork (leaf 3490133) (leaf 3359063)) (.fork (leaf 3408215) (.fork (leaf 3424599) (leaf 3473751)))) (.fork (.fork (leaf 3490135) (leaf 3277145)) (.fork (leaf 3342681) (.fork (leaf 3391835) (leaf 3490139)))))) (.fork (.fork (.fork (.fork (leaf 3244381) (leaf 3277149)) (.fork (leaf 3375457) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3539297)) (.fork (leaf 3359079) (.fork (leaf 3424615) (leaf 3457383))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (leaf 1179664))) (.fork (.fork (leaf 1245208) (leaf 1277980)) (.fork (leaf 1294366) (.fork (leaf 1376296) (leaf 1425454))))) (.fork (.fork (.fork (leaf 1474612) (leaf 1490998)) (.fork (leaf 1523770) (.fork (leaf 1572928) (leaf 1638472)))) (.fork (.fork (leaf 1736788) (leaf 1753174)) (.fork (leaf 1785946) (.fork (leaf 1835104) (leaf 1884262)))))) (.fork (.fork (.fork (.fork (leaf 2031736) (leaf 2080894)) (.fork (leaf 1114120) (.fork (leaf 1146892) (leaf 1212436)))) (.fork (.fork (leaf 1228822) (leaf 1261594)) (.fork (leaf 1310752) (.fork (leaf 1343524) (leaf 1359910))))) (.fork (.fork (.fork (leaf 1392682) (leaf 1441840)) (.fork (leaf 1507384) (.fork (leaf 1540156) (leaf 1556542)))) (.fork (.fork (leaf 1605700) (leaf 1769560)) (.fork (leaf 1802332) (.fork (leaf 1900648) (leaf 2097280))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert123457.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert123457.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [5100505088,36243146753,37316888578,39464372227,37316954116,39464437765,43759405062,46181904451591,46182978193416,327691245094921,362875617183754,433244361361419,327692318836748,362876690925581,433245435103246,362878838409231,433251877554192,85764323117073,332089291671570,367273663760403,332090902284308,367277421856789,59377117923350,314498179500055,340886458566680,376074588751897,59379265669146,332092513290267,340888606312476,340889143183389,393665701316638,85771840227359,367281180870688,437658516031521,21745600546,20134987811,29798664228,29796829221,56109533222,59867957287,56107698216,64162727977,59867629610,64162596907,53423343660,64163383341,59865794606,64160761903,213327001454640,213326999619633,494836342229042,494836342097971,459649820690484,530025009416245,494836340262966,213330760009783,279301994809400,213330758174777,208931639756858,279301457807419,279301457676348,208930564180029,279301455841342,494840100784191,494840100653120,560811335452737,494840098818114,490440980400195,490440978565188,560810798319685,490439904823366,560810796484679,67921872968,64700450889,67922069578,64699664459,64698615884,67921676365,61477390414,67920889935,67919841360,55034939473,279305753167954,279305751332947,560815093811284,525628572403797,560815091976278,248517815208023,565213677258840,530027155851353,565213676472410,565213675423835,31409670236,31408621661,31945492574,33020807263,33020282976,66311587937,67385329762,65774127203,65773602916,65772554341,67385395302,66310473831,66309425256,67384739945,67384215658,67383167083,60941764716,56645748845,266113223657582,266113222609007,257308539652208,556419732113521,547622564300914,547622563252339,556418656274548,538817880295541,279308438046838,266113761118327,266113760594040,266113759545465,279307900651642,279307900127355,279307899078780,261711419115645,261711418067070,261707123099775,560817778690176,547623101761665,547623101237378,547623100188803,560817241294980,560817240770693,560817239722118,543220759758983,543220758710408,543216463743113,279308974000266,279308972951691,560818314643596,560818313595021,552013630638222,274902873442447,565216899074192,565216898091153,565216897042578,556412214085779,2047366027769437202504731946011995357841557,297428516916035472535095454,262367601409260643979135147,308299550440077369560565935,257524961740813611013540019,28560098883484350048998458406209719,32765309057829366859961,3278899821591627962,31731156341838984480957,297431616041306388665927871,30995067489413514521362696436943045,2080043786180903232202419793005785896487176,32941099394137048382112018778753338,36749247195038332455230,36307137965380717447487,301058688594010056422099271,2466246180445984324117791213903,2535573241531181101801494546779,227318758903189145410723218872064477541,3387313469244589688924498790788,309522645611305503513577861,413466503845205009981180296,2228525420701348331952014068120,3387275987819887341403753875873,309522645052775576902863284,20771713129247969209687263408753079,2535609512847652484794326944187,309522645341069732781689281,4053593748450314690,4612246827345644001,37783526084398934854115,37634799010159976548839,2535563569091029912921209276924,233346445420411470018284030,3909592922470484479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 5506107281622855417650812847358624555506446815120115917118027321799808755046596035335629798330157668923432342139150697411986503773251190246047546087170782862157156924008913750227858920502030470312546056891722232656751208858242218107569601603727383354486383984803693050758540005990005791896560902099680732138809803904734233495320334837799933138635338405661446302036568236068671907261023420701885402763519707523712224366905850283879154233426684863363133148633855744380988694443123139825485589857479754572829276978633303972819746631933777659825659650938341555638520645054035026153612191696268968288940882745764347069933991834594782628077728227246234745015273189998959486773718287488639068272962280563677611489984295559046538658638335613316840794314038267700349249096158836790146100952902778134305442999657392370780648428082619429656064238756634999953826971537919042721547017278358357091288598986635271561303352603454203551138984319828084625314203857444387806116692832323056850855291680422670507153677353506744005954685911019629772459677659526771037847406042694951209369859055908451340090055428941532990353445091868382854317069432605889012835161293155343581516194690297871636785176620244855290776577030875304112197505413468844673353268740383911956371379532724206112703598916257701107273136699442655689698068750948788198453437231982575712686542904799974416898104561486077570742458735229151382273610576919841328543449884134685934585953529653212760119065670950931349560474838250886995057541941363118466070869823527874686550299485644887120203002030574359984478514406615896001951424601766889617073690087430836787223167148722373226254444822246743543114938526825811027304165741833954436266002036548522146610979553628555126013454729614402930644897728227788913962800224393852849699919583662859163798324034614331326347575310482495537273718111549607343421916723301497110068241470334814441460739139025183441592949736512388798300468043466914480217643391997329058127757280591788447795423598591684603355711067534217270391538893929466522327149637047560598762776804569416939461043533248369472598921382181939655875537667889578620617566475971040432773388760319643824999319042001175052354805440309315338475732984884535593869471722585526736216058571192648976501607564230807072939867995791297750805774895168746298621226724098738740877413039428300403537835958073058853312591769575991793141308233600660671774800023686925140572708779104947002321221515975275277998651771843804284402656482106262273971582084914742357663180890345542642593555906802032689087305512052924768060308293768053228072891324951137623695368164237411042798411691554280359100306556270272051281557808233124528771253635892716740163145202929942517991765005591182881520669560206562524730502186165049529945886152954081236267546418110816271624655452600071803124217492186733922907145671399342551417829268145731103315614455958981052688447973364215779724062128377325910846529105295345901014360375273653502483787616173289910279049967119410021874773140402850967336052694633613647569852940881956254122882958699355473060990700003368130763669884966972293228514243293504975164910255585447164685754675779314312808121744381471475931120770699037136003855454710769884724043285078154545916194877244184605394896753932112252047464124253331081453557402055958406958586055965801320856359147188883047846185966997567653160722035041707070732808194991181486508426540255273328497624193547535723999292285059784849073064423182626113321604517477566306859678045306882)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [413484656180051844562356749,4468063446193113615,32027385115327491705361,309516889614561584998287908,29047797865893565957614837072693828,2080043768736654208425016406977043578456649,29047797865893565957557651730238075,301058687440943402325248637,253902507383846797590993801917698378380,4219209175644221045885297724099,68174284819140,103362415004357,349683625462470,384867997551303,349683088329416,384871755647689,134153573403338,134152499399371,389273560976076,415662914046669,389273560189646,415661840042703,380475319683792,415661839256273,120960507808466,129757137701587,402469848451796,411265941474005,411266478344918,191334621350615,226522751535832,472843961993945,472843424991962,508032092179163,472843423025884,481641128889053,204529832725214,486039175203551,450852653796064,486039173368545,191337842969314,200134472862435,472847183612644,468448599706341,481643813505766,472846644644583,230924555029224,222119872072425,512433896721130,512433895672555,503629212715756,253911594992786039085317882762172861168,18256367485955688252913615849097974,275660472618767106948860663,565213673032440,35420847467540533775101,2545476757417759109376891292434,1399390646263719170292468589993832884276081,170826244583587248830541116001502268297,2545509406679660676455995575182,1399408595628667459849861147022226508254141,11106604205183368936911739455811030022720850884,11463960659910105541789024994743142314911108094,565216898878463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 763917977965533082049691382366653981428769529462553647793415461657657410920356452253154105740665325954331672531757899398435214175960799836026410071511697222113172269141524359975769033579136495807685606536856255979646741039921200001812108027743932293149018404781529387111370631959605327933392057011884983102981550691478729430564370412389388315681927403968891980412601150657185010751686955359113594174962617497323724550340874974220075116274458093908075292593694515169030904701282174263616053498828430216142793662389344577844570771958557385505701743392105839911389709418587567195683124225314003795106958735023884654162655835505215604457268599616902356443441240239769796166673540983794122205283267449421810844446786651379847160626322447597733106919240553003884986599497267257324460779068570398514934633516920882606506202378264914822884469652635261775419152618387988684495409413101808975835556033842769299188510871529606093080400094647547347465546053882238594059937567730979209963284692104963590139746851970461501210761820733796198480136039757030032893977012226920202469240145499036260449561887183128146128828604218910219538803532237395696339160735755609249470474393867316655811226501558889247000346931298166585852449346458332042821550846427862049477574889254820149679079061453403998508239557675108144382593693975696777994921283533895339593653614679436613447122272965735013282607624419695098838036279053749100429140835026916373507171978079910236837758656099620905234469696533446347779898256979929379349217926975333406945418162600155138849325273599706661025914785688464270702191276147937384479442764905050440538723215492402136805475701601478088333712860266748634731826788062980622679635391353349727188151026169866650184720005849509619062392501045695952882115359151397924752501591636018153644638862522602733481796572904446402792201480034024689592367177800557277885648870423599996685655641057124424887330902699763512906776941511509915626635869180238767470822665794060658161204393044047139973601301076541016933308196692179778063817546654220136038560583983751670250444153660985205565818097599265320059006430263968467408271691135605410356048425319762544003586941870447017943046330590885245533980766935491342760717609870683902316600375286354426332950844869270815745447858015961353305455171478400608930688632679730120441911332308393059285541614125322819815881568464456612716254430126151994937100633652524350805029657748765086016565732397500286943157533796347372659754122328010703135413613918618855668021907176317461510148644413434020893266645228291823497321450975716672672437804961983157504272549175448826851910692365390894431437347766425322236121717367745387103997719417105881372700110649087513953319190519600660573599581761557413690066567640524740583720959259215605136073185794249888887951040185141233803546492557932584753066984733345527502544991235534037931345844405109346240609126605191052472228890654968857401914369180476288734320773139129639045100202054256924)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4630036891119422783,20852813059519927889716823570025833,170826244583587239975401205542184586655,268413411801744772789210529,6302376029812692973927180456302136787574498300963757002163,93912721124480559546046362400592016494853119577531,104508786439202819530485811755706675117437863300561,1557302937274570200579204347930976162156018,4610532682340609976293240414321706234719428927277456780947840612470271]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 887353207751926786271769736246228129222414330736282818615447067688549745063585152500073573620749067118979033676233418125614080117681489920071101840507050334003191976417148916824884084875879308554927026342763549170933758619061722489651969609669821756334191195965663707155705282006405724149956283595267951708555643957646966925444478943803216197022056268080981742532704053640300978090877122281296948845299788142854058664502529166110247294689595310246342144686153176675021105815616889454337965602934082985055532317706759536491441751583688115521512391270289266902099948646399377850116863956191081690873371758791975226413734362464143611541690116695300626050831257706650031033721532243737744773803932439707438073158001345009641021026789881112454612117066880403616141259167056763695176234988217356885175394580942702302865845578040796995717863796837725406802290061019577619120267862781915998840745302867740181466801403744436282998625662583346705304663471360910132273710312918232716819928320284579326645548126409094928825608721069905038078962269043263884774422090593383474610000391702747384436331464884667184738120853827359863557297246828336481395431524324171274482386703040422526661818794165947203975942072447085125300743004852043962565159787471779041858340014341109918487807898235909020494071906552822517967981003540787918772146396409659363902050867503509874181560104676914939905676010534625451479312707142416207113190971995245289671741893201167513394125614215096538993694055836718742688993260515768370862385027941337856626372670736143937976215152198635551031131075295323283843263468825193146755761014736147920414257038115084347757139201326215469689976300599422670801844057224009819927293379312962500306641489784751860310480228760437725813629976244392011258114310534524450149536502249571994072015279766405934678762147696611543447137786284647440940829470534712964295839938674724995037267542384167545905141190018722319898056637678372587762584434422999751781177558863098988085266218452311728948745860279501640809085685010170335347038177063844491643793925696972510389205196259173677071093758921558495186565022356326979485746462874147252785217253810879385509241262334727206725161490793001578580292163842637885674374080641337061795366164805438208759176478219296549441879779366756534139636141301181588234122348243070280828539888054547660939132305061693878808571306702552774506943674155943535139803048297787974117471427018990821470285807857715771101624878208860857016556951528851542562278039602319394836777426341146817648273704854155193360933340912942294759069222774530471258206580427327734322577650636359369086248804817123186419716833242006891681597066320688358777065129452205938080153211559595516888466502871981190875406648831782905)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2545509406679678550117016702613,85080896363042320605304900559934656154,301045110186760449121357468,18256357511096205367326749189934766,37930559404897241960350,2109692843613529721789296185250,272041074794409187542568867,37930559530243181023215,9367307242225889695807233578695796153370891709371580715005,3423144769220218879]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 2319332954217884206702791790231220836564283840681238257735676459419422811348632266529457488056814139228951287587011780874799700450076553000418154839053740567061376848316280237244196672550409728829215453452959819210819891036337917424434754796166335763909547741610155845117633470599867199525254627648424494824845368140851662021345421906711033877686276529902408981686220425187322423448573727067161595834514933168065867075620245364720027367186188366647124991860809565445314059523131015311860235803320307788339159183827662744189187904296414444824670976802588967871487221564738846588172679119008752138958234621289197931866213169109289358075154384120437314828807020282695838002196029028240017588110992693351285875975556804637612097281117890310321501031409150713588949576766709545072543280006192624139224778176703055291468043346806862200745550363049168167415076956577895630777314891444245243801402623382927458732841765578063430519174918235038306366823869999728097782933457733666123729804610217949880067538310928573442425070073251321842934359353606086198723969326314201223585330389721151941560973983217485085641817192012783239099006238493516414949200016063462334662299711582271090548883875273551622346606012416138860973222771931984689171767838581172815092812491455852800923913221914384565116474469492699550745346661424995352219965485097704654205446551160584580522979334998249121947023871976940489136084165473271783577253711122030271737690992357071707069251971700699025996483814771814203878117598896537526232148920282380655666451607641759162980441397602670208281537799700193395011972247376330733509178242077884496558746456139629142519804485376683658172051705754535483677322273663114273081755518899682247127354829424690925749581722503784801150567161271758925398892075759307522459758042778332501280980206581165176235523776485829776884542203529350067039107780495283209209017064511597968603482336042557754523474104565434949876746118901813940329907865149943020333245971693602050340802329051114314735106900291311814891919367735861958865877130861416387220657934447845059977479849734011646904383322462169211931131869854998273695027591562406722752376929732171314043042464175520549744825738330975778300854992346097291135714657581535174887026921788895340975923726522400607434389912375484070967603399393807881778598619986686636018375868746600655944252093191772527234600304223813311730915111358007999424221931154760963325933598609592967874053253850775232961389415055926072382810006355844721169396841428290910065320644968796663464813431908132233228603179971398807952102621555149001560892787741191335231530554060169179314768317770276177609679156600705534327907235641717938269948280650250958798641504122248474549545278914642139185960338472394740753326918025649890714585652)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4630195239855624243,2594145961455292468,4630195238244913486,4630195240392495440,4630195238244880830,310727143257416575148626420,4197788097068667381,4197656138224898550,281699935781651338909880824,409777241493909328595213379517858804781508130088146123328026087935]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 1236586118423011095071869709317989640087531045790450007345303768524184519672477564700434690914499288524813132393102534638635993533286133907704400949180819039722156995314352209443450869081391878224291337328903350149684442656167716917660845336181999879338363433371180299786182074300945461846551191617183499359202018612131864544912673363717524595417862890246264657390597768915421970766987474202782716847656086536750892594469847688495583399843802828303669322103038401614056224280703820950863749090723734912827165007572462161977165344681231124780377850865324115244151284277532872181375121966248917092563733167524647172427472440487987768223251566119722049318004002489847363550436070534004330262666370462378520357138759272405842971470609157861325184000127001394513607183655156309955931353099884394264166783720039186372955552108250212056793432226480392329637741001134128472550359179621410865499504668119704058842969432755550253092184889372179176241593853539873391509747624804532934740747180583053249627478549091148329568954331601665047704858739124842795937636300474962494901225079424376864887106952901658345286142805270428164156269142805274883918200907255059675004168411333528759077202488429124410593533880131013737615625624194045217685358884428554441136866643394857901619714892822816215253430214754093224252210266297303552601218165404487631663700490633774553959200767673650554585414502538610655326445496962506665325070996701246425463065254761085116960375188513698862740999230837168044366960751219580139578031579818376712616792166793280216920643786582029542996911789623970639563165436890140125189760386651594567626806069312746905129622803570510946441931891474436186813884331414377318334740490585286028720720163018729441422679403789537167850240579656060678521243823365340020991011856039394745609450536843273718242589858806602335555246870236947460978328624208953257631308253910003533784317370274594299482969161081906091938311053568651146291647025219948005147444567164300730657845936878129653710176949388173077039867978687724864425795452003192379779897506763177678147370845572529229275731702771352528740887106239342228389417294187558396659605049288373157553522700738913280233301250339318064027879891529742353070537211521857235954654298199560221941160165324772570322697239814105705676668155905818492609403708295528660182900602380976335033595668797593961295769195782503598589666494598428628565297118570697723199357410394909838403507020219057628335027324769941449250852710171809247995308473868943095812740780807021035881552617022693052468701094548021960279410896502956063846937181747769025768213742914320825791366718978834156470684480285372887207009874834005634022397347014434076109949466772483914803537603237959822505824982563221830344529042704889249892665552)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32470161148251430589026,565209379672837,37930397332485263594324,290166991725762404744991578,301056770132558211785036642,2810375918173655907,1399405931979824411375802193877766086890359,232516303749114033113430279488636828299235017155106215179406390042138731910070,6302367038653861774521525938137314990656638739307357311999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 10213210093205991845523435366683236571036037583277509267079354170366432368838555427782163131058611897846295208213668433595621024545040150357294732909407916446746087533091984063902817097347316658894513646487526969331200079808856486132960371060303608836757795116117445392568249390163364155864291817990432387640134193192240936616930519381463325208987467582170684114317855015103423865491648607508560444188457580464556274288982824637810813553021196470905056487468330767364164542303942325137277782071129182123196058076579773516730733556875461846350409510669596453967398844271906953193272050846636517421552934356633339061164046581117529967637911872841597650398308843050295011537376365374784218546344781888729776577664703014537491858676477243986168594482684806447308433557513330469601902892166792808364656635540870322589327516646407989467361516877254276075511484508013765448770586628439866873674540278239473273904732008467247988230239605835287501357141266639304611588430933014458053555592100295137902126785423304438214930253454889179286088857354956834723530101514624330990001650565617532177203101622712050693490226468656230463717911786500804090140654876110866401649815918433568018601277088515767722723898406611248598296481014286906134201166223826850311681432473791167178876672729822004630601812375185763747818642345394655643566562288792665252729200430832442091890557317118579543793827291152405455491251374608835069187785630118657606236486985048284596790346239003014628830700653193626869076361905800053267209325088009194216785863554616716195165957331190538338328496221152072440893876150594706499621517506940134907638399566024990747814259951419900270065296411815168304264560491085697817099591183327108637824100127428218123927945713043697824119440095644722079973408614856833748465795233369430211013974344058572772960494973772412831569627071970667841082658858675503701446552948394611971525430344744853611444371068723697319962470933839139593154098233655837442298427161626485574298019492522592092306422504307661180566194149213900640953164859768379355023274512282451929121432262049485319600597093266896687687445161787059392742048077647353633863716992007641670224777563393744365802502727003168069776396902060424256335336966659111578931291614103454359714616320164763746878238164373605670629440610444426312667702047041564724291170256877806535178138596041072857713863468380651510644780172650720932049731264084784800402039121373205832897484958360414051357603946454553926590430377160720720282284668420324415206630507616396252056243969451004159511177765049627840320736679805912965372646382534718882542789077471321306146617538409149522682283446252380795550751750251673571006097211658849412443986786524124814905213419739507663422890527583322507517)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4630175447035549053,29665535356549034415492,3477168184812377477,310730686005185989264053668,36307083919984821999014,36307083919985627305383,2495957951200691438561476122024,297427631472515670633911721,2456334188500730330229151405492,165508845664149887467287500367596393921,1339494967753796779631671452357506284688863,1355839822400045097444669680665360931526143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 1233209097718335486447126444970468692207847612799665568901838870625686827804552699586126435794881728582910918758909580505895806551984446608483649245808868584791385261825439588257744615264662309887922476490649977908141887103244182947202665236183830853437789957822328821716259702994487391902529368475333116958882745273743257140192093041243204360917986956345759453448381236826537008909593207074056970950679830043221580667570894292680284508022589737255920804942408491206270864529084131577113844424160270341669712802027061123259589968217126171597175186348480871584273486110927344235181701276248253264480986319523233150376587027376157410578007489611204707668063430233838872762556996140575865225631121913928325683078241680531109314716837961160540141319669674090901529334549331381172440502517121708506159354156039308893528201769427364142539233526983306851766250718647739664741851781646416589082259835767484241802706911915487173006475778971790637224276592001573650963873272362739800038751925419358453022426362854128614331614894604012382531527120573480732626524702393800685197230412148377756661895042374441212436617339903341234551218434346484796665146680018902993495625562103962909611277609807884561233666226670761417097019853493864866906276110956535438489906755406845451969126724175350247038162388279007270473128554706645267400980301624877043588213631445724880484055922694515522921187552602781141068649860598389251385929122319101396986759152849888252130032430841194845231928049257040948830832111164120827922983555328331462289095763697079424268965131215341009950419908789883199677427822765451877369754743326275238923568891344744135370066910783739053182016845449866297655871990770900599293221597609218048819890199630202294259836331480409012735173179840521785942157236718731548099255263437925412907514437556295803494508692015217726505270505956613421533763916268461277244603125140167231446608583642048235541433310904668727558719844918110768015513426766358592854001579621451534300667085774010326390783666000598668890085586373908740650485339051439115274542558590938606424943424717093304039336773084609516730353368560791083489099790613901646212696001106635998005542637104049370422933049582067622979599546000728736513097941961346420009871574865851798106536698488034802679590973473576852021463577183300603628145688560263081775240039132199252500598243082166494404655730387397376387175861580005096214503095775780673673585872202532656918627511528966703484781146663492837688918568957617307465106886540720566917117186934793808222767254920247752427317273086284061996936160044224719190858383591973304623471819992733561273286200081831225008780695845819697292293960589973207662479256850543947743628831288107834442375775315074581078999125475808528419732549958403328738038404508456977917)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [565206963754551,297429992944016072937510456,2436495720376259443647565502033,37930973791038544189206,28042366043830084114200,257528946796050270118352685,37930973791038544222127,909344150915300866077696581837042041001922,232515751191481039185741458599437589941239912212084245152161865922666943354838,1904772658006139585293080144323270618577518957569593240535884839009763207716476927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 78883168620331144078815794533154046201701344175977859990814299500875946539631922598967369996576975099151832118361018872831352015058438603733697162980710906401380650777900316567304930209827425724717372283757897129922916113215833711361261048705233628334573494913925063059628020992149163713477458037376828483003932753465731151154028245882920082845863745227333655310882670028395634268475618158346126832327168576328759525807713933147322698299658364832171837889698968552864316152473858667449859292410217229751282367772018246163206986701631421655374611541770081295094314211183734775300639580800308044583774455406485331546815632865767197771712090293514856816552798518347179343495987551005291245188072037560367855851360304957091054851136596010119599127747196970479200734467486283340209386275513192500911692503623497916731058464597760406849156209677459128174846627671783251124719505922938317097735825380977879931537860672552644582960461549619797768082858789550558824886267535452658210418217522948812195677142625613477328280546889485773457654818341634969670043558573047641070468061383182965219819829454138622625997840430917393989820113491808449507104970978098840556897115533511012714596446792241270620918966752574614488839307577823328053898227491940261241264557464147267461143724867645166995303960496666661564873709841207556997934016350424433890284379805551159687453300825230808084208681847397933849302370491980951696469456923196266210332412111089368413579651226958569455979281197370960571048855148755403099816753190769035987826219245023712095357628047648812031023621336950575586780833480561582120022117656788157146045853510434304344554419155116968436183435157228147792008701744234106253448834475491697790017184152360741897195862856797785268266991741475411209783753408944615459966104685268575948636757485152080135125720159598683844028894699150991712601209850609254696170890553905663669321801530833228020320086237915910688201990741487630127908918005232713680375743729199092553182101361253350577514082489982859155410946032364623917179285562427098550867694811663035024680929737589071312357790261339576599085342411752982520700683786166725348815800575501661030301242315178757007190163993343467646702321241860520657253725112498913514194588890582131038048278323227529342827348271305374182397402431981428157136152471501485371087878030767425803366844146279090964884554027545488608465463749498142646634848372729892401628690195652458393962040538282869205638323909351455745610620446556458305211448077789331998697832308767270304347054387772188556420690136472508813521526490984426360428005890469102051412372107178596491973895400799204285527787866756253183853922438957305987930255837733089317467578231861642771469689288458632635374395751544950485318639420379742126838596323326996122621)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25975898278440523274348,68992932157,2307737865851521892278704806216,29518267703707989973361,22581426976957790919031,37783526042609170192760,275662981592136113118648699,1832364051667753745759812753825,1980927740256853510045305182719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 10212248129418921149536743770314457831807811490373545342907243876245998350556245911299942374454998128542439935519905830571119183818669837356064207973662922244800949281320251068967584008111650166296550245270257578692431873640788917793108066623156060886626422047325610506137629474705975144644937197083695523349198276260880208871722469143021628614728968454798844925218137905236961508390790498468008706495751992245197138740888396775135986902700378902439651303845494322686865946533013388788037246411128160760374930715176944041627795814392225086047769124321089374070032318700805514929727602939317033272262497678877227033211164801587664326658729362719053501971809920131108428322714652023595169206992464632971696725117646057495184595572930030198840200602849006727560796071139493928640747261744472450952673421249939686099927403411929525910048328838980307418482395777374650146705218949784659988279014287781626966233142883623069630535912825272165014607577394424487095173936043148115490409709569027618556171989013039413696934676305796172846153527049303099306173122281248288612260923838936870710752254867139528729385235949658211363624600486638608649861627766777206897069793274928357881346453643577464718361410321734271536542146716759583621665122134900049546117867814242507113484220963873337887192780793633058464425311979635685963898349089180627621613467475220667952933307043228562096807733771345508282140271681809916819726422985348432048917136753798270010818890430805126319081357011906489636672798896690513393306501264612118722973909607575994849681308435287026983618663481774924651226473054583515125691892804212265120976648493004373048869474570341265378872261862335551253724000549723371752321260705431815860004854423892332613982440657700122460293960381278945108264320744645145510044807725659696520695775247631800419151256371338419525011869047261635484708964779005413173844406989694765550653801715774943117927544771290056975566261534290949952763500212817473957876724128697026403326065290730825912266493101136536911085056267745453218813296315382949117579463975717884039281211394830519978593464292209269439884733809294221574051636476118840992905630595097013738329032725525115603028241146539336645083099301205425916829911198767807882101299647519965832849529636333645717833698425491903172535466288224162215172371957217890222353703828820759339077815404663470843170240362414621100684291878596131864048440979539186699983087808106997751111804674981945183096519763467788967387388719726575551965312057778473996714760345650217623940411160758881307694327038377416188290000765342437815870155104310536179998312461332509521394584085763800510614344663373790745374882087261040534794472942122057237622401353057446379253413493265299501059095621869407707620)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [281704510988459993006250599,406860377365260,33060042510884642495382,33207166103511581858731,27747218134252147841965,20771415934168879815310234697735094,3963231451008900023,4486128395927395259,11419206686454025616871332660751337735313464277,1393946127987246816614082733088614872521692,203562096935795145663966016754247324715193080013984917802725833284068896283647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 8404908846390484413027752042815397880618618787432692957004455034480248299504408104006926231248055249761388458074133507261128624259719709428407552443541889164906734438112815983490698942024174996016910531796470734343667365945553142766716320350491405045184487891736570567421596790087415673516602799914105377526132400115268426433719323958961554161274688542955802342633784050152471214725400021677893112655218813698838109156070181571265196691840835088074793816670111065988645926532468310584906718137259495820837769491108443137454289195161780839607201058270811543491754889152255941379341407527700585145162216643309816051595380218938622433892528240973804823391388974819548422571657141382149864887990743703997488440978252145154766011563507267540628816449529225328812540669355561179369183528184391225303883018654458433861272910199084624003679138390332192557948245643150807347853618610829807796336257163948516756054967728646058702561677394029107493562117763177558074680865456728991166988725468609674875270344086367227249737890201805839678761002720102407672665609407049489238597935304892556065358626682263153276854693985882653422505735635961977241463843305985436795193608539359511816306456108909315527263656760494727943414053310927851744624162758170366676542468887693230249523946670260117409984240110540868030229794122634231103976418107485731443206363497990093899387062248481082954786462195214875478558850256109666344820810265388060880707521443830840886819266682960239289600663291644212666241556126789734428482947919453815315221413357442899911530331934105702106470517973065156582083293395187699977064516266547950286539950755067292189245350755165335862262257857224855688756914715960677532317936397606684394706965569132659747107355178243915169588485176994446165819242127238942322838776614272199989433711620703474043582492167078696235702912268899890551214194164752162272730260482740411733413008859828134187673196098863344396080248918098963110865826400740892885421458817237546338541532054062672589434751699424092848399833936358662161517129849023044740471891827799648688139580951333303061206503650128495432288203057518351642509782139005934136530540729536062538344982151031164420255528216532053681454603194145793702466499413357016251482019497724229618517865059287820237900645710012464776808993772469710504268848503079321454560688296608167479273821231525730846205607013853122409037164940849326166469621863214567832805092956824768365118738564418965160959242765247167466578437873662277844187526678725002101183415217476756933067076289028028125123449862532269936106358510689489969971157227803898313891414997800102491170066155820868513633963678144936226935446243679844166170564754246345741439258565367236252377509119535396760113986252520397905558454294949122740816794361213)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [41075088880,93547479350817698248249973150685673250408754814463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 1873543908234861963569016713021956123771939244193030157785674445953329499064510415135259811682431898033227593774107351661500102171557464024926379165357661474086880864383772806823968899608743514815945870830566146670755092738419887792249291190466681951992911365002347624079907986173737705001825296272742251486220594009395294857270468368112909905202546530674938715133196759715936933186191855085956526038552008509031190595453367656227918474794502133672805097656505108078240680059883685642330773321356813267349510295074812321251617874808309549569220335221508134169546800300754384287500956490889813618215412752777110710230043105641278231304874364755896220992679338718634576792593386396166254143028705525614435937596748547131896653472432017346632357911956652131066403291320304600500033782955167085720348760214179251974581398260553287665529751946855752117149992596501898577409521818185914708091688177238885527979113390687933017295495208622076901503460037335532016408575275913295802013307466200271156462816272121867083709784679121334685969966556648778081586378347487872382360497495367788123638942430158313157449885829046892776057333382883431984513134595725382885407683517202159678630272458632148386863500770980904535810449620777096330344847019995784360495479334996713655685737788730611426990114560721759271031953839252511877632000525106390308914222004332384224643338430709023853458485028741078819074380816082852065499115599224800915085338699790428686059152808722022167830468077233122051285756532644185783028779897091461774958798047823736498079999662429274668069370906940996811167133858803312977624264435902634980015089839356708888352260377913739875996960457602243814573144874955274868168317520348586158767433911572105642419412458911495723464428663539789529987491954412342267678719054224717302254471998602779889997444578185258652906177907527602973876874109499105889826996285421449680762963730992623840381459069190816027839759075193676141752087998159483827058869028281526600141408800852038471248065684057210418257733749763112451812577793845839225579896424527615495284018774955522929721391788184973079847664012336410940916108949986238948213131197280369276856826609494660962993176831146643793703773671458267477985879366014771807791287600208235520034140954561720992848713280027029553088419734391163094747545369044394735302101473656167625868063534437255489899432860268535598596993243573419691489550157384148393669258984082058162454785679958482439927995634892111659867656813692947444095882251205528868643297483646045342712294014545085042314424085066573535420034030343187262596431355563646249727813682696688415180813714035255079910798356113426837278109108609408718350666917529440847106087145002123231508008073564455287430884493771800913)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3909566517011029532,5021629,794558,32617662915691103264705,309518216843331158844088319]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 279064279782080456387726924762435435919289103696233571133473612572896395181121056409305509346137592120547818187175322999582243958442774472252029278728460328588825304470140396459056404520725595066181581923487866306714574280289927834282459700898353242683511966927207205960223387574230119691764748819321099027002933095360132899766427324804643098899690148424849975501037600839474759710530439843264582486436382769633685181013945412695273046560786083792734303687410553739492157397423304484858765068344347123424720764684543531436417327751214375599340407789983044977959093540225240209804227565082932864402066688261991304313970793016387058315894194095062292719170652736959981377267807602989013875286402944481756589359655179321301482857682766721871078857963482341816979901878881366410092236975474187829465797958784191972425677544863665762168222320144180487985149267947280293148758227601842246351359597773595182083259873823442077162030316617179998037530968338565147731315391285189018743961059138485543201888750838757613374702936321883483616435339772410269222132200733170877018505735046075920523781752653867407226712457158284262675422169575935299259363781743187651720868972982009021760548448133782951347797682323701919392398870122031910275013188930295111640934129111042359353001338066489917164357459997879497105962949693985823628657817532288360917635258747928478374098835723678538532788697222058937297335166353824703543600196322785455509525443572234588579931141314265859287958973432284981810189397345456013364485356774927868043979883265402971320815225082237443107754293179729262392647706527717049062104883020793672168747319165100653470436193809441929351306401609165468872110225243015956408001971790620238240174128458941494336490861358020667689967454212922327304977432696374640366092982970485522875183171110507785003789428612507773823607448402393103631604751004683921398947771550542399520682269704544954687461271936396450400102124640560134166659083478316121206702763435618237569338780976949487806781738588415487758036752771989012986970479357988236929732730471234856465616340147504504616434131702345541599199922938263095767776618584919001706289024367045476710955125046405247474134695968334426807311493943887603460877060804375471430845843939317970906184119024343436499663084035926391235038186473875018553496458978321305891852860683467413356149660620826503826659037740617043418225042705290900181065204555670130054883046738556679298984555994007874858360792403927675123748113838329593504102682812023545626012751108433423637426351162087433038288694095048470020177795103020942918354694502198056511601916296368821555021730531503974564262954942818133567529587968013051804103014444276266560784869364260344283728777996035557139400028154491274131421091465648)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37782985454508198043648,4612106074819633203,170159439778436367622807923881589088375,4468081038376870149,472846642585862,36307083919968714137866,4612106074282762575,262368634697333890592317783,1355834502973122407188261041783831243989342,23762270852037334507884,9902707026912748431678305182757722358022971763,18012919083091092428515674147234171,170158790711589476936315170242096243162,170158790721492997546286553982026097118,11419163144933135429468166688329446593257054719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 596985261662641082843351501129914705284620933940665445960283841259832625885097053275572602288309314391263606388750459868503344846071201458863573184458859856318072417339230184089938966295214896016788413279942894330946713411765005850775399392190536979271442585460254795441057474511081852171519821509066400705707033983873544984920953139416496652561336628853414974448156133089308782326141688954106967201285819794021563941721460673039566202321139439341450632001277064182145751930008794799218474984053644750935539953879546425394690909634841204141239746135026264050645186931053820924925274710982028728609190907976589024118843240821550597298278434506076203702036284602318884731768754221922499737153140105343422319404403486956633225810048013883185589680085877484428699699451159464498371007306328784802415636180250978168274500844938730010077459529888724118659524578054852555298430865465731479416912440087378413564914818799541262397902447702311894183935203104687302813371895855108291858407938959050268208426522089308739922158046297886801549177912345717288497176434021744678117848045413323249561411148574457141808822173143620604294708375926296761807221221402041672657882834098409817854918661103069483919879584975440121372912298865781327470393601137297000059763386516835768547146138225030897257469860242096902950766103043399359708022816565301907788350663326152229573707705676829869192715367409311333616929770134732823582548337394864782848807476720497716787677342415622627752643242306638646778053653667218287845928938632429711591744869970662708734069561352251265898566202385180971414496564531336856270871680530390055985042866701887148103153203220981011897838800649675337866400732167486460509999823782231046704840112944142373793216001289510452807100066529563892869053909813347506863577025130558613104381132574592981962335358757820112242630552339604480338140158107725958655848494563809268962479453830697818219797505014594004185802625211054325670139627242550561563119958477121978257311642696133310388112041323430365844547555713347158967061424075340293152567402258881047985346879068558201679146149798828949017275228578032743778217388192675503554845406094278527767986019758574318999782976502961446262717630440232456971211694979086919577135090222580850897309802487656449655316285217651639488760906668330281937542601005477364056483967012975098727129001105665684775402673008420086285711814052239731370774521096804582358305480423767518640441804478919639013891692902224521077261620400791140575940347825048268546363017007633350167310369226056567891282333701321324753971741020701471133626614476098659502685283682786453971461270317780062011053040184002678096229166056342111289097151613997526957522644998557375642039359501907220204088661450123996866863012929045238661807865)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37931082018186149765838,51271934887,310731128600890194315158488,2545511820988948512463882593243,169496854308736593313527189655849247742,3278811850460603391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 903131899204105562817088892589428454838256289386870992167467254969780859417900820993340114072915076718420021683811348526468139979219444852511540321806877756033113122332132450776614598266557566352672742757798286125820713302721204681467826216510097486060749292825498092787663742430739115326661707460950966401580209669674603262705183523459557480783408284451200856110438897924245573164643613691062272994953155787966192381469197125394198009261718076454223347029367321094810241468194549118391787101738291947752442911091608464724328153704651995841150070223016418226634626459586760070591701259692190920826681875696254107114635060884082023203747528811527967463535965662683511371240529299493179665457022683319576754456623521275116466370982397128598605464977708565008619679819172962759633988186492094558441038980253007892245439550991225373328167391331261550056134286115815196244466050157649820400218338007482852202202857306160216787027006972181969666472188246337301884739725727190580028691040947882593630852908972002306786677118858480085836295075993983255499782549501247440937984016716158471046384074402583008158240414198111639887428014718777520688910875151725220491314219678565689083598292705042319898619932594687732805669828565067713077125690897169549366079258137454359660934701657186907711208932660552142880351276363461240310146367254175498330513779912568868007079841517434544695959320971537847246377301036671893996884009385937543788523762751808515395473539380034155156861541820375902382012805292911849450317545448594441181878460464270414221661876605908508443411846256346079667733547782832392904309886858793587897182951745786704920224716887167862254875588456814211774225860997902714322125797584291384584558621617266024491864970856166357503457760984227114225733367547357839154782942720877083030119569917895103696434970263345163215449389268407003162468444633238290006870150575382384679955261522441867665643230784202393218519513057268322383157009609592783826227210426029618375304956278594497172184108840756948274657541821896132648117892665234772122164034175517809234939028801051483683407257203594118810739363540892775841481299364668489417178390123905788118265683631881490358121964513264077652063218969057016076218911955288663970842871570180321637123495663437365874285282268611922723464832138766948673675936592907680768871024251658948288563356071265991151378436087749905934717884295266652050893967663853157293718505812334046815640665785705076248758501638543602302387925350602368587150922403346072893233886099012610956064759814194601584960018640208894387777369484504408185130176814743135695402220825744283700042253244921809383166587058185362029374217306674109452981933670626429869665918278821312367013016714074724163844137877990036048000906978471719712206282554870141)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [43218871636,15416216045804416618243548450104831]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 9216 (Replay.Compact.unpack 512 9216 30911790756259468881853893567441190912280405834451129800144479190092846874879171514479346494311855824766526705751632651729986994946368960883429359086452637093050362588032507889058317342814058704859057779688794230188110298542607045532777300254193213306115055451078316291637384669638675093368367014638419238898888011507314812234335083118708672559793329682380354970043699133285922673887086585339163623431173348150416542199182973424014115886951727666851729089433776188681685876754658871946606722124421082891615861825527878601011035321673684962747088950827353895449151901586651560159229479511035890038741987091230647610217345548254998130908166359419313308404154435160436628760775104764979183272878090844296894490788409658801335018220084717952276599601823053613702993675475841954421800736869349279768886529187560804215218560547018283880866474692405502142596739076317057843532502788529753793815607545697983105252597647733976294914701054826333375653527489738049734740233188284170317541580234189568981996244004975195331913402762189811626303877562647819882617861984035969685820182738974902328095041317632448477108921052921124229299974316999858126269602366480701785333776868693836468905871801785590550396002086291069301882880389089316733710768836666710778951177391250629030267818185293745749117916616111751514424088290271051530329382455994001703849623132104001256864298632475068397791370811597874446793531202446759482601620929424004754945919535190442216112728639587010296275965123096311940821712214795758092097842506906354307352579979391982243511909946735394055492051123169971260772685370592915687166397277366706500471409263632308747624005943366788045367774269307891132586604496692262685419017945509757129457747685762856777214716991988295687486593806648810000065249754965205579695181205036443998212282628605697915587423819541181042766253076061322006738002755774873093088969328932148582642641387850184698828129657208548839471378413145186896257636830301225877474087878655103586223774475844627669916381927615852784094854793489090585083321707354478655277956068256106412773867112408486526499292000119631450427919447332450416753440170236517097650372865144466950995244417856249348419149924592489206540632923767060570422140193115864780968931449417222606600489264522218243097543580359767142718111392695365444115925071649502676482247473567255505620490067524107228440012023791419951991568836438784577887278497037711587882721446654754252069037266582605376567973563929004269913281781637486249566216838710379730362216876367603305440170749801795827504437283284796190187197037674347439191748380429750631582668573459599724870429764283947355933373052877023286165795343914289360671947953298353287205129632791736359978790816477329904085857408755951686179726822269)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [763398,4924935,112486032915,3477185774855628577,297428516934256609567483682,3999603337267750881,3208546336421183051861618202750825610317491169163911147351663404853247]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 9728 (Replay.Compact.unpack 512 9728 64676280437597850246149012671087860094869596278396180866517484348033493089919886898763957971385749290838110397784554383780727260352138920400591393646063629392872954430746886652877402203498418147754201434306749516857379317856619263327892479525779568378284998894094499384953010509178427117911600969988572270039283525039332794603418185979042222322489785798981659688388260169512155049457887762934696138677913757195361056367984845044661225936767169754577780118205354747001763294733279573980978453609702839352727281469327871463898021549728273153905846866602498958101904511781804421212181973031606606230437799246631447675932946866839319543204199022334268440184329968144739783556627735034922771922651619255565022344057226518920731257347549957054517861007421435436960363661787306063846492534832267547019683519876095079906173631908602756852926135311390663047692083338182105536290195668946175393970760470255951333581215645703367312854970187105263660594798587173714049556418877784959714082221018805233208958013455175356033078572708532856673966866584659364939009153495314070445891062945975153387433330318552595298270550502094976950342874249749809573363135822132880788190683233011462079586546549139869646625720321668698832295063008514438998166273718325926454163072862702022654736715185525288201485242778716394921428021375631199974938881841430850156400598327580447338893421959957616462869363906072065543295101350172748566534596188010057629692963344271306580082036516466228773247734909107007561675792576021918180874614144419368473329896666846246533104364983634614766576441699789261674232850977379496581760850727339424892369201142531024143561373299477176198293092551080193497944889367325536389980845982082898562353022822613978050530539603286839675197810454473503608707924932819859876754800128567544576825700192285976704540050782706703823275801085383553938316597239235059794333159624409239113776572742219590224606159597711052146766932616445270249235952508681151518815007013083711970285168578465943358795783499330158935094889247949007170105724428167042183227036873442386277268135690611062339489138134878287478836472347805204788118641401134857072838758904233473127666573386231093030509423979587743402275707641255672282816395283684837134229510196835137770288281118540389872348048295619449031634914636403354966416627092580465398768853768861351707604765627893674541902635254783263282674499898341611204522522052598270762825432551973252710316396374713392562478300682911367349880139763860051035318852090145302760097057398024959193167744230035627977437797358077208719300821713965018264306756570857586808024533363720389902491140231866851848462771231716387755444515040144391568978980709138126452642213070537413266481034788944712231002992281341)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [406868162750485,310731571430906938547808298,36307192006345543690286,4159633293247806210456475904076,4630107278653761746,2466273986773393712420005456137,3819169038954309898,20203716499647641292144694007900514,297428516934256606343637350,3819452754566261104,2450118732698659185,308307815734601207001328127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 10240 (Replay.Compact.unpack 512 10240 29771694676130550398024392910771438470719835427885312225645752109103081975646920977930857161343831393617390527489601318612228897259179716707263906724459625985267962574062148676975640443488562847628772692251946804519768784316609525668337712026954630654721435704487757561515674000039305323564328423087965486737315066774504656830131902536802415252383696386271380979377227192799438787251121343604243526797730737547775200368843606522333189199001897835455849981129775641050258759289055836775719341870554919142940942110898435211215242716539370182738635485273599318490970601604970641291692917571478090717537743854060765823835512626635881072361149155757197443876695475323943094270796387030306664787272422909947583187663578769803061353642038548963186741337579503131457225142068460123973169799604491255948184133844123145864512454892921869862380802286057855137564720671329194697064884783214883913844735492892416931806180207599207371368036516919660259782876680415315314036322076309167647477943180843453035204250246435918775900099133374424126468529894432309357844338887052041654641550453202222959449401102657835334088913162536437921858894272513320180801526842492684179458163173605820976144950737915607034848653020831724658032092146593234840463221579605206382700893441901293280687600689577649094821860795558301259985727082642694150063405775426569625227406156800727967174985538686854976943457697545479285392478975253469542664302811834114049247965595228806935330433875307438936358523764339146745466294865991805095356144375700485417794445895100890956122834139159113270267047508891484695472283223070361438945710972339554795899863661855771363321712566904630255125250864002785293486892040871471390385540596198612271630775924088152005461709706008017071834190815429938851966170422311901405047709639103343977866225774350481001605633399062003958893167018471126547162791756542027885736155381430832432419503501234450998346387176755828259874577468744180511652613229734172182383494989009174319024085620644282162360636812299536213814748475940084208142143964670718067904666980940468381591758894014208896486312939212361497773971487025310453201595178171947585792048186920124039944685776668586873182118145607121996906767953170904934891803660045639923050040743036036022058462431182466329527320926391940847281909862325683098212943636781537619508960069049901896328886947227643825419198112985352012149789451493599696401603692199697023325130279251126436859765815373692034403918105281816754543849821853726083572303279924315281457650809819804063435916204359409867731382364137741156340702733169719877686863694181695520279342085975956096979198902934644236490056495414566273260365521933333255646340442234876467644372144539897860553645741210633289671816886097542648575871738792802124688186753383034140334726595084463770260)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5974928,31731840910978216930259,232137519618951987043544033,2466209908096531405128738679779,31731876992555279887345,308312391193681833674386419,259946060132841121295019007]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 10752 (Replay.Compact.unpack 512 10752 468807868238540489401832795937058956440130730514444394423236153411267871475079754970381587516678359360647835936142050749104383124904063480865280559181369555126392467330214121793554771883995592815369169523805503263929302633477332865833619176336816376850052284601460305697693797038492790649610712211139749819883549657879885974025783641848578955206125981424821963342022463172573193644455769683422603828277724965630698964446006279952930286549085651343514999412817125542298956132732746689510599103650755646402564833756207417037958733396860972261987889271632052919587758715931570000181676363489534492537435771367877687331536993085048246771049267969760878330803326585908067934380097369472756950272598695807075068629664594221970455297924498178519687937639691892422805980210146667679667489118596763074897762391281409435107629181497850916244662245577202474950642808420227574426003802101604161916792020994879626529744144017081738947202809505999207743249082772868651157293304834323533534857147654271930182659733535823706764134652094200555482663237669683347170586814289909419122681680741862447840920455346775139646532334009069794266137591636869706080995166694953799391716356604535255831026694217869127955402551387105223143507977482662701066985354896211262454798678503217238226426809418114361678720937616403177465999813083201664494198160124075714380218396419960024451344864674658699927610940030597784803045835973085878776083996093463525771274551858349731825406186485918739390790353975146180872130402622022480445219180794692472632213239533160942723293513317393516332301619391049002178462101831768328650308870878596367906890683719741894031858376961248298321829209730574016750992072360944750503754176565877693862567736116426167913948893888203651103897620210959463007152048028010803006816573392795586261132413326525126621710020623133238248209010144710656271143678723119597896520528718447174737734695465369101214637425367650076449443093688209213175429508507045874165860175121311052735094955912769549032606611567011660237339480060505478389187557197467141393486747861823993516976087968470555202655610441257341116396573357970516004625117812180210643914451075475516079691594038634145156101802032802969476259382331949475210553966010374657385690701587609256087750334214750352080249460590739262122184236148673438524856096590702032987465665699594727160467463474659980065361751030774291465816045855719059305358919116592094617025479232983977734748231692888572042420212732393871935499852400460743435815825767843729393572617922489881903623198600490002227907025388641875786435627588474064744496386641543194210764784272321294240812816777746003763004927641442093357261091104094240624492787251810496543388422829202426175302882383316997726376106480929386684258333)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [57718484054,42954534121,19959772941322317524549828037881074,2954592264004021491,42686098830,49665420797,194658457649117174929468927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 11264 (Replay.Compact.unpack 512 11264 1068274638853480110687541819356641140632221777147710929012901364862747036857227844167756389165649967656656153944717680693838509343358997911856897836093845394158879316937825094652532055359517042751424758648136658138981392657881753468420787258309514236186448650366245018402115543575378209493265262999835863571076224531042541046545747417901150547934146083605083243270179924394459033363763530632710825441043103886320549782448273069556974596708110903471232242225638151452018763310478677267177756401488983205336667469461744579675556066631084259078460522356994843065562636176496677825289097280200103762089849881284806660429907848892828123421563108705919691084396015602590657339383455135927315346766362861034564713885366841136844004229308112938527896314263496937153266306799347661841277220540113016332581054736236684381685956902109267164117680697480503055110817882738382047788500480251583118149200695972028021426645293700639838554425439190471197813784345310381179855004227391924736905665770588836605303777739909333088152196191894209745682526005614545220443161062490262121474519574512222282741605232840553454511158489261102970028361367253192058385983882244693335555990285157515574896355051668579367588357344167841557935175969987846417989247279848003229469833750845044134697512570885583761568466792384302515612504628973706815003929116574510546795710101536036669121864194911817153756575386127043322520563662829151648565151114142037273416191437590255580304689557659015555217430829442520860473192914240701441610483617911814364609979240165016710445497879543016440259734548802318156227682503958217227087767181729042221898551958307590632128746968007547129700942912983533983336915140097428384689289465320026289364018943578691254598591834490142832544104847455416210372440636035900377704635352918267758922106540086555242158431476884665578539992912181019858755841668017897581020513795075971008997737518425718968207905619691519482239756958681732813793157703431733699791319452988659493078175688321544074328167829547119319402454411323112134961695635808448875206524895034750521303196608957778429228709737918991082145892221298702121124919875622540544026327632121832221611046914027158561124029669589173109302400590567196383455486442984147719701580706163461308377914924549303333521188711827048312007994627119489897601570707311470059033028202157155585799013410429537026771988155913716005515658675619733612953962241629370741505722016211665753933175829130967279038351105910898747767328869054963456536412560831153067839807064720985152899826289161746943501394072819152154889835242270115195449859797768041071347654889848262719912537478511114993976001196916811448803132392939568275296895382330766387973582601309188884725845255518487161621107816672556042919152453426513256034737790)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4861572,700037,4828807,4053664084980444910,60403134442,28383014289621593421466717569603520152404395602060615917788171154001244159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 11776 (Replay.Compact.unpack 512 11776 877862483098318038443813437681197230424646436785613803005482140567346702529293632592255052866246274238733532947777954858271300747583763909960508114565476434245690094271089458255386606863519420135199072262067298604108932457646650789324706792007693836941448640504163521321069330096435995505719227865681876152415782068631013269443710195101946753549848571240045895237984342075710017425277162819523643153054856165241072848120446069477905861529116412301337428416284544420946482607000237368944353933837468449731241769146638258663200036169508510652874237325594304840034232611833775440106308964709732329466413533323452204443650396162122023557532735905596706001153345338772998141339740594766996481508103779680576211000782341174346617090624244338103545598483728158326898183982715747851712596653644808337845762979157432024418486798373662892030479204832780486229268323822248448415631958877691176343282086503064931601437979789295454040059149453335725948944131645972775826414894825583832405340885647878783598990507728849122747224640350805581076660862414790160500321493235956759712244371171987409596509315116975666175059134365145179582279462323277977890317186632018041017824860898396109931945259851325069275336676752951750412996230825478470177813928419567384270253447688919606108778930222803211144349211074244390296174639858330076794152317678731558315172906191872156879313715865816177726807538607559805345278211508475352098678817573758633774145658315806422610091576720666903169631841064821910676999271774039129765378631160162210550053999575395077873058535434604648716969655061171092035708916859737627733029225457756299181193409385088753640125332953452074718260121980337155192696287812512493272908089787146294497895660032034148016578117349039504332438996727350497769904949252818185457285219252785999307851530447186093423103227688064312543442191075682906716239436175830169470008203935934612810443479952126884954448321450682077324831511427052669207815667274281188234038231295710348676864644842984159781683273925490414216641587032731250142601862530951467257878534430661363271343940226099195316215906133687167339760526812438128944524986545119695136520723246454627205438918404587335021245834280683422730396694968330391218573475340393136142642118173109230670566205529967586017830242599406743031858315863780849495922332888707533547806721651448414849657018998457368641032208248135461249380351081773269257797131306662525850285659788120632229608694573749121157089636746618736110346885870356306587189047098507429236848167367876687025497373381732341955713946494837829435545764629438463156069398643840152233005593518044646586596551943748695662187152743919023447432206460940727467360836543407338505315154027417401288973485760916410227953786713782357319602903038165769)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [7385298,3158227,6074723,1847652,50474903678419571814810,2535501901623862031665873596908,170826487952653134748231070467863917043,20542077736076861940257143854636720597730349312623135830127820973972173311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 12288 (Replay.Compact.unpack 512 12288 60072710507653830610778012576543479987778625371379277576699621148155744163694624221249355143117417775361008910530264257216605940176720902368827383184842219932084766783974084354170925044183759139795874662771781455668681657494985653926231261130655245174775344747938098605903993522845376067766356659268541586553647301152983146055670037695430484343955598628992716773697527072193910332758213322533570603072056460722663980895532140993526082507013273178949303665633004172249712288330742162047666389743850725277364801324010364782778015516006896190041581951622872844320499651726284971512808809829303436821475225654984602418309150286565180394468078176431664185146067618287578751891780286659378942131890190261028281698850889545698756911886205989912412934850770666454570510236160302022610097008744216273494448120693056976873608970196459709284982010479497061091597799987095390622187425554292866518418307980446363887096134470685892530710579390454896698330574960683248486143812282485414830123366027059648184331072705971719715939798370554382050774086714224062231588919949227705713496698515149497635423865543424416174534064368412819738415637926731444318712737778385481319447689901166881700513960439756910214319578387507887829586947187875304370493667607791082329139094199138202176419336374346115356142532384582294467166176146324997605226732887929573593307299725128754613472082118410770776994315049580113593428258909364904913143807554506715021235291856888767317361907632203969104397357917298858593061417144201616718954276362022611146646550052186373779835977825585180994710539213207971267833812460685082324623618216724839346795870521227514158890951856938270452621847569383421195263850759292451382217613390519418972958722468205104276824531747644572651189342651005654845720932144599257791585892686397568809906962570717146411714260367962935006123998382241282904506668916294166749246357674428773908796437389320579447507412452777901993196613232787245914778223661033982290307841259808087478328603712605400757019356070868980735485705516151763596059377756951545225472995893044416139284147030593146386718341679768308445409499902386936829691791568348426147555164227120105059688828257355557305125600648924459033737950371561556496098816047784989333499498183035921564911997811896472886208956002697050966329024026479795497924073375018883908193870271853485526076732065373331504531314590432419150321702528803063774256697944982255265478804511172696052483442962409919874362865862320118236609109969593183218470486654214028116039643551678576012421448880236699943319086699645677323244819085654823594440174219536875539463857371553426905532079457732490823293716710230832361396774460648151364886274275202621884781633527458805821333479123429922330238551733027965895873)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [18174861473866469137966394977858559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 12800 (Replay.Compact.unpack 512 12800 405374651809183705161146295568647312717639753630387267138411094873952247491528046781358401791457245573821087199061899419145872359784376822141772841469008844536355560411493950545045828648147755574449226551401722673425685012244494471996404495168306276460800716100829014762324319093153375873374091917083621296319520098225559610458663305887828207816367116007476247026131158567912303005295236301665152853272741598616920190878045458569875040135393601445803283493666494224064175789163535689586832946881873988351408906970023318578304760185873400028259329518120450989734298872341613535218006242005794158167024700626879315442805821989009546796056003242029284569136551837678839044252726679246874813559994485745914389487256112797681736833618034172114189417478097311776014193513412863763843620921941219639705520955411425898223047844348219199501526222671630922463005249226393353304733498691582640873440973563199510379770007800391278877326478297310431551537788055658078923016275870549013809785914226654414485812350074813591968575253262315812640541983520418578955174397648285946132631064841827664145901297762395584477491503622746289450962095094375231871985642859495445276104379412081250746716403690773998092686554870634106307578260103693382625703212709665183662747006431519534434305929443259350375052379934655375012270884396882302088688058596621700655450062639502463753506799659134558306788043850193295060571743169725520841071851938276887357526199184642946662823425823529719593496670213270284430478601878903408867454383119131945102553478640895081588640954647512640980453346675853156351703044939787171903502133700452596969047076351592435327909314674633640087879090216704403401091834051145329707333982354093552400815824396019619725298176074777938010425495303130514930217259871916984320061767908660000561871958855218547419897225384904352396117774974670507690374976957798100409969452099006556449024187048751229209406318636438070896869885571527721531110532958755062315747541526485504843022618690463085788240378391812994867962029316133715255706722130720876238146070581262642793521791200270900612810173493880950938368810313895942112549741468178488454982204968709122999893052836823781674709405996673779904869454454569619790140363434264246786005113279777721369259241342701755753430752112468990283602627765577879899943752441109945501494530272756913158345223327190301114731524856120612532091229204807234590422158271062198787368395356438850976805754425283350189121998218346432439028697279006256828798580730873980372674020226272522733588560131223625680796072454402387438324925565366855519665460675147197540128315334754149749976623338968609595576633664494250974594135079023844765003870927667685939407352440639007181979756023738307155560258780924120)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [13634]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 323 s22 13312 (Replay.Compact.unpack 323 13312 41161121519155671158566794584874624347612936539699692098042052086919566787383262441773144475939029587983408950815077787868066528389509711787289287611200594015601249920466788657548134367177558269066339088067482817987541539339700105705321437232270139505591819442507575281479538520542205789257468473999699556680592666608882270001207390560511714179523450021809433835785473850367834422824226317342070685059109687926266159174632917684784029789928874105582710982062278084772138715366036715671455271764220385453660164277138912649734176393099501075648492247678546520286718332082040702660606844228845087472490913936191183541797294808316951874551997711164077541240444456375725452214682629186196895160880861175251181240417301008290983316672154299976396015746983413448023521094633747371259034831134095247452533268442876570872699385373650833745457960255126857789302915120175164999611285737955211286878669894014787855835663217186149969052479966720994019476450283051578732384474536125768389845241368369494192360939462906353795110746957219139721911982779242747155835599881483900452836712957347205373056226004230554015200704700299371539914813693212980339358555203298303031999259098337700551747597923720770693860565895685630000364157161894738593203388037655583831282670093765032311942940378379140801936256170536521279687094539531117936947995857256413149095304975752050564318106705620971679779113166406080625495361265563559276248069291358626852807702457060991629595126620972510438974655592769124562494526785636163287334804009633747771501050765625016411841136625411422462155916173252893819456350828817225719131573116416630926705631520539629867984581372165435095684444904496169263468741478831485849283119533286479541000844019243805203440420245760859402369166483356073491573343694977728610857166001266804931713635211577665563866088844)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem done (f : Nat → Bool) (c : Cert123457.Roots f) : False :=
  Replay.finish (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) (i:=13634) (by decide +kernel)
end Packed123457
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact Q7.Orbit123457.finishSet Packed123457.done z a b c d e len ⟨inj,adj⟩ sh hb hc hd he
