import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit033556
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
def sndPort (b : Bool) : Nat := if b then 30 else 56
def common (b : Bool) : List Nat := if b then [] else []
def exclL (b : Bool) : List Nat := if b then [1,2,4,8,16,32] else [6,34,36,39,46,54]
def exclR (b : Bool) : List Nat := if b then [14,22,26,28,31,62] else [24,40,48,57,58,60]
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
    (degree : ∀ p ∈ [0,30,38,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033556
namespace Q7.Orbit033556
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
    (ports : Ports p a b c d e len = [0,30,38,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit033556
namespace Cert033556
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
end Cert033556
namespace Cert033556
def RootsLLLLLL (f : Nat → Bool) : Prop := (((Valid f 4 ∧ Valid f 1361129467683753853853498429727072845824) ∧ (Valid f 168 ∧ (Valid f 2088 ∧ Valid f 524328))) ∧ ((Valid f 34359738408 ∧ Valid f 2184) ∧ (Valid f 524424 ∧ (Valid f 34359738504 ∧ Valid f 34359740424)))) ∧ (((Valid f 463168356949264781694283940034751631413079938662562256157904123007964536898648 ∧ Valid f 57167437642717661861846934048537059524608) ∧ (Valid f 710509582130919511711526180317532025520128 ∧ (Valid f 178419572882921822670824281165484162776301568 ∧ Valid f 11692013112258518022467017200265248454518188802048))) ∧ ((Valid f 743176689355329604204010142630981773819904 ∧ Valid f 178452239990146232763316765127797612524601344) ∧ (Valid f 11692013144925625246877109692749210767967937101824 ∧ (Valid f 50216813883093446156964717286908962359837790166432752861184 ∧ Valid f 179105582134634434613166444374066607490596864))))
def RootsLLLLLR (f : Nat → Bool) : Prop := (((Valid f 11692013798267769735078959542428457036962903097344 ∧ Valid f 50216813883093446810306861775110812209517036435427718856704) ∧ (Valid f 11692191507331070525982118655183442203593653878784 ∧ (Valid f 50216813883093624519370162566013971322272021602058469638144 ∧ Valid f 50216813894785459212055797666658317698256104572413882138624))) ∧ ((Valid f 25108406947392819186041555504221542509420207914052143284224 ∧ Valid f 10889035741470030830827987437816582766624) ∧ (Valid f 8744 ∧ (Valid f 2097704 ∧ Valid f 137438954024)))) ∧ (((Valid f 590295810358705652264 ∧ Valid f 2105384) ∧ (Valid f 137438961704 ∧ (Valid f 590295810358705659944 ∧ Valid f 137441050664))) ∧ ((Valid f 590295810358707748904 ∧ (Valid f 590295810496144605224 ∧ Valid f 2975429016356685924523747567383381240971264)) ∧ (Valid f 713811682219520298560974767508049904244097024 ∧ (Valid f 46768052582424759922875946478703839931325894098944 ∧ Valid f 200867255532373784630581128083003357147058157525185157136384))))
def RootsLLLLL (f : Nat → Bool) : Prop := RootsLLLLLL f ∧ RootsLLLLLR f
def RootsLLLLRL (f : Nat → Bool) : Prop := (((Valid f 716425050797473105960373484493125884108079104 ∧ Valid f 46768055195793337875683345877420825007305758081024) ∧ (Valid f 200867255532373787243949706035810756545775142601165021118464 ∧ (Valid f 46768766032046541039295982328440765673828761206784 ∧ Valid f 200867255532374498080202909199423392996795083267688024244224))) ∧ ((Valid f 200867255579141836850945449602000778500731415149109674246144 ∧ Valid f 43556142965880123323311949751266331066496) ∧ (Valid f 8389256 ∧ (Valid f 549755814536 ∧ Valid f 549764202632)))) ∧ (((Valid f 2854715888385684530240896205644606058566516736 ∧ Valid f 187072209798858547294839782911950972131745166524416) ∧ (Valid f 803469022129495137991484019935349425585368242507182218674176 ∧ (Valid f 2865692036413086321318370816981925173995241472 ∧ Valid f 187075064120019387351081406190642072116952607752192))) ∧ ((Valid f 803469022129497992312644859991591048864059342492389659901952 ∧ Valid f 174224571863520493293247799005065324265984) ∧ (Valid f 2199056941568 ∧ (Valid f 9444732965739324113408 ∧ Valid f 9444732967938313814528))))
def RootsLLLLRR (f : Nat → Bool) : Prop := (((Valid f 9444732967938347237888 ∧ Valid f 29642774844752946028434172162224104410437116074403984394101141506026860716294736) ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872508630849880656 ∧ (Valid f 29642774844752946028434172162224104410437116074403984394105863872509730344731216 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361442896))) ∧ ((Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508416 ∧ Valid f 29642774844752946028434172162224104410437116074403984394105863872509730361508368) ∧ (Valid f 11462800812759569695365975751890014145729265664 ∧ (Valid f 748288883132693406010933534038733200116892129296384 ∧ Valid f 3213876088517980595903195296572972104732402281618640337895424)))) ∧ (((Valid f 3213876088517991969283246547190774287948721332283008387907584 ∧ Valid f 11462768145652345285273483267927700695980965888) ∧ (Valid f 748300256480077549404325624762568288467810431008768 ∧ (Valid f 748300301070678910724101877003176846326716860203008 ∧ Valid f 3213876088517992013841180801286140447696845927828465068802048))) ∧ ((Valid f 3213876089266269434173061447727378615759827237931211468832768 ∧ (Valid f 3213876089266280807553112698345180798976146288595579518844928 ∧ Valid f 374150150649674330647486262225282291260432549150720)) ∧ (Valid f 1606938044258996007034925275928505547572116832011306653450240 ∧ (Valid f 1606938044633134717200865599149124631603607487062679853465600 ∧ Valid f 1606938044633140403890891224458025723211767012394863878471680))))
def RootsLLLLR (f : Nat → Bool) : Prop := RootsLLLLRL f ∧ RootsLLLLRR f
def RootsLLLL (f : Nat → Bool) : Prop := RootsLLLLL f ∧ RootsLLLLR f
def RootsLLLRLL (f : Nat → Bool) : Prop := (((Valid f 1606938044633140426186191905117913849332071291324317093068800 ∧ Valid f 1606938044633140426169858351505708803085829310167592218918912) ∧ (Valid f 696898287454081973172991196020261297063936 ∧ (Valid f 134227976 ∧ Valid f 8796093032456))) ∧ ((Valid f 8796227241992 ∧ Valid f 45675413380286921971238723685360805124878893056) ∧ (Valid f 2993155356740902872686923910975610601216110479015936 ∧ (Valid f 45683776159736370954916799579713048260443635712 ∧ Valid f 2993201025879476313586789883434668200979429538660352)))) ∧ (((Valid f 12855504354071967876961483875834944166209344526986422373056512 ∧ Valid f 2787593149816327892691964784081045188255744) ∧ (Valid f 537012224 ∧ (Valid f 35184909099008 ∧ Valid f 151115727451829183848448))) ∧ ((Valid f 151115727487013019066368 ∧ Valid f 151115727487013555806208) ∧ (Valid f 474284397516047136454946754595585670566993857190463750305618264096429771459732496 ∧ (Valid f 474284397516047136454946754595585670566993857190463750305693821960138093597107216 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685514716176))))
def RootsLLLRLR (f : Nat → Bool) : Prop := (((Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783151616 ∧ Valid f 474284397516047136454946754595585670566993857190463750305693821960155685783086096) ∧ (Valid f 182735790648197196431609540482060775486488838144 ∧ (Valid f 11972621461100738540256242298548183022419428889329664 ∧ Valid f 11972804104203914506059771476080836012500162868936704))) ∧ ((Valid f 182735104638945483819667198318852193041774542848 ∧ Valid f 11972804148108506615666935785979281361776624583835648) ∧ (Valid f 51422017416287871552436536864659552917077986665804595921420288 ∧ (Valid f 51422017428260310277746627207719363606085687627448538321911808 ∧ Valid f 51422017428260492920849803173522892783618340617529272301518848)))) ∧ (((Valid f 5986402075801943544339407841337532664657873825955840 ∧ Valid f 25711008708143935777965958668835716406886885316671859494748160) ∧ (Valid f 25711008714130155140621003840365621751390735797493830694993920 ∧ (Valid f 25711008714130246484467892503927274466277366571463650899394560 ∧ Valid f 25711008714130246462172591823267386340157062292534197684797440))) ∧ ((Valid f 25711008714130246484124887878070968495106284967172428542246912 ∧ (Valid f 205688069665150755325819909103449452949854270081838647980589056 ∧ Valid f 205688069665150755325166566958961251100004590835569653014593536)) ∧ (Valid f 205688069665151486075941676267454472819097637027328214649798656 ∧ (Valid f 205688069713041240977182037639693715575128440873903984251764736 ∧ Valid f 44601490397061246283071436545296723012091904))))
def RootsLLLRL (f : Nat → Bool) : Prop := RootsLLLRLL f ∧ RootsLLLRLR f
def RootsLLLRRL (f : Nat → Bool) : Prop := (((Valid f 8590074368 ∧ Valid f 562949953561088) ∧ (Valid f 562958543495168 ∧ (Valid f 562958543487488 ∧ Valid f 2417851639229266939478528))) ∧ ((Valid f 191564865667262632096956343617293376200002605902987264 ∧ Valid f 2923050837969924577502038722081694422145389559808) ∧ (Valid f 191561942655799415413534473062845297080725223797424128 ∧ (Valid f 191564865658899852647507359939217481847759470338244608 ∧ Valid f 191564865656286484069554552539818764862683490474262528)))) ∧ (((Valid f 822752278660605944125534968053436426637398049727131031875616768 ∧ Valid f 822752278852167886733596850776366284537893449880468356824301568) ∧ (Valid f 95782432857412970107848719143175012664192719713730560 ∧ (Valid f 411376139330302972092037212099789656191964655096416490414407680 ∧ Valid f 411376139426082481894517934844268141704026262789568029618339840))) ∧ ((Valid f 411376139426083943396068153461254585142212355173085152888750080 ∧ Valid f 411376139426083943394761469172278181442512996680547162956759040) ∧ (Valid f 411376139426083943390580079447553689603475049504425595174387712 ∧ (Valid f 178405961588244985132285746181186892048367616 ∧ Valid f 11010056))))
def RootsLLLRRR (f : Nat → Bool) : Prop := (((Valid f 136839176 ∧ Valid f 143130632) ∧ (Valid f 3746527915612080055285708376801784187150401536 ∧ (Valid f 46563958696790876487034287460286638278632800256 ∧ Valid f 3291009114642412085201970895314861303134608169169953641082126336))) ∧ ((Valid f 48704830235849816308621716414460880983206920192 ∧ Valid f 766247773465848498438273628331719983886406180050829312) ∧ (Valid f 3291009114642412087342842434373801124722037123344196345656246272 ∧ (Valid f 3291009114642412130160273215552597556470616206829050437138644992 ∧ Valid f 713623846352979940529142984724747568193470464)))) ∧ (((Valid f 9007199290916864 ∧ Valid f 38685626227668133626773504) ∧ (Valid f 38685626227668134130089984 ∧ (Valid f 9007199827263488 ∧ Valid f 38685626227668134163120128))) ∧ ((Valid f 9007199290392608 ∧ (Valid f 38685626236675332880990208 ∧ Valid f 38685626236675333384306688)) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078238275608686021425240473616 ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421795351892408401936 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035772416))))
def RootsLLLRR (f : Nat → Bool) : Prop := RootsLLLRRL f ∧ RootsLLLRRR f
def RootsLLLR (f : Nat → Bool) : Prop := RootsLLLRL f ∧ RootsLLLRR f
def RootsLLL (f : Nat → Bool) : Prop := RootsLLLL f ∧ RootsLLLR f
def RootsLLRLLL (f : Nat → Bool) : Prop := (((Valid f 121416805764108066932466369176469931665150427440758720078257618421799855491767336976 ∧ Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492018995216) ∧ (Valid f 121416805764108066932466369176469931665150427440758720078257618421799855492035510288 ∧ (Valid f 3064991265311512191020783755422651187678790161597988864 ∧ Valid f 13164036458569648520819487934762893740983919745509950824019656704))) ∧ ((Valid f 13164036461634639419863560985116723019823934023212051611395293184 ∧ Valid f 3064991276551087771080217818756653197093564360612118528) ∧ (Valid f 13164036458569648532059063514822327804317921754924725023033786368 ∧ (Valid f 3064991093863393993753094513326879935545624720203317248 ∧ Valid f 13164036458569648349371369737495204498888148493376785382624985088)))) ∧ (((Valid f 13164036461634639431103136565176157083157936032626825810409422848 ∧ Valid f 3064991265133117118468280240321196269485041086132912128) ∧ (Valid f 13164036458569648520641092862210390225882464827316201748554579968 ∧ (Valid f 13164036461634639602372859689891342810152252366566242176339017728 ∧ Valid f 13164036461634639419685165912564219504722479105018302535930216448))) ∧ ((Valid f 1532495638721564234028592107224456377993468318717050880 ∧ Valid f 6582018229284824266475552105899647100005090656909048649927884800) ∧ (Valid f 6582018230817319807341435519740123392139984426534068863820103680 ∧ (Valid f 6582018230817319715997588631076561739425097795760099043615703040 ∧ Valid f 6582018230817319801632450193434154602922255962729807226580500480))))
def RootsLLRLLR (f : Nat → Bool) : Prop := (((Valid f 6582018230817319807252237983463871634589256967437194326087565312 ∧ Valid f 2854495385411919762116571938898990272773881856) ∧ (Valid f 154742504910672534404857856 ∧ (Valid f 154742504910672536551817216 ∧ Valid f 154742504910672534404333696))) ∧ ((Valid f 154742504946701331423297536 ∧ Valid f 485667223056432267729865476705879726660601709763034880312953102434744085700910776384) ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687181407569582489664 ∧ (Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968091971584 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421967018229824)))) ∧ (((Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968091709504 ∧ Valid f 485667223056432267729865476705879726660601709763034880313030473687199421968075194432) ∧ (Valid f 52656145834278593363409896730483059955162693140950693883030798336 ∧ (Valid f 52656145834278594093982309434346274071872823752911016818949226496 ∧ Valid f 52656145834278593363231534325037780850153730706719258257314021376))) ∧ ((Valid f 52656145846538557690158601635761591187232880863719419968451772416 ∧ (Valid f 6129982537491675681260482378499965259308151300203479040 ∧ Valid f 26328072917139297048507627168744702349622502374970472625046814720)) ∧ (Valid f 26328072923269279211971160824106607518162077453470553480615690240 ∧ (Valid f 26328072923269278846595773269452360907302530930374674199798087680 ∧ Valid f 26328072923269279211881979621383967965657596236354835667757301760))))
def RootsLLRLL (f : Nat → Bool) : Prop := RootsLLRLLL f ∧ RootsLLRLLR f
def RootsLLRLRL (f : Nat → Bool) : Prop := (((Valid f 26328072923269279206262191831354250933990595231647448568250236928 ∧ Valid f 11417981541647679048466287755595961091095527424) ∧ (Valid f 8633974784 ∧ (Valid f 44040704 ∧ Valid f 144115188119896064))) ∧ ((Valid f 618970019642690137493602304 ∧ Valid f 8631878144) ∧ (Valid f 144115196707733504 ∧ (Valid f 618970019642690146081439744 ∧ Valid f 144115188117799424)))) ∧ (((Valid f 618970019642690137491505664 ∧ Valid f 618970019786805325567361024) ∧ (Valid f 8625586688 ∧ (Valid f 144115196701442048 ∧ Valid f 618970019642690146075148288))) ∧ ((Valid f 144115188111507968 ∧ Valid f 618970019642690137485214208) ∧ (Valid f 618970019786805325561069568 ∧ (Valid f 144115196699345408 ∧ Valid f 618970019642690146073051648))))
def RootsLLRLRR (f : Nat → Bool) : Prop := (((Valid f 618970019786805334148907008 ∧ Valid f 618970019786805325558972928) ∧ (Valid f 2937989375435218415158481668111785738243883925504 ∧ (Valid f 14986274997984442271605295927018703997343105024 ∧ Valid f 49039857322694544240879683619921896555019350841894109184))) ∧ ((Valid f 210624583337114373410822156140753443388902193480317921440640794624 ∧ Valid f 2937275925813437298738445818374859995741016817664) ∧ (Valid f 49039860244984195056332540086762419002860642585567821824 ∧ (Valid f 210624583337114376333111806956206299855742715928159213184314507264 ∧ Valid f 49039857321981094619098567199886046818093608339027001344)))) ∧ (((Valid f 210624583337114373410108706518972326968866343743392178937773686784 ∧ Valid f 210624583386154230717816975761867568317182944371392825782324690944) ∧ (Valid f 2935135054274378358916858389420685753036442697728 ∧ (Valid f 49039860242843323517273600265174990048686399880993701888 ∧ Valid f 210624583337114376330970935417147360034155286973984970479740387328))) ∧ ((Valid f 49039857319840223080039627378298617863919365634452881408 ∧ (Valid f 210624583337114373407967834979913387147278914789217936233199566848 ∧ Valid f 210624583386154230715676104222808628495595515417218583077750571008)) ∧ (Valid f 49039860242129873895492483845139140311760657378126594048 ∧ (Valid f 210624583337114376330257485795366243614119437237059227976873279488 ∧ Valid f 210624583386154233637965755038261484962436037865059874821424283648))))
def RootsLLRLR (f : Nat → Bool) : Prop := RootsLLRLRL f ∧ RootsLLRLRR f
def RootsLLRL (f : Nat → Bool) : Prop := RootsLLRLL f ∧ RootsLLRLR f
def RootsLLRRLL (f : Nat → Bool) : Prop := (((Valid f 210624583386154230714962654601027512075559665680292840574883463168 ∧ Valid f 24519930128557987334452531298125571495490178155072716800) ∧ (Valid f 105312291668557188172621793284389411182615719958139463454446059520 ∧ (Valid f 105312291693077116826475927905837031856774020272139786876721561600 ∧ Valid f 105312291693077115364974377687220045413335834179756269753451151360))) ∧ ((Valid f 105312291693077116826119203094946473646756095403676915625288007680 ∧ Valid f 105312291693077116825048767325417003735962380926589794273000947712) ∧ (Valid f 45671926166590716193865151022383844364382109696 ∧ (Valid f 7770675568902916283677847627294075626569627356208558085007249638955905371198462362624 ∧ Valid f 7770675568902916283677847627294075626569627356208558085008487578994902521097209775104)))) ∧ (((Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473361485824 ∧ Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473361224704) ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751472287745024 ∧ (Valid f 7770675568902916283677847627294075626569627356208558085008487578995190751473093051392 ∧ Valid f 842498333544616922859850618404110048302238662721171362299533852672))) ∧ ((Valid f 98079715117897626197369937403689178366510195403149803520 ∧ Valid f 421249166674228747294152849997117456941649772217107336600643174400) ∧ (Valid f 421249166772308461909569388482907939638282973473108630289745182720 ∧ (Valid f 421249166772308461909480533951257544186703417095616046974369792000 ∧ Valid f 421249166772308461544194327599325937128348351789635885506410577920))))
def RootsLLRRLR (f : Nat → Bool) : Prop := (((Valid f 421249166772308461818225884598870234291539257923938951691897929728 ∧ Valid f 182687704666362864775460604089535377457528438784) ∧ (Valid f 9263120384 ∧ (Valid f 9261031424 ∧ Valid f 2305843018474717184))) ∧ ((Valid f 9903520314283042208454017024 ∧ Valid f 673193984) ∧ (Valid f 2305843009886879744 ∧ (Valid f 9903520314283042199866179584 ∧ Valid f 2305843009884790784)))) ∧ (((Valid f 9903520314283042199864090624 ∧ Valid f 9903520316588885209077776384) ∧ (Valid f 9128910848 ∧ (Valid f 2305843018342596608 ∧ Valid f 9903520314283042208321896448))) ∧ ((Valid f 2305843018340507648 ∧ (Valid f 9903520314283042208319807488 ∧ Valid f 9903520316588885217533493248)) ∧ (Valid f 2305843009752670208 ∧ (Valid f 9903520314283042199731970048 ∧ Valid f 9903520316588885208945655808))))
def RootsLLRRL (f : Nat → Bool) : Prop := RootsLLRRLL f ∧ RootsLLRRLR f
def RootsLLRRRL (f : Nat → Bool) : Prop := (((Valid f 9903520316588885208943566848 ∧ Valid f 3152076529341112397317224563529210008701295919104) ∧ (Valid f 3151365693087909233704588112509269342178292793344 ∧ (Valid f 784637720074698000974233095277653722557279691691108859904 ∧ Valid f 3369993333393829977484739791372213251581338473362056821271055826944))) ∧ ((Valid f 229076042272456377237747590061428050434619080704 ∧ Valid f 3369993333393829974562450140556760395114497950914215529527382114304) ∧ (Valid f 784637717151697513905577075198176749089497733424432021504 ∧ (Valid f 3369993333393829974561739304303557231501861499894274863004378988544 ∧ Valid f 3369993334178467691485071612189881093074927109942285212517195055104)))) ∧ (((Valid f 3106407390767671497451252104471610245382236274688 ∧ Valid f 784637720029739698653995359024317714519620594895052341248) ∧ (Valid f 3369993333393829977439781489051975515328002465324397724474999308288 ∧ (Valid f 784637720029028862400792195411681263499679928372049215488 ∧ Valid f 3369993333393829977439070652798772351715366014304457057951996182528))) ∧ ((Valid f 3369993334178467694362402960685096213288431624352467407464812249088 ∧ Valid f 784637717106739211585339338944840741051838636628375502848) ∧ (Valid f 3369993333393829974516781001983319495248525491856615766208322469888 ∧ (Valid f 3369993334178467691440113309869643356821591101904626115721138536448 ∧ Valid f 3369993334178467691439402473616440193208954650884685449198135410688))))
def RootsLLRRRR (f : Nat → Bool) : Prop := (((Valid f 392318860129051058540049378160768080798161948880740024320 ∧ Valid f 1684996666696914988834071953739039456312610456200550513670713507840) ∧ (Valid f 1684996667089233847295738107682201387099143261224555688427121541120 ∧ (Valid f 1684996667089233845834237864147873377059404774490664709293783121920 ∧ Valid f 1684996667089233847272903538395480937166157031695755806767591718912))) ∧ ((Valid f 730750818665451459101842416358141509830113755136 ∧ Valid f 9223372047726411776) ∧ (Valid f 9223372047600582656 ∧ (Valid f 9223372039144865792 ∧ Valid f 3138550871392766401411742723306910440864269115736096505856)))) ∧ (((Valid f 3138550871349948970630563926875161861780784261644614107136 ∧ Valid f 13479973336713870768680602018754967343931617501112171511923653738496) ∧ (Valid f 3138550868472617622135348806661657347370602066696996913152 ∧ (Valid f 3138550868469774277122536152211111543290839400604984410112 ∧ Valid f 3138550868426956846341357355779362964207354546513502011392))) ∧ ((Valid f 13479973336713870765760453239478573427286364407618504462884554145792 ∧ (Valid f 2923003274661805836407369665432566039320455020544 ∧ Valid f 158456325028528675197858873344)) ∧ (Valid f 9160491008 ∧ (Valid f 158456325028528675196248260608 ∧ Valid f 158456325028528675196214837248))))
def RootsLLRRR (f : Nat → Bool) : Prop := RootsLLRRRL f ∧ RootsLLRRRR f
def RootsLLRR (f : Nat → Bool) : Prop := RootsLLRRL f ∧ RootsLLRRR f
def RootsLLR (f : Nat → Bool) : Prop := RootsLLRL f ∧ RootsLLRR f
def RootsLL (f : Nat → Bool) : Prop := RootsLLL f ∧ RootsLLR f
def RootsLRLLLL (f : Nat → Bool) : Prop := (((Valid f 158456325028528675195711520768 ∧ Valid f 158456325065422163343130492928) ∧ (Valid f 497323236409786642155382248146820840100456150797347717440463976893177943756617034039296 ∧ (Valid f 497323236409786642155382248146820840100456150797347717440543205055673761350136868438016 ∧ Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094210577924096))) ∧ ((Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094210561212416 ∧ Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094210309554176) ∧ (Valid f 497323236409786642155382248146820840100456150797347717440543205055692208094209504247808 ∧ (Valid f 3836486399484017221530955757316788223319834886144 ∧ Valid f 53919893334301279593170471972032881507558961530961387888804043423744)))) ∧ (((Valid f 53919893334301279592987828868856915704029783998308397808070063816704 ∧ Valid f 3117153562360213441477579628714242674582930587648) ∧ (Valid f 12554203473890470488541395226646629389482408266787987652608 ∧ (Valid f 53919893334301279592451139134909077727505585402358842340067139125248 ∧ Valid f 12554203473879097108490144608844446173163357602419937640448))) ∧ ((Valid f 53919893334301279592439765754857827109703402186039791675699089113088 ∧ Valid f 53919893346855483063213082681039008894872451946807957267904146178048) ∧ (Valid f 12554203473707827385365429423117451856829418186054008045568 ∧ (Valid f 53919893334301279592268496031733111923976407869705852259333159518208 ∧ Valid f 6277101738772134591679524791701062271354830556325415485440))))
def RootsLRLLLR (f : Nat → Bool) : Prop := (((Valid f 26959946673427741533439127377953956934715065158177130389067519754240 ∧ Valid f 26959946673427741533433440687928331625813973550017605056883494748160) ∧ (Valid f 26959946673427741533347805826365974032950476391850635348700529950720 ∧ (Valid f 26959946673427741533073774269366429735787285485716332282515042598912 ∧ Valid f 11692013098647223345629478661730264157281820082176))) ∧ ((Valid f 721554505736 ∧ Valid f 8967891714056) ∧ (Valid f 9380208574472 ∧ (Valid f 245532275074313949193586559604042544161650812911616 ∧ Valid f 3051615418749647552144661438419305941901041295425536)))) ∧ (((Valid f 3191919575933414232292215182360069111788010819551232 ∧ Valid f 766446534655624154234984582220111713296902222063337472) ∧ (Valid f 215679573337205118556100343375882101200165800337446067381489853530112 ∧ (Valid f 769252617799299487837935657098926976694641612545851392 ∧ Valid f 46768052394588893382517914646921056629127280328704))) ∧ ((Valid f 9009570076688384 ∧ (Valid f 9042555425521664 ∧ Valid f 9044720089038848)) ∧ (Valid f 2535301200456467812529123360768 ∧ (Valid f 9042521065783328 ∧ Valid f 2535301200456467845514472194048))))
def RootsLRLLL (f : Nat → Bool) : Prop := RootsLRLLLL f ∧ RootsLRLLLR f
def RootsLRLLRL (f : Nat → Bool) : Prop := (((Valid f 7957171782556586274486115970349133441607298412757563479047423630290551956722979952394256 ∧ Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186124476655599616) ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780181620877028229136 ∧ (Valid f 7957171782556586274486115970349133441607298412757563479048691280890780186106884469555216 ∧ Valid f 3065797830635584375127542488328277755464328319130927104))) ∧ ((Valid f 3077758760035500484610121444999227815697192471062642688 ∧ Valid f 862718293348820486197022786507396074983779320130746779109542223413248) ∧ (Valid f 862718293348823539215483105270356085753247471137323519566387198558208 ∧ (Valid f 862718293348823550439815679971690497557546986398377110523949128613888 ∧ Valid f 1538908610050502304881295531211683647502708262473564160)))) ∧ (((Valid f 431359146674410243127741426005760613726698372135113043666798053949440 ∧ Valid f 431359146674411769636971585387240619111432447638401413895220541521920) ∧ (Valid f 431359146674411775249137872737907825013582205268928209374001506549760 ∧ (Valid f 431359146674411775617436285345295360400910783113431530327296507379712 ∧ Valid f 31828687130226345097944463881396533766429193651030253916189694521162207826888569735086144))) ∧ ((Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744424187803729984 ∧ Valid f 31828687130226345097944463881396533766429193651030253916194765123563120744494539368038464) ∧ (Valid f 6154494468924891115248983250677215889255501422510735360 ∧ (Valid f 1725436586697647101353157890438593540613087858596829919416420401152000 ∧ Valid f 1725436586697640971370994426904938178707919319021751419335564832276480))))
def RootsLRLLRR (f : Nat → Bool) : Prop := (((Valid f 1725436586697647077407915064430858200246855621034904900249254782566400 ∧ Valid f 1725436586697647101347311883911048000423213180927620762213429836513280) ∧ (Valid f 1725436586697647100979013471303660465035884603083117441260134835683328 ∧ (Valid f 748288838313422294120286634350736906066036485259264 ∧ Valid f 565836171444224))) ∧ ((Valid f 144118074293878784 ∧ Valid f 2886218023424) ∧ (Valid f 40564819207303340850780720594944 ∧ (Valid f 144680886808346624 ∧ Valid f 565698732491264)))) ∧ (((Valid f 40564819207303341413593235062784 ∧ Valid f 144117936854925824) ∧ (Valid f 40564819207303484965831357497344 ∧ (Valid f 40564819207303340850643281641984 ∧ Valid f 144680474491486208))) ∧ ((Valid f 565286415630848 ∧ (Valid f 40564819207303341413180918202368 ∧ Valid f 144117524538065408)) ∧ (Valid f 40564819207303484965419040636928 ∧ (Valid f 40564819207303340850230964781568 ∧ Valid f 144680337052533248))))
def RootsLRLLR (f : Nat → Bool) : Prop := RootsLRLLRL f ∧ RootsLRLLRR f
def RootsLRLL (f : Nat → Bool) : Prop := RootsLRLLL f ∧ RootsLRLLR f
def RootsLRLRLL (f : Nat → Bool) : Prop := (((Valid f 40564819207303485528231555104768 ∧ Valid f 40564819207303341413043479249408) ∧ (Valid f 40564819207303484965281601683968 ∧ (Valid f 192544071708522474055826254601373990141551176941830144 ∧ Valid f 49040839436808729834228137745017479217988860696544149504))) ∧ ((Valid f 982129100460591332896396700878589988213851993145344 ∧ Valid f 13803492693581127575851640824840417665935094151926115299533835116478464) ∧ (Valid f 49232354611364571352629548605496620944884574096975724544 ∧ (Valid f 192497303656302109734307257180020316883927252424720384 ∧ Valid f 13803492693581127767366815380681936067345954631067842195247235548053504)))) ∧ (((Valid f 49040792668756509469906618747596125544731236772027039744 ∧ Valid f 13803492693581176615662180480889296239657445047173070042556755150372864) ∧ (Valid f 13803492693581127575804872772620053344416096730572442041909910599368704 ∧ (Valid f 49232214307207387585949401051752680181714687127451598848 ∧ Valid f 192356999499118343054159703436079553714040282900594688))) ∧ ((Valid f 13803492693581127767226511223498169387198400887127079025360266023927808 ∧ Valid f 49040652364599325703226471193852184781561349802502914048) ∧ (Valid f 13803492693581176615521876323705529559509891303232306872669785626247168 ∧ (Valid f 13803492693581127575664568615436286664268542986631678872022941075243008 ∧ Valid f 49232167539155167221627882054331326508457063202934489088))))
def RootsLRLRLR (f : Nat → Bool) : Prop := (((Valid f 13803492693581176807037050879547047960920751782374033768383186057822208 ∧ Valid f 13803492693581127767179743171277805065679403465773405767736341506818048) ∧ (Valid f 13803492693581176615475108271485165237990893881878633615045861109137408 ∧ (Valid f 24616574834127726794194457465269455925323135994801684480 ∧ Valid f 6901746346790588404009589989916707360976813994979687978795986363351040))) ∧ ((Valid f 6901746346790563884080936135782085913356139836679373978472564087848960 ∧ Valid f 6901746346790588308228618685885765999511885044731987902127323889008640) ∧ (Valid f 6901746346790588403986205963806525200217315284302851349984024104796160 ∧ (Valid f 6901746346790588403916053885214641860143538412332469765040539342733312 ∧ Valid f 509258994083621521567111422102344540262867098416484062659035112338595325229161326900675584)))) ∧ (((Valid f 509258994083621521567111422102344540262867098416484062659116241977009931622626739754107904 ∧ Valid f 509258994083621521567111422102344540262867098416484062659116241977009931910786747161641984) ∧ (Valid f 98112645170309575288630902205257137536196201422457405440 ∧ (Valid f 27606985387162353262384193758334941296979600159232586818841388704071680 ∧ Valid f 27606985387162255182669578341796455506496903526031330817547699602063360))) ∧ ((Valid f 27606985387162353262378347752134066829033826406488217284772895622430720 ∧ (Valid f 11972621413014756705924586149611790497056583764148224 ∧ Valid f 607067857485824)) ∧ (Valid f 2306449939632226304 ∧ (Valid f 606930418540544 ∧ Valid f 649037107316853454173242459684864))))
def RootsLRLRL (f : Nat → Bool) : Prop := RootsLRLRLL f ∧ RootsLRLRLR f
def RootsLRLRRL (f : Nat → Bool) : Prop := (((Valid f 2305887127117758464 ∧ Valid f 44117904072704) ∧ (Valid f 649037107316853453610429945217024 ∧ (Valid f 2305886989678813184 ∧ Valid f 649037107316855759453301719957504))) ∧ ((Valid f 649037107316853453610292506271744 ∧ Valid f 2306441280978157568) ∧ (Valid f 598271764471808 ∧ (Valid f 649037107316853454164583805616128 ∧ Valid f 2306441143539212288)))) ∧ (((Valid f 649037107316855760007455580356608 ∧ Valid f 2305878331024744448) ∧ (Valid f 649037107316853453601633852203008 ∧ (Valid f 649037107316855759444505626943488 ∧ Valid f 206574487426899142070581628995450307130248129354399744))) ∧ ((Valid f 784844244642709600032650877012039105398868049697517338624 ∧ Valid f 206527719377292146327015438973495350857700184701272064) ∧ (Valid f 15012544821450627925604578494353623961986784269697024 ∧ (Valid f 784652682700104151518505899961538008715699788352432635904 ∧ Valid f 220855883097298041212877964361920853510657547689159072670558569589899264))))
def RootsLRLRRR (f : Nat → Bool) : Prop := (((Valid f 784841298255408740932367778383416349372300423337510699008 ∧ Valid f 203581332076433046043916810350739324290073824694632448) ∧ (Valid f 220855883097298041401493519666510267372535969567499729271193554667962368 ∧ (Valid f 784841251487359133936624212193394394416027875392857571328 ∧ Valid f 220855883097298826039163674949211157952831352611154821008995122830901248))) ∧ ((Valid f 220855883097298041401446751616903271628969779545544772998645610014834688 ∧ Valid f 784649736312803292418222801332915252689132161992425996288) ∧ (Valid f 220855883097298825847648500393369639551420492132013094113281722399326208 ∧ (Valid f 220855883097298041209931577061061753227558919066403046102932209583259648 ∧ Valid f 220855883097298825847601732343762643807854302110058137840733777746198528)))) ∧ (((Valid f 392428132016088898485700000221998028037602890565969510400 ∧ Valid f 110427941548649020708229648217783153202379015073603216088275674548142080) ∧ (Valid f 47890485652059026823698344598447161988226335056592896 ∧ (Valid f 9224084520389574656 ∧ Valid f 9224076274052366336))) ∧ ((Valid f 9223522120191967232 ∧ (Valid f 3138793313276953930741189684473362846808742405569706459136 ∧ Valid f 3138790507193810255407586733398484031545344666179223945216)) ∧ (Valid f 883423532389195303581968871972136309926945275263253340178953320504754176 ∧ (Valid f 3138601938406555272989468421166627645845016579138799009792 ∧ Valid f 883423532389195303390594001573478558205681968528052376453126889597304832))))
def RootsLRLRR (f : Nat → Bool) : Prop := RootsLRLRRL f ∧ RootsLRLRRR f
def RootsLRLR (f : Nat → Bool) : Prop := RootsLRLRL f ∧ RootsLRLRR f
def RootsLRL (f : Nat → Bool) : Prop := RootsLRLL f ∧ RootsLRLR f
def RootsLRRLLL (f : Nat → Bool) : Prop := (((Valid f 10384593717069655257799864472305664 ∧ Valid f 705886465163264) ∧ (Valid f 600333348896768 ∧ (Valid f 10384593717069655257661326007205888 ∧ Valid f 10384593717069655257626141635248128))) ∧ ((Valid f 32592575621351777380295131014550050576823494298654980010178247189670100814660783383039246336 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289313879368400896) ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635623842569805658914816 ∧ (Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289296287182422016 ∧ Valid f 32592575621351777380295131014550050576823494298654980010183439486528635642289243510624288768)))) ∧ (((Valid f 3533694129556768659418020051159146922479384102893085516680661789818486784 ∧ Valid f 240200717143210046809673255909657983391788548315152384) ∧ (Valid f 3533694129556768659406795718584445588067579803377824463089704227888431104 ∧ (Valid f 204282852904165776691899497460822611900724350138974208 ∧ Valid f 3533694129556768659370877854345401317949806044928989091598640029712252928))) ∧ ((Valid f 3533694129556768659370129565551689386052747004577709791237872915262210048 ∧ Valid f 12554395781004852678691564821326644043026114591878815940608) ∧ (Valid f 3533694129556768659358905232976988051640942705062448737646915353332154368 ∧ (Valid f 6277323603027262994291194618817892945313276020633024593920 ∧ Valid f 1766847064778390606906900527983612061823572091627028553124978472811233280))))
def RootsLRRLLR (f : Nat → Bool) : Prop := (((Valid f 1766847064778384329805165141325148971232679507102148169042182370282700800 ∧ Valid f 1766847064778390606906526383586756095875042571451388902944594915586211840) ∧ (Valid f 1766847064778390606900914217299405428669140421693758376149116134621184000 ∧ (Valid f 1766847064778390606882955285179883293610253542469340690403584035533094912 ∧ Valid f 14134776518227074836657048088941844142384158218120300127218305055301042176))) ∧ ((Valid f 3064991081731777716716694054300618367246485443621945344 ∧ Valid f 2458965533983244288) ∧ (Valid f 2458965396546387968 ∧ (Valid f 153122524771647488 ∧ Valid f 2314850345909485568)))) ∧ (((Valid f 836742612080827711252550859341983461176888189702088163328 ∧ Valid f 836742565313488940510010456764597957240556308280438161408) ∧ (Valid f 52104895158206239619430161381554302148818506712275222528 ∧ (Valid f 56539106072908298598770368413927237537016263563659461887653276163797680128 ∧ Valid f 787702754773832891631436734413702710285813285360404267008))) ∧ ((Valid f 420286925466853028622399853425194188560329892537869271040 ∧ (Valid f 28269553036454149693619685478382912952463105804939520397913217974455500800 ∧ Valid f 28269553036454149693619662094713527581192904516246768429747277263630499840)) ∧ (Valid f 28269553036454149301300827017072177135902756824724940883878376479549030400 ∧ (Valid f 28269553036454149669099756824885503141906043340799144952375765803613552640 ∧ Valid f 28269553036454149693236561593523252661050009018416514594370906978005286912))))
def RootsLRRLL (f : Nat → Bool) : Prop := RootsLRRLLL f ∧ RootsLRRLLR f
def RootsLRRLRL (f : Nat → Bool) : Prop := (((Valid f 12259964326927110866866776217202473468985941774487781376 ∧ Valid f 9403516571705409536) ∧ (Valid f 9403516021957984256 ∧ (Valid f 9259401383637942272 ∧ Valid f 3199850876400185514607802122761504163080153803078726844416))) ∧ ((Valid f 3199850689330830431637640512451962147334826277392126836736 ∧ Valid f 226156424291633197386512769423069506278146531489924802035492880884816674816) ∧ (Valid f 3151577266862910015569514191406269423796163520729943375872 ∧ (Valid f 3151577079793554932599352581096727408050835995043343368192 ∧ Valid f 3150811019095331566525746937654810841143253141441617068032)))) ∧ (((Valid f 226156424291633197337472912118215558196091346383231480098592219247706898432 ∧ Valid f 49039857307708443467467104868809893875943767097951125504) ∧ (Valid f 2658455991569831745987758105689063424 ∧ (Valid f 37046610534783254528 ∧ Valid f 153124586387406848))) ∧ ((Valid f 2658455991569831745960738706914541568 ∧ Valid f 2658455991569831745960736507924840448) ∧ (Valid f 2658455991569831782845217456089202688 ∧ (Valid f 2658455991569831745951731507693355008 ∧ Valid f 8343699359066055009355553539724812947666814540455674882605631280555545803849240526886646317056))))
def RootsLRRLRR (f : Nat → Bool) : Prop := (((Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144333946909884416 ∧ Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722144332847415033856) ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719703697589873217110016 ∧ (Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722139830347299291136 ∧ Valid f 8343699359066055009355553539724812947666814540455674882606960508551330719722126319548417179648))) ∧ ((Valid f 64365561005205645473344695426947336448893106969173295104 ∧ Valid f 904625697166532776811013133096741612154722330340629892270249418193532616704) ∧ (Valid f 904625697166532776807948890303848147860299756572963624639918003786627416064 ∧ (Valid f 904625697166532776807948142026427815979653315334795561658607901040227385344 ∧ Valid f 12606309067451640062278056765625077695184654082919773503488)))) ∧ (((Valid f 52105596689696516148125598258211150735539155082766450688 ∧ Valid f 904625697166532776798753917058652814710149674410061769538205569053525803008) ∧ (Valid f 904625697166532776798753168781232482829503233171893706556895466307125772288 ∧ (Valid f 904625697166532776795688925988339018535080659404227438926564051900220571648 ∧ Valid f 6333804444548846799077019162879778175142499804449089781760))) ∧ ((Valid f 452312848583266394707128604733324948358031200955703484543833011434469457920 ∧ (Valid f 452312848583266394707128230594614782417707980336619453053177960061269442560 ∧ Valid f 452312848583266388430026869352353175293065617272270212319275547515965931520)) ∧ (Valid f 452312848583266394705596109198168050270496693452786319238012252857816842240 ∧ (Valid f 452312848583266394700998622575570383695421652371335391687156035491266035712 ∧ Valid f 196159429230833773869868419475239575503775068391804502016))))
def RootsLRRLR (f : Nat → Bool) : Prop := RootsLRRLRL f ∧ RootsLRRLRR f
def RootsLRRL (f : Nat → Bool) : Prop := RootsLRRLL f ∧ RootsLRRLR f
def RootsLRRRLL (f : Nat → Bool) : Prop := (((Valid f 12105684594464915456 ∧ Valid f 12105675798506110976) ∧ (Valid f 9799841585385439232 ∧ (Valid f 4120114261617942195696415982493606240158980129990614450176 ∧ Valid f 4119351007002862504956413290126568488514795015779370663936))) ∧ ((Valid f 4119348013893181177433827525173896236589554604793770541056 ∧ Valid f 3335479537849960353906118785739185341093809954782458150912) ∧ (Valid f 3335476544740279026383533020786513089168569543796858028032 ∧ (Valid f 3334713290125199335643530328419475337524384429585614241792 ∧ Valid f 3618502788666131110321303578491343202369040868074205560809809674483051528192)))) ∧ (((Valid f 784637716923335095479473677900958302015100273567218008064 ∧ Valid f 2314885393377394688) ∧ (Valid f 42535295865117307935236711321811550208 ∧ (Valid f 42535295865117307935236676137976332288 ∧ Valid f 42535295865117307935227704123093680128))) ∧ ((Valid f 133499189745056880149688856635597007162669032647290798121690100488888732861311079715086287241216 ∧ Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540628050504318976) ∧ (Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277540610458586710016 ∧ (Valid f 133499189745056880149688856635597007162669032647290798121711368136821291515277536124451145383936 ∧ Valid f 983862137418588351732421656205959099972765893898864164864))))
def RootsLRRRLR (f : Nat → Bool) : Prop := (((Valid f 14474011154664524428930235263321889128724806874635569000815428517431013801984 ∧ Valid f 980809118958269588772410886737808093396025437053889019904) ∧ (Valid f 14474011154664524428927170272422845055674453045356728986537726416643638165504 ∧ (Valid f 13341906178961116105534132083146052356674278175187432112128 ∧ Valid f 787714680809167592619259161316869136260064307658755145728))) ∧ ((Valid f 14474011154664524428734087806712468369611644379746479037102726931190904782848 ∧ Valid f 14474011154664524428734075834273743059521301319935790029401765287248504291328) ∧ (Valid f 14474011154664524428731022815813424296561290550467639022825024830403529146368 ∧ (Valid f 7161357648868348994820090052554199922990384117392164782080 ∧ Valid f 7237005577332262221134544211819999383316282661769004873411715429158239600640)))) ∧ (((Valid f 7237005577332262221134538225600636728271111131863660369561234607187039354880 ∧ Valid f 7237005577332262221133011716370477346791105747129584866272864378764551782400) ∧ (Valid f 7237005577332262221036464497295926348714529884419115387704883814066984845312 ∧ (Valid f 4611686018427387904 ∧ Valid f 1569275433846670190958947355801916604025588861116008628224))) ∧ ((Valid f 46693320936577302528 ∧ (Valid f 46152888981292843008 ∧ Valid f 46117000921762234368)) ∧ (Valid f 9835861586177163264 ∧ (Valid f 9259541571362095104 ∧ Valid f 9259400836021223424))))
def RootsLRRRL (f : Nat → Bool) : Prop := RootsLRRRLL f ∧ RootsLRRRLR f
def RootsLRRRRL (f : Nat → Bool) : Prop := (((Valid f 9223512776490614784 ∧ Valid f 533996758980227520598755426542388028650676130589163192486845472547285166061053957588853507227648) ∧ (Valid f 15888913767697535683459341977494405615759087218799587360768 ∧ (Valid f 15705014302793629020456340334236368513724838524137555099648 ∧ Valid f 15692802228952353968616297256363764487417876696757654519808))) ∧ ((Valid f 15692754339197452728254925017121008456614030120988052553728 ∧ Valid f 3346970261251101266654629907296275257023326242848987152384) ∧ (Valid f 3334758187409826214814586829423671230716364415469086572544 ∧ (Valid f 3334710297654924974453214590180915199912517839699484606464 ∧ Valid f 57896044618658097715120202801268128082422755463899354803283168333828083154944)))) ∧ (((Valid f 3150858722505919551811585186165634128682115720807054311424 ∧ Valid f 3150810832751018311450212946922878097878269145037452345344) ∧ (Valid f 57896044618658097714936303336364221419419753820641317701248919639166050893824 ∧ (Valid f 3138598758909743259610169869050274071571307317657551765504 ∧ Valid f 57896044618658097714924091262522946367579710742768713674941957811786150313984))) ∧ ((Valid f 57896044618658097714924043372768045127218338503525957644138111236016548347904 ∧ Valid f 28948022309329048865412632497639079990285685477791082090264068226695586381824) ∧ (Valid f 12554203470773361527671578846415332832241604377075488129024 ∧ (Valid f 48566818381563428864 ∧ Valid f 48423266143440994304))))
def RootsLRRRRR (f : Nat → Bool) : Prop := (((Valid f 48422703202077507584 ∧ Valid f 680564733841876926975171918057023995904) ∧ (Valid f 46261538322303156224 ∧ (Valid f 46260975380939669504 ∧ Valid f 680564733841876926973010190235886157824))) ∧ ((Valid f 46117423142817234944 ∧ Valid f 680564733841876926972866637997763723264) ∧ (Valid f 680564733841876926972866075056400236544 ∧ (Valid f 16526431912697745448536414340788934236144482693627965865984 ∧ Valid f 16477583617332645241176242029298518130916635384108363546624)))) ∧ (((Valid f 16477392058313040279730753072327494007701249081029955682304 ∧ Valid f 231584178474632390863619362072765852711608916567201252421183851057544349876224) ∧ (Valid f 15741985757717018589164235456266369722779640605460234502144 ∧ (Valid f 15741794198697413627718746499295345599564254302381826637824 ∧ Valid f 231584178474632390862883764213150226059596909994169104013046856278896220831744))) ∧ ((Valid f 15692945903332313420358574187804929494336406992862224318464 ∧ (Valid f 231584178474632390862834915917785125852236737682678687907819008969376618512384 ∧ Valid f 231584178474632390862834724358765520890791248725707663784603622666298210648064)) ∧ (Valid f 1054553091544962368327134882034255465612902711529411943858176 ∧ (Valid f 200867255532373784442745261542645325315865670033207810064384 ∧ Valid f 38837479824882910619500544))))
def RootsLRRRR (f : Nat → Bool) : Prop := RootsLRRRRL f ∧ RootsLRRRRR f
def RootsLRRR (f : Nat → Bool) : Prop := RootsLRRRL f ∧ RootsLRRRR f
def RootsLRR (f : Nat → Bool) : Prop := RootsLRRL f ∧ RootsLRRR f
def RootsLR (f : Nat → Bool) : Prop := RootsLRL f ∧ RootsLRR f
def RootsL (f : Nat → Bool) : Prop := RootsLL f ∧ RootsLR f
def RootsRLLLLL (f : Nat → Bool) : Prop := (((Valid f 38846776983896060233515008 ∧ Valid f 2535301361607215030920049328128) ∧ (Valid f 2535339896117715247224993087488 ∧ (Valid f 38695661256444231586676768 ∧ Valid f 2535340037788709733314349498368))) ∧ ((Valid f 13218873219329986380392622916859946213672957102231476712293531648 ∧ Valid f 862718348185581233767387635654084582698562432591475482233121032634368) ∧ (Valid f 862731460800022387128036058064758086585399013767904749822657091862528 ∧ (Valid f 862731509008163714897744324323620856820277089433994563306442150903808 ∧ Valid f 6609562151699700923811593618736307995180216012218346545128407040)))) ∧ (((Valid f 431359174218332651591427433109202597684169560033198843724749497958400 ∧ Valid f 431365730525553228271751644314539349627587850621413477519517527572480) ∧ (Valid f 431365754629623892156605777443970734745026888454458384261410057093120 ∧ (Valid f 431365756211453529474049329930589669393358825312251956266346754342912 ∧ Valid f 155358773736687023062777856))) ∧ ((Valid f 10141205418094661226462326030336 ∧ Valid f 10141360151154838933257397993472) ∧ (Valid f 52865851249054391579917239894885737879076695190963210092162318336 ∧ (Valid f 3450873383100696669515608889364565776747274115232683966235727118729216 ∧ Valid f 3450926036032654859590977297294483427281108357735978253225768603615232))))
def RootsRLLLLR (f : Nat → Bool) : Prop := (((Valid f 3213876088517980551083924184682325205053850720531324961030144 ∧ Valid f 12396212017532818686464) ∧ (Valid f 40565438187358012314129948213248 ∧ (Valid f 618980054671466235445641728 ∧ Valid f 40564819217338369623992498651648))) ∧ ((Valid f 40565438186767716503771242562048 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152488589753575461093376) ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602488250110548836919329628209807616 ∧ (Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520152193441848396108267776 ∧ Valid f 546812681195752981093125556779405341338292357723303109106442651602508532520151307998132858049790208)))) ∧ (((Valid f 210628801549480553245309353017833260189621811583956902339814621184 ∧ Valid f 210628600682225020871525084497143581064789789556381684556034473984) ∧ (Valid f 13803703321579208033293261896136087691991826264891255570335991844569088 ∧ (Valid f 210627998080458423750171756261358953128813843730259016008721235968 ∧ Valid f 13803492696995870918919866060254944922990708967993702271118548546879488))) ∧ ((Valid f 211450549491863494397464798107376085735979896387701583091291127808 ∧ (Valid f 13803703321378340777760888111867567002312701432869227995118208064421888 ∧ Valid f 6901852074174415902271879331237792100759992631282347935791452803563520)) ∧ (Valid f 105727383852114837123469047878934240643905758585280131461241896960 ∧ (Valid f 6901746761882747345085181413297220716259433982833571286182731154718720 ∧ Valid f 6901852074073982274505692439103531755920430215271334148182560913489920))))
def RootsRLLLL (f : Nat → Bool) : Prop := RootsRLLLLL f ∧ RootsRLLLLR f
def RootsRLLLRL (f : Nat → Bool) : Prop := (((Valid f 6901852073772681391207131762439413863606462227298421086848287256870912 ∧ Valid f 12855504354071922204335696738729300820215402882125299844120576) ∧ (Valid f 2476673436139882650194149376 ∧ (Valid f 162261753351533775822399557599232 ∧ Valid f 842768298939893003949635271100876773868384493307348399230818451456))) ∧ ((Valid f 55213971044290101734988413189265835132924189001093195396809390121025536 ∧ Valid f 269965591435510366291746529800769399196903094151529457627693056) ∧ (Valid f 55214813491201432776194307716144517541465536881145903988650053879201792 ∧ (Valid f 51422017416287688817342786954917203280861611528501199376482304 ∧ Valid f 649047010988873759870698586636288)))) ∧ (((Valid f 9903672020306304386545491968 ∧ Valid f 649037107468559476828499393650688) ∧ (Valid f 649047010988283464060339880992768 ∧ (Valid f 8749002899132047697490008908470485461412677723572849745703082425640136520304301502923260079464513536 ∧ Valid f 8749002899132047697490008908470485461412677723572849745703082425639812001750643076196476923443941376))) ∧ ((Valid f 874375163332423083682057716644951428990085668776143196696608768 ∧ Valid f 220859253142254319699706583571536224148729540358530958512033132946915328) ∧ (Valid f 3370044956278501794395981459002820110381141770553530913402973585408 ∧ (Valid f 220855883148920925869732250197437939844711663608170105724554040183881728 ∧ Valid f 220859253142053452444174209789881072037003222925907647921891329030750208))))
def RootsRLLLRR (f : Nat → Bool) : Prop := (((Valid f 110429627014642060065334607835349649560525648475393505540067389016637440 ∧ Valid f 1685465993039466378514040311038896216068867013303049507524029972480) ∧ (Valid f 110427942017975363150347441148300507408516710100213079146327842635120640 ∧ (Valid f 110429627014541626437568420944522073504662489759081850244996487058554880 ∧ Valid f 110429627008214307888298646734575597766069162011650675956976740269555712))) ∧ ((Valid f 302231454903657293676544 ∧ Valid f 102844034832575377634685573909834406561420991602098741459288064) ∧ (Valid f 3060093480899530098475008 ∧ (Valid f 3024675732278007759372288 ∧ Valid f 39617103571681205369708740608)))) ∧ (((Valid f 39614723498973839068521037824 ∧ Valid f 39614688081225217546181935104) ∧ (Valid f 2596188043953133856241359523938304 ∧ (Valid f 1041295852679825698551191435837073366434387539971249757275291648 ∧ Valid f 1029243817347883271484626720144514646915471017517878811010531328))) ∧ ((Valid f 13481001773923645651109854399248913680884186421186307227966398005248 ∧ (Valid f 1028440348325753776358006111697609377184977775157311595345870848 ∧ Valid f 219347043041352172611477825604568695244280708651351222018637824)) ∧ (Valid f 218543574019222677484857217157663425513787466290784006353977344 ∧ (Valid f 13480179825114007177583914685638681176212996314354987329431141351424 ∧ Valid f 206491538687280250418292501465104705994870943837413060089217024))))
def RootsRLLLR (f : Nat → Bool) : Prop := RootsRLLLRL f ∧ RootsRLLLRR f
def RootsRLLL (f : Nat → Bool) : Prop := RootsRLLLL f ∧ RootsRLLLR f
def RootsRLLRLL (f : Nat → Bool) : Prop := (((Valid f 883437012568213809776696839148373915548747580132862732551241135370010624 ∧ Valid f 13480179021644985048088788065030234270943265821112626762215476690944) ∧ (Valid f 883423532594880234456799505651980778332676073131419321401324764317876224 ∧ (Valid f 441718506805156565739326016424243352515628419719639616577853234907971584 ∧ Valid f 3182875009454140874031104))) ∧ ((Valid f 158459498458805163588671504384 ∧ Valid f 158459356787810677499315093504) ∧ (Valid f 10384593720101414539063304885633024 ∧ (Valid f 3031759282002312227323904 ∧ Valid f 10384752176416998334772752683106304)))) ∧ (((Valid f 1083076241830559445715282450237943594099964817809602370993127424 ∧ Valid f 53920973196667021630799194372565314608543183765492966998992543023104) ∧ (Valid f 3533694130636631024908636466650035557708229062646158328065249187907764224 ∧ (Valid f 1079862365742041465208800016450322515177991848367333508334485504 ∧ Valid f 53920924988525693861090928113702544373665108099403153515207483981824))) ∧ ((Valid f 3533694130588422883580866758383776694937994184570492238251765402848722944 ∧ Valid f 1031654224414271756942541153680087637102325758553849723275444224) ∧ (Valid f 53920921774649605343110421631268756752586186126433711246344825339904 ∧ (Valid f 3533694130585209007492348777877294261150373105648519268809496540190081024 ∧ Valid f 41538375071378158723501671984398336))))
def RootsRLLRLR (f : Nat → Bool) : Prop := (((Valid f 41538377392515732383589687420256256 ∧ Valid f 41538377508572611066594088192049152) ∧ (Valid f 14134776587338266044157033776452053794028592384279858021583203870982537216 ∧ (Valid f 14134777377180453558335934010837261421556834775993073525701538278314868736 ∧ Valid f 14134777416672562934044879022556521802933246895578734300907454998681485312))) ∧ ((Valid f 14134776574174229585587385439390706295158033329550256842695751856241508352 ∧ Valid f 13164036458569648337239753460458804039900572551296307040379469824) ∧ (Valid f 667327052427275304439906304 ∧ (Valid f 10561175960153400470235250688 ∧ Valid f 657656236166168629747908608)))) ∧ (((Valid f 9942206530806520691491340288 ∧ Valid f 166153499511800700636454374833389568) ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269414550879210838163456 ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963791871185465712172494391269571690496 ∧ Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935202269119402974031486386176))) ∧ ((Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947930250509257409358111242715136 ∧ (Valid f 2239744742177804210557442280568444278121645497234649534899989100963874947935197433711272420694140387328 ∧ Valid f 3386448378967042034755640201549380319194999554458632106339628744704)) ∧ (Valid f 3593782154056769528440237137450515045527620445819112644402466521088 ∧ (Valid f 3593781953189513996067166318551606482822824273528463169121553481728 ∧ Valid f 223788820662939554107573875419414191263506535986265831832706613248))))
def RootsRLLRL (f : Nat → Bool) : Prop := RootsRLLRLL f ∧ RootsRLLRLR f
def RootsRLLRRL (f : Nat → Bool) : Prop := (((Valid f 56539106296696918342349541757562825180632133318201027370783007424966033408 ∧ Valid f 3383157570719655155045114705929527160830359398002739169462035939328) ∧ (Valid f 1805118599814990794431250226561220765258988473730086595302071992320 ∧ (Valid f 28269554841572648654695788256244701441829736286335719422345183098201702400 ∧ Valid f 28269553156576082391408567276448479875733590506676850651246514453778268160))) ∧ ((Valid f 28269554736260457419766367745218895130790075290103281659483183268442931200 ∧ Valid f 28269554839927244531002348400981953631903157104015641194398714659405299712) ∧ (Valid f 52656145834278593348959013841835216159602290205185228161517879296 ∧ (Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866115518904106087081836544 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855167484740919886550678154322015944704)))) ∧ (((Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791739866114338312485369674727424 ∧ Valid f 8958978968711216842229769122273777112486581988938598139599956403855499791720059074890338021688700043264) ∧ (Valid f 266571738286035378831959502959702701569319782171538928135240155136 ∧ (Valid f 13743254062746712864081157108104403337377926521710558008960348061696 ∧ Valid f 263281532640415096242787335575634171140655571541768659804960587776))) ∧ ((Valid f 226156424554913923358055046842743134620505939359433537079837362173998268416 ∧ Valid f 113078219045417607675659039550901452966452722083301728472131609601654128640) ∧ (Valid f 6899601010582327999504781915646199712564320401121798307855309209600 ∧ (Valid f 113078219045417205941147974804759815168635596673709383890832659039828049920 ∧ Valid f 113078212305430940887999090885574928904251013555073908806437984462134312960))))
def RootsRLLRRR (f : Nat → Bool) : Prop := (((Valid f 113078219043772103118337833510173731476601331459377278575947524874688266240 ∧ Valid f 113078218940105316007101852854410672975488249645464919041031993483725897728) ∧ (Valid f 210624583337114373395836055367340864638409160820740912646071517184 ∧ (Valid f 159268723179309705992490450944 ∧ Valid f 812407595513996544692977664))) ∧ ((Valid f 2658455992382229896588644925963239424 ∧ Valid f 812398150781030805436104704) ∧ (Valid f 159230046997815003598190280704 ∧ (Valid f 2658456150799869298889651979460542464 ∧ Valid f 159230037553082037858933407744)))) ∧ (((Valid f 2658455992343553715093942531663069184 ∧ Valid f 2658455992343544270360976792406196224) ∧ (Valid f 159113990119131999197418487808 ∧ (Valid f 2658456150683812420206647578688749568 ∧ Valid f 159113980674399033458161614848))) ∧ ((Valid f 2658455992227496836410938130891276288 ∧ (Valid f 657665090603324010364141568 ∧ Valid f 2658455992227487391677972391634403328)) ∧ (Valid f 2658456150645136238711945184388579328 ∧ (Valid f 159075304492904331063861444608 ∧ Valid f 2658456150645126793978979445131706368))))
def RootsRLLRR (f : Nat → Bool) : Prop := RootsRLLRRL f ∧ RootsRLLRRR f
def RootsRLLR (f : Nat → Bool) : Prop := RootsRLLRL f ∧ RootsRLLRR f
def RootsRLL (f : Nat → Bool) : Prop := RootsRLLL f ∧ RootsRLLR f
def RootsRLRLLL (f : Nat → Bool) : Prop := (((Valid f 2658455992188811210183269997334233088 ∧ Valid f 35835915874844867368919076489095108449946327955754392558399825615420669938962518977415882573280345849856) ∧ (Valid f 54196338099931242204416064996708896232111388470507586379249786814464 ∧ (Valid f 276447979506051133062585906593819567162304669832428982628236918784 ∧ Valid f 904625697442977542376610935462409102773306640037416531984703792104387641344))) ∧ ((Valid f 276444765629962615093452804211282563885565913182037378133628289024 ∧ Valid f 54183177277348761074059376327172622110396731627988505305928668545024) ∧ (Valid f 904625751349706840219320876459199523352109183271843490140780115404819267584 ∧ (Valid f 54183174063472672556090243224790085107119992871338113701434059915264 ∧ Valid f 904625697429816719794129805105720433237032518322759689465622718783269371904)))) ∧ (((Valid f 263283943047481484736764134675008442170909070662956304812510019584 ∧ Valid f 904625697429813505918041287136587330854495515046020932815231114288660742144) ∧ (Valid f 54143685167973052129047657066791245698277145967213299389208301928448 ∧ (Valid f 904625751310214730843611931447480262970732771152257829365574198684452651008 ∧ Valid f 54143681954096963611078523964408708695000407210562907784713693298688))) ∧ ((Valid f 904625697390324610418420860094001172855656106203174028690416802062902755328 ∧ Valid f 223791833671772539725044874293632030051323409887750388092143403008) ∧ (Valid f 904625697390321396542332342124868070473119102926435272040025197568294125568 ∧ (Valid f 904625751297053908261130801090791593434458649437600986846493125363334381568 ∧ Valid f 54130521131514482480721835294872434573285750368043826711392575029248))))
def RootsRLRLLR (f : Nat → Bool) : Prop := (((Valid f 904625751297050694385042283121658491051921646160862230196101520868725751808 ∧ Valid f 904625697377160573959851211768179400936844981211778429520944124247175856128) ∧ (Valid f 452312875786749336945546708086413208052046767137350306136467271202950348800 ∧ (Valid f 27203482948572222547901935058771034729061424996735134064217570672640 ∧ Valid f 452312875786747730007502449101846656860778265498980927811271468955646033920))) ∧ ((Valid f 452312848826802669794906913425107111803239933024439027473692770644871086080 ∧ Valid f 452312875780167318716261883923502322092641204641652506551730932295086899200) ∧ (Valid f 452312875760421264028407411417642691901952998581859676164127973934903590912 ∧ (Valid f 842498333348457493583344221469363458553636643282963650584286068736 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540679703324797553667037200384)))) ∧ (((Valid f 143343663499379469475676305956380433799785311823017570233599302461682679755557540039833182325425982930944 ∧ Valid f 143343663499379469475676305956380433799785311823017570233599302461687996667540674867621519095150405484544) ∧ (Valid f 17692465000317607365295900577023223345768241178314634535088492118016 ∧ (Valid f 4215782675856929880046702971878522709959634438775615454263384211456 ∧ Valid f 1809251403602199152635827312180792133401268269618795033042455251537698488320))) ∧ ((Valid f 9269133599142530671442879536277220117315093795437122423596179783680 ∧ (Valid f 1809251403602192724883650276242525928636194263065317519741672042548481228800 ∧ Valid f 1809251403600553648078506106161473127302006277210744872688013593856473825280)) ∧ (Valid f 1809251396862212485848167363536874324729655959306441502918504053443919872000 ∧ (Valid f 1809251401917202485938912325036939653545836710613406082144861393650846793728 ∧ Valid f 3369993333393829974333376885877453834214546573131854602337144274944))))
def RootsRLRLL (f : Nat → Bool) : Prop := RootsRLRLLL f ∧ RootsRLRLLR f
def RootsRLRLRL (f : Nat → Bool) : Prop := (((Valid f 170874411047610146069669740544 ∧ Valid f 170835876537109929764725981184) ∧ (Valid f 42535296035953033354304303865050169344 ∧ (Valid f 170835725421382477936616013824 ∧ Valid f 42535295877535393952003296811552866304))) ∧ ((Valid f 12418086019081470883118710784 ∧ Valid f 42535295877496859441503080506609106944) ∧ (Valid f 12379551508581254578174951424 ∧ (Valid f 42535295877496708325775628678499139584 ∧ Valid f 168398682084766837348518330368)))) ∧ (((Valid f 42535296033515838901961211448842518528 ∧ Valid f 168398530969039385520408363008) ∧ (Valid f 42535296033477304391460995143898759168 ∧ (Valid f 168359996458539169215464603648 ∧ Valid f 42535296033477153275733543315788791808))) ∧ ((Valid f 42535295875059664989159988090401456128 ∧ Valid f 9942357056238162161967300608) ∧ (Valid f 42535295875059513873432536262291488768 ∧ (Valid f 42535295875020979362932319957347729408 ∧ Valid f 58145549037502136705587991034846537444069954548028178051286448472064))))
def RootsRLRLRR (f : Nat → Bool) : Prop := (((Valid f 58132436423060983344939568624173033557233373371598910461750389243904 ∧ Valid f 14474011212796909428989940183336739763044826723235163166035307413368800804864) ∧ (Valid f 58132385001043567057433438986052441504805553265192644789836651167744 ∧ (Valid f 4225707125218273403942778203594231013998946413442834138449957617664 ∧ Valid f 14474011158890180131147230242339949342466024180000736207879231090068369178624))) ∧ ((Valid f 4225655703200857116436648565473638961571126307036568466536219541504 ∧ Valid f 14474011158877067516706076881691526931792520293164155031449963500532309950464) ∧ (Valid f 4212543088759703755788226154800135074734545130607300877000160313344 ∧ (Valid f 14474011158877016094688660594185397293671928240736334925043697828618571874304 ∧ Valid f 57303102126171095499693464156164128902722074495319586210622690295808)))) ∧ (((Valid f 14474011211967575132100052338090635295035922068723864289755983162241101856768 ∧ Valid f 57303050704153679212187334518043536850294254388913320538708952219648) ∧ (Valid f 14474011211954462517658898977442212884362418181887283113326715572705042628608 ∧ (Valid f 57289938089712525851538912107370032963457673212484052949172892991488 ∧ Valid f 14474011211954411095641482689936083246241826129459463006920449900791304552448))) ∧ ((Valid f 14474011158047733219816189036445422463783615638652856155170639249404611002368 ∧ (Valid f 3383208791869815910542121686791230420223246254327976625872461365248 ∧ Valid f 14474011158047681797798772748939292825663023586225036048764373577490872926208)) ∧ (Valid f 14474011158034569183357619388290870414989519699388454872335105987954813698048 ∧ (Valid f 7237005608090059110429878046848086872584847139341474408136874330892135301120 ∧ Valid f 30757796896456691483896436484088654530126669457715543019126060482560))))
def RootsRLRLR (f : Nat → Bool) : Prop := RootsRLRLRL f ∧ RootsRLRLRR f
def RootsRLRL (f : Nat → Bool) : Prop := RootsRLRLL f ∧ RootsRLRLR f
def RootsRLRRLL (f : Nat → Bool) : Prop := (((Valid f 7237005608090033399421169903095022053524551113127564354933741494935266263040 ∧ Valid f 7237005608083477092200593222770810848187799169709273766719107700167236648960) ∧ (Valid f 7237005607668809943755649300147758614183346842453624328579445574603387174912 ∧ (Valid f 13479973333575319897333507543509815336858186292527418409348577099776 ∧ Valid f 200546890827141411848245477376))) ∧ ((Valid f 198225753253481323832809619456 ∧ Valid f 42245308303523409195519967232) ∧ (Valid f 68242570689294722131006151310166259811457144661539028290276432019456 ∧ (Valid f 67452728501780543230771766102538731569065431446034909955869099687936 ∧ Valid f 14375333500827721135021080149968833680342303364158157883696367009792)))) ∧ (((Valid f 53919893334301279589334030174039261347432745170109673637394308399104 ∧ Valid f 680564734039947333212410058855986233344) ∧ (Valid f 680564734010855742289203622387266879488 ∧ (Valid f 168978815362454407532320391168 ∧ Valid f 680564734010236772269560932258407251968))) ∧ ((Valid f 680564734000952221974920580196663820288 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043696563287464288317484302336) ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357547691504354122758099824089680890011058176 ∧ (Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721043695354361644673692604563456 ∧ Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721038744803130322767222182772736))))
def RootsRLRRLR (f : Nat → Bool) : Prop := (((Valid f 9173994463960286046443283581208347763186259956673124494950355357548031786721023889522658898203923393282048 ∧ Valid f 57501334003310884540084320599875334721369213456632631534785468039168) ∧ (Valid f 231584178532132902098174193954439058821824025377397850167614982760680053014528 ∧ (Valid f 57500511251032223939986246389945861882524091754132380784165658820608 ∧ Valid f 231584178531922277514837079583966226041118490349167429642246450577483296145408))) ∧ ((Valid f 54131340669917054568673946988659686723571940069247626013959381843968 ∧ Valid f 231584178528762908764780363983028685210608377379600576780229977239853966819328) ∧ (Valid f 115792089299766795759164727022063837011982190368371601295949615376685376471040 ∧ (Valid f 62450600335593742014837430796043108620934722089208314388428179374080 ∧ Valid f 115792089299766384383025396722014799907017453948949040444699490001375471861760)))) ∧ (((Valid f 115792089299661483467496169836827420621629422854256391033265349285086998036480 ∧ Valid f 115792089298081799092467812036358650206374366369472964602257112616272333373440) ∧ (Valid f 115792089293026809092377067074858584877558185618166000023030755276065406451712 ∧ (Valid f 41551685199581017436959686017417216 ∧ Valid f 14139305789267155944151884064477967424573042215267938481149675016862826496))) ∧ ((Valid f 14191068886868085172557644733445045115466425532559216380313393948541321216 ∧ (Valid f 14193657041748131633977932766893399000011094698423780275271579895125245952 ∧ Valid f 14138443070973807123678466412008281443614831456125078913094436948795195392)) ∧ (Valid f 862718293348820473429344482784628181558923922721754778198308934385664 ∧ (Valid f 692137227725203549027558655787008 ∧ Valid f 692137227724613253217337389088768))))
def RootsRLRRL (f : Nat → Bool) : Prop := RootsRLRRLL f ∧ RootsRLRRLR f
def RootsRLRRRL (f : Nat → Bool) : Prop := (((Valid f 43100120408350095461384053587968 ∧ Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087430630151316516801635413917696) ∧ (Valid f 146783911423364576743092537299333564210980159306769991919205685720763064152762912076492889790018548112818176 ∧ (Valid f 146783911423364576743092537299333564210980159306769991919205685720763064153087113717501259459451329957593088 ∧ Valid f 235522094084428856501743417584646238826436739000629716569143988241563648))) ∧ ((Valid f 235522094084227989246257811852598082458276611589961362251550128978526208 ∧ Valid f 14666210987130815303877998044176013241383769805824267860572202921361408) ∧ (Valid f 221718601390847728926920673912486776814917038970935864515447929635340288 ∧ (Valid f 28387853282429706714379525060980759765266433462398668999679893287007682560 ∧ Valid f 28387853282429606280751782258114735687082353398693334822521096357376163840)))) ∧ (((Valid f 28277425340881057693780592351210524652473906977801266275325607394347581440 ∧ Valid f 28380951536082916150592113689144680034260673612383822073653045257704570880) ∧ (Valid f 28387745442643038111820369776946608981190430172778302297918283367487373312 ∧ (Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287924553844139883883577374408704 ∧ Valid f 587135645693458306972370149197334256843920637227079967676822742883052256612287607641194082826533478076514304))) ∧ ((Valid f 113530384371318449358478259972155163749140296876945094352184312332036341760 ∧ Valid f 113530384371318047623967288760691067436403976622123757643549124613510266880) ∧ (Valid f 452172225501852265147313460713167913968092512734774874514773428991426560 ∧ (Valid f 113088672605123853276082529133074223297970190938555483454767168761395937280 ∧ Valid f 13803492693581127574869511724554050904942782763548076451172942950170624))))
def RootsRLRRRR (f : Nat → Bool) : Prop := (((Valid f 10437835042279240891923854193065984 ∧ Valid f 2658509232895041331442476982095314944) ∧ (Valid f 2668891291310910530240734981347344384 ∧ (Valid f 10435299741088229166086600077082624 ∧ Valid f 2658506697593850319716639727979331584))) ∧ ((Valid f 2658506697593840874983676187712159744 ∧ Valid f 50706024018573909027806441897984) ∧ (Valid f 2668883685407309160864326001128112128 ∧ (Valid f 10427693837486859789677619857850368 ∧ Valid f 2658499091690248950340230747760099328)))) ∧ (((Valid f 2658499091690239505607267207492927488 ∧ Valid f 43100120417204532618826222665728) ∧ (Valid f 2668881150106118149138488747012128768 ∧ (Valid f 2668881150106108704405525206744956928 ∧ Valid f 10425158536286403330876825474695168))) ∧ ((Valid f 2658496556389048493881429953376944128 ∧ (Valid f 3551811213717093889108611235624314223467651954803185180950514028672712704 ∧ Valid f 904643814250693101976590336614512757295484439361368853822969676687908798464)) ∧ (Valid f 18117084160325229942764522976790614106804447686298001613365463549476864 ∧ (Valid f 3550948495426958944723699871692613519470777891386708288618684298815340544 ∧ Valid f 3550948495423745068635930179979843017580215852816014619537182550606741504))))
def RootsRLRRR (f : Nat → Bool) : Prop := RootsRLRRRL f ∧ RootsRLRRRR f
def RootsRLRR (f : Nat → Bool) : Prop := RootsRLRRL f ∧ RootsRLRRR f
def RootsRLR (f : Nat → Bool) : Prop := RootsRLRL f ∧ RootsRLRR f
def RootsRL (f : Nat → Bool) : Prop := RootsRLL f ∧ RootsRLR f
def RootsRRLLLL (f : Nat → Bool) : Prop := (((Valid f 904642951532402967032205425250581056591487565297952376930637846958051426304 ∧ Valid f 904642951532399753156117655558868286089597003259381683261556345209842827264) ∧ (Valid f 17254365870190285557853159045089910109930384269821109281535733692104704 ∧ (Valid f 908174057507076475353863214238067455814413181600634006545935307828382138368 ∧ Valid f 3548360340546912483303411838244259634926108725522144393660498352231415808))) ∧ ((Valid f 3548360340543698607215642146531489133035546686951450724578996604022816768 ∧ Valid f 904640363377522920570785137217132702706942896132087813035679661011467501568) ∧ (Valid f 904640363377519706694697367525419932205052334093517119366598159263258902528 ∧ (Valid f 14666210990143824137565125596736025565261218405257214323349787108179968 ∧ Valid f 908173194788786340409478302874135755110416307537217529653603478098524766208)))) ∧ (((Valid f 908173194788783126533390533182422984608525745498646835984521976350316167168 ∧ Valid f 3547497622253563662830730782599788429038672623534973832247166874165444608) ∧ (Valid f 904639500659229571750312456161488231501055460030100642474266329533401530368 ∧ (Valid f 454095655936473332819710159554137116151114495849134738459155389862306119680 ∧ Valid f 454093930499886635178763675009590703605898443215208871230969631149981171712))) ∧ ((Valid f 1159493386260814716292032140215793965188267453862027888891559419446296576 ∧ Valid f 276285533444959756618740725965030864319914602579598734410605147681980416) ∧ (Valid f 1809858855851376219461327113905791454374051267189172586107644107841119191040 ∧ (Valid f 1809858855851369791709151574522365913370270143112031198769481104344701992960 ∧ Valid f 607461518310665968031969722719521011295997361807474464931485392400547840))))
def RootsRRLLLR (f : Nat → Bool) : Prop := (((Valid f 1809858748011589550858769431815407733140116813213863597419166311101602201600 ∧ Valid f 220855883097298041197912187592864814479084524216769223218767087202729984) ∧ (Valid f 42546491755218523654995844811680907264 ∧ (Valid f 11195890101366837801470711356719104 ∧ Valid f 42536109696802654456197586812428877824))) ∧ ((Valid f 42536107161501605115466235647669305344 ∧ Valid f 42536107161501453999738819003394555904) ∧ (Valid f 811296384297182544444903070367744 ∧ (Valid f 42546332031242894898091256227077029888 ∧ Valid f 11036166125738080896882126752841728)))) ∧ (((Valid f 11036166125586965169465482478092288 ∧ Valid f 42546329495941845557359905062317457408) ∧ (Valid f 11033630824537624438114317718519808 ∧ (Valid f 42535947437525976358561647063065427968 ∧ Valid f 651572408668425639856318466490368))) ∧ ((Valid f 42535944902224775902102879254031106048 ∧ (Valid f 37576681324381331646231689548629392438010920782533117931316655544515344423107306759232780014474132221398614016 ∧ Valid f 14477820918647952819157037111321965399708501095357708558310647714360678416384)) ∧ (Valid f 3809763983479813228080272924794260836707929355918763874250762742266855424 ∧ (Valid f 14474288087236689399318343945664962347305027683952578841692723897273621151744 ∧ Valid f 14477766567395471843467211062619549968133063042874552716516525809482415996928))))
def RootsRRLLL (f : Nat → Bool) : Prop := RootsRRLLLL f ∧ RootsRRLLLR f
def RootsRRLLRL (f : Nat → Bool) : Prop := (((Valid f 3755412730998837538254224222378829261269876872762922080128857864004435968 ∧ Valid f 3755412730947415520849909154974501231020884255631823374824829892666851328) ∧ (Valid f 14477765704677229916664153920963884526291836403689211905714007463537617666048 ∧ (Valid f 14477765704677178494646749605896480198261587411072080807008703435566280081408 ∧ Valid f 14474232873265966496825460755306881473888362992284082189096083646450560401408))) ∧ ((Valid f 14474232873265915074808056440239477145858113999666951090390779618479222816768 ∧ Valid f 14474232010547673148004999298583811704016887360481610279588261272534424485888) ∧ (Valid f 7239021318624697444018062370271429195969058002218360121237266679911048806400 ∧ (Valid f 7238993711639310281762918617558686595245601160075546245586294540513849638912 ∧ Valid f 12990883351743357816345529036046336)))) ∧ (((Valid f 4472331632925973403922872554024883641007987427089252470949513179940519936 ∧ Valid f 4420568535325044175517111885057805950114604109797974571785794248262025216) ∧ (Valid f 57900461736320249360679115898851080594072380711375593909107300216942714945536 ∧ (Valid f 4417117662151648893671284992778726464212076899910336540496298583718363136 ∧ Valid f 3533694129556768659166595001485837031665352387468307571500273395243679744))) ∧ ((Valid f 680578363621130580849274107416400625664 ∧ Valid f 680577714584023263995821104054312894464) ∧ (Valid f 11074195643593812052038149155586048 ∧ (Valid f 680575767472701313435460405118189436928 ∧ Valid f 680575159000413203885347686700650856448))))
def RootsRRLLRR (f : Nat → Bool) : Prop := (((Valid f 601226901190101306339707032778070279008174732520529886901066488712245510769633831397987922989529909076087013376 ∧ Valid f 4637973545043258865347717882058397211341938607692288413021558668666077184) ∧ (Valid f 3768353505347647828130938643411492004333098877198819707071080616467365888 ∧ (Valid f 231587933024645044913842526086507502644493397527940382557849128771394279047168 ∧ Valid f 231587725972255463949207372084910103582213807876545315025537338343208966422528))) ∧ ((Valid f 231587725972254641196928903043831634333729823994671217446252473895667565068288 ∧ Valid f 3547497623073102065593629476896111781133338642580735270122669772980092928) ∧ (Valid f 231587712168762770368079988777340987264270197767705764473412180360550791774208 ∧ (Valid f 115796181972900253604036264120424776871658927510887306762651203779743679774720 ∧ Valid f 115796181972899842227897029599885542247416935569950257973008771555972979097600)))) ∧ (((Valid f 4092735584058180465374892708173136442590241935939617517595943025686609920 ∧ Valid f 115796071544958704955015760945302284557305335689832948930790297350551235461120) ∧ (Valid f 115795740261134059007953964077020895260083618036602284752235649549388493094912 ∧ (Valid f 20769187434139310514121985316880384 ∧ Valid f 7067388259113537318333190002971674063309935587502475832486424805170479104))) ∧ ((Valid f 872305872233851041593123383308976128 ∧ (Valid f 10841515840620720088371676335411560448 ∧ Valid f 11339976339040063540710603983016689664)) ∧ (Valid f 706153006586036671594848249125535744 ∧ (Valid f 706152372770407964037064534171582464 ∧ Valid f 10675362341157277010815617486274166784))))
def RootsRRLLR (f : Nat → Bool) : Prop := RootsRRLLRL f ∧ RootsRRLLRR f
def RootsRRLL (f : Nat → Bool) : Prop := RootsRRLLL f ∧ RootsRRLLR f
def RootsRRLRLL (f : Nat → Bool) : Prop := (((Valid f 41539008703250141699861752383012864 ∧ Valid f 3689176671257266480169925181551213861047786376676292384557913748298990092288) ∧ (Valid f 70673882594426382297974312114026678998214056884990230056131407778402009088 ∧ (Valid f 70673882591135373184098147800149685062278529388599912916673617612796592128 ∧ Valid f 3858793989475991375809921741622534038567224830776351804537587943623081590784))) ∧ ((Valid f 240291200809860268824094707871469862581716983488659332896347812936888090624 ∧ Valid f 3632637780863931518828378018863561164698352281073427958222602198686508253184) ∧ (Valid f 3632637565187649190737902073611750406906421592986238049629289509584323477504 ∧ (Valid f 3632637565184358181624025909297873412970486065489847732489831719418718060544 ∧ Valid f 14134992201091420956427149426373982648779961282125803720819858165920169984)))) ∧ (((Valid f 14134776521518083752075039860686230920913745698545577988049378898129977344 ∧ Valid f 45401443731028532783870659902700519424) ∧ (Valid f 2866150401212425307407636967135903744 ∧ (Valid f 2866147865949910477176502107320090624 ∧ Valid f 42742990274759901494521848775546241024))) ∧ ((Valid f 42742987739497386664290713915730427904 ∧ Valid f 15449310734422192577876353346496079502395519194280412169815324624102667321344) ∧ (Valid f 975300442475961498750453649754573805364952667463963186181446018429054091264 ∧ (Valid f 975299579770832186388549868747330774197229915115203551808195262020314988544 ∧ Valid f 975299579757668149933045211491822798453487805129642283250364101357893320704))))
def RootsRRLRLR (f : Nat → Bool) : Prop := (((Valid f 14544685899973953149950178455460188006920028995468716784555381644356373970944 ∧ Valid f 14544685037268823837588274674452944975752306243119957150182130887947634868224) ∧ (Valid f 14544685037255659801132770017197437000008564133134395881624299727285213200384 ∧ (Valid f 70674745322592758462374977711439278721739716303508166548252282274021638144 ∧ Valid f 70674745309428722006870320455931302977997606317946897990421121611599970304))) ∧ ((Valid f 70673882604299409644966539448688271810274853969187263617170365202860867584 ∧ Valid f 226156424291633194186662080095093570026582552797971684576017497295595503616) ∧ (Valid f 3364618505535370129122973594960265216 ∧ (Valid f 3364608364485310808198434155697012736 ∧ Valid f 3364608364330568303323790418353586176)))) ∧ (((Valid f 706162514120280888226032008761966592 ∧ Valid f 1144920348849566440851870497859342336768935790729887170056078399699729514496) ∧ (Valid f 1144916898029049191404255373830370212098044781334848632563075374064773103616 ∧ (Valid f 1144916897976393045582236744808338309123076341392603558331750731415086432256 ∧ Valid f 58136339270341131375890714681822921983300256368349852283226608028594473009152))) ∧ ((Valid f 58136335819520614126443099557793949858629365358954813745733605002959516598272 ∧ (Valid f 240294651735689809939500770827927070507099251689017811198090580265063677952 ∧ Valid f 904625697166532776746648320380374280106330211191886738304069989182382014464)) ∧ (Valid f 3323110554281496985744480733279289344 ∧ (Valid f 683223230398884935995540367016049246208 ∧ Valid f 683223230398265965976041792066675539968))))
def RootsRRLRL (f : Nat → Bool) : Prop := RootsRRLRLL f ∧ RootsRRLRLR f
def RootsRRLRRL (f : Nat → Bool) : Prop := (((Valid f 683223189834065728692343634309622530048 ∧ Valid f 2658496557008009068935267340588679168) ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780887728225158152175533162496 ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335177780578243215408864700846309376 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254335157498478124573559785822319804416))) ∧ ((Valid f 153914086704665934422965000391185991426092731525255651046673021110334850669914052810859949264761855602337802878976 ∧ Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254252101031151170983173721828303568896) ∧ (Valid f 153914086704665934422965000391185991426092731525255651046673021110334850670254002870781941499257004258004501004288 ∧ (Valid f 232714960596301181401412394791247119612036899889919314402914094207162157891584 ∧ Valid f 232545357081364525503562858727291687933201025473399409132906432114377892036608)))) ∧ (((Valid f 232545343278082456505772398231175799434517461435819254982934420011838066393088 ∧ Valid f 961164803450065658679468071107692171444959209406936797895051647921682382848) ∧ (Valid f 232488817975502241788353307580663750596061886853337179517047638938445150158848 ∧ (Valid f 232488817975291617205065233064575622984162013093568199220122340367846403473408 ∧ Valid f 232488804172009548207274772568459734485478449055988045070150328265306577829888))) ∧ ((Valid f 904639500869850941260377420595643332989384626924861332008270574528766148608 ∧ Valid f 116838069601516658028916641750581495919348978016018797728452679152856895324160) ∧ (Valid f 116838069601411345737272604492537432113399041136134307579990029867557521981440 ∧ (Valid f 116838062699770311238377374244479487864057259117344230505004023816287609159680 ∧ Valid f 1045980364200462605370176670547442287812726902812638635932994970898703319040))))
def RootsRRLRRR (f : Nat → Bool) : Prop := (((Valid f 116724991389370841431847830639187803356069752599053163062070796181929105293312 ∧ Valid f 3618502788666131106986593281521497120425320844767546953216279956729528057856) ∧ (Valid f 53210820465541742750543917959857831936 ∧ (Valid f 53210658208740793615751286931645792256 ∧ Valid f 10675524602900314896192852580685053952))) ∧ ((Valid f 18106703933819656934079932265660327166403674584053120445922661651040557858816 ∧ Valid f 18106648720691380942918090281196773171669418433732503846034613240881255284736) ∧ (Valid f 3632692779997630839482016633157682906214289959399210704194856540085904474112 ∧ (Valid f 14474011154664524427946373126085988481701283379070187812865119826918112231424 ∧ Valid f 723100678744101551715430450113762295808)))) ∧ (((Valid f 723100029716897755176259926000914137088 ∧ Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963881189434078341021064004212994605056) ∧ (Valid f 2462625387274654950767440006258975862817483704404090416746768337765357610718963880864915524682595490142561580875776 ∧ (Valid f 249676692421333039715468766399316678194490858269492109262897987077200637067264 ∧ Valid f 246058410488550005906523371029982773938890649684177951089034702777728513343488))) ∧ ((Valid f 246058410485180012573914178772572732148492669527874266338229925648148566376448 ∧ (Valid f 246058189632666908609266810834718516169555644926591799938677732007511356080128 ∧ Valid f 14474232013917615060166038729530293327830154030797781312132329192460258377728)) ∧ (Valid f 132103731768976784870001501478807016466735282136442154513429920838703151841280 ∧ (Valid f 132103731767291788203696905350101995571536292058290312138027532273913178357760 ∧ Valid f 132103621341035236221373221381174887582067779757649078938251435453594573209600))))
def RootsRRLRR (f : Nat → Bool) : Prop := RootsRRLRRL f ∧ RootsRRLRRR f
def RootsRRLR (f : Nat → Bool) : Prop := RootsRRLRL f ∧ RootsRRLRR f
def RootsRRL (f : Nat → Bool) : Prop := RootsRRLL f ∧ RootsRRLR f
def RootsRRRLLL (f : Nat → Bool) : Prop := (((Valid f 130294480374643719316900523696507935454267675464991999851319793303858511347712 ∧ Valid f 293098725881956619669052606670934607135507543396506510932928187242262126657536) ∧ (Valid f 289706379517582121756252675469508203585118774314505322533334703335780296687616 ∧ (Valid f 289481106516822877754230805038163481474350770117653681116174198545115487666176 ∧ Valid f 289480223106770461895641333286746617558602671712523815517965423982566646480896))) ∧ ((Valid f 231584178474632390847141970017375815707220534065123005005841917230689795702784 ∧ Valid f 853374757887633060059501193692639657984) ∧ (Valid f 725768870292281136260735715905726578688 ∧ (Valid f 725758485857020391634007330100156039168 ∧ Valid f 723110414459167629543456776972253790208)))) ∧ (((Valid f 723100029865450559925093204127014453248 ∧ Valid f 683233574585620153356342565163843452928) ∧ (Valid f 683223189991903083737978992318604115968 ∧ (Valid f 303957767942084569755533002242807243951865364715100231841492401233174550544384 ∧ Valid f 290388382484586578104333277437101629750310288387095478243118465607247230664704))) ∧ ((Valid f 246966349020593004820494158058843664305334044137480266728321871604279807049728 ∧ Valid f 246962815380383341386136271053176208642341650516960804335486773354084442308608) ∧ (Valid f 246962815326463448064389194934615539995973968016101848322610339280805290835968 ∧ (Valid f 246061723377346365378048789327797320199269633729554238666844754191425206222848 ∧ Valid f 246061723323426472056301713209236651552901951228695282653968320118146054750208))))
def RootsRRRLLR (f : Nat → Bool) : Prop := (((Valid f 232492337919848373726849064522091705997714557401549485068470818565497886343168 ∧ Valid f 268223286083901693356861450084948732056274133574427982836023488293134925824000) ∧ (Valid f 268221519236836914978808968522834669901594095513738773633167722131397667717120 ∧ (Valid f 267770973235318426974765227660145225680058087120035490798846712550068049674240 ∧ Valid f 260986280506569431149165365257292418579280548956033113999659744737104389734400))) ∧ ((Valid f 239275263774572644507245805568163435856792426831225508242261447735620677926912 ∧ Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640) ∧ (Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240 ∧ (Valid f 40347654345107946713373737062547060536402579349670515917542441013827688597275969825965533769514469276858050367111299072 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840)))) ∧ (((Valid f 6455624695217271474139797930007529685824264482073058782076648391351619055042102986574113383200344578589757929931868733440 ∧ Valid f 103289995123476343586236766880120474973188231713168940513226374261625904880673647785185814131205513257436126878909899735040) ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ Valid f 108307409926594330452281804068089207165485823256867834967596858617758644836157250899999000238442952269429344178179827024569303040))) ∧ ((Valid f 1732918558825509287236508865089427314647773172109885359481549737884138317378516014399984003815087236310869506850877232393108848640 ∧ (Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240 ∧ Valid f 630432099142311667396464641602297820940561378016953038744041038792379757164829601931436228866360933264957570220556288)) ∧ (Valid f 10086913586276986678343434265636765134159698802928660239051631455811352982324160148670860130038740687058548287894192128 ∧ (Valid f 40347654345107946713373737062547060536460938562646123280035920790272067302834017898237016613790355899198038584449826816 ∧ Valid f 645562469521727147413979793000752968582485733756995384099721707479486353713031172889560146288822660141987844515562520576))))
def RootsRRRLL (f : Nat → Bool) : Prop := RootsRRRLLL f ∧ RootsRRRLLR f
def RootsRRRLRL (f : Nat → Bool) : Prop := (((Valid f 630432099142311667396464641602297821829844623359541419597066203659102889477943084163555760689395178445730405855264768 ∧ Valid f 2521728396569246669585858566409191284473672108341882859658584287062897534509809193511440540923871129204448549389991936) ∧ (Valid f 161390617380431786853494948250188242146555180846858563824826103292981647717186562378733762080619850992936772606307074048 ∧ (Valid f 645562469521727147413979793000752968583375017002337972480574732644353076845344286371792265820645694387168617351197229056 ∧ Valid f 630432099142311667396464641602298063714887356543581011619911047407794878644810251300068416554709867615941698495971328))) ∧ ((Valid f 2521728396569246669585858566409191526358714841525922451681429130811589523676676360647953196789185818374659842030698496 ∧ Valid f 40347654345107946713373737062547060779235264541172751252911790798887482424313998547605648801478704833549022712725241856) ∧ (Valid f 2582249878086908589655919172003011874572539404357439646695592094893587485347142049511162793436614382653266207623398555648 ∧ (Valid f 157608024785577916849116160400575426554765069946397246402746585376436208289408368515417690925744532015369114565476352 ∧ Valid f 10086913586276986678343434265636766105434859366103689806725716523246358094706705442591812787156743273498639368122793984)))) ∧ (((Valid f 40347654345107946713373737062547061507736099125821152847710005857707072415216563192157969270908358485638129664678428672 ∧ Valid f 2582249878086908589655919172003011875301040238942088048290390309952407075338044614155715113906044036305355314575351742464) ∧ (Valid f 157608024785577916849116160400589996571456762914429142367047761768236026340701259561827079518817573797508153629212672 ∧ (Valid f 2521728396569246669585858566409206824876241119142355942443945366022979332630533896246683054811912512245905833047621632 ∧ Valid f 161390617380431786853494948250188257686957749857659036907611464371941729515307287081469004594507892375978229889964703744))) ∧ ((Valid f 2582249878086908589655919172003011889871056930635056080186354611128798875156095907046761523294637109347137453614415478784 ∧ Valid f 10328999512347634358623676688012047512860174309122726618678332680750741741206619490935697583135050603654846969532657958912) ∧ (Valid f 630432099142311667396464641603292467354095401611757911183466336148132460645550065217509188031944969246931114595975168 ∧ (Valid f 10086913586276986678343434265637759780573232826523465111491056753167105685804880611956933089204324723040521832269611008 ∧ Valid f 161390617380431786853494948250189236792079431625110780316412503425470677288354169359787715507962400783737973315047784448))))
def RootsRRRLRR (f : Nat → Bool) : Prop := (((Valid f 10328999512347634358623676688012048491965295990890178362087133719804270688979666373214016294048505112062606712957741039616 ∧ Valid f 630432099142311667396464641618212164446389000876419378627870961351146145169470496740723107338739754157307115861966848) ∧ (Valid f 2521728396569246669585858566425105627090216485858760818689389044754940790201336606088607887573215704916025259396694016 ∧ (Valid f 645562469521727147413979793000768882925991561379854850439605537402045120101035813784369433167295038962880194061203931136 ∧ Valid f 157608024785577916849116160464231829480771647277750714434586241149841274388049350278036454061864078180830784029458432))) ∧ ((Valid f 10086913586276986678343434265700422508360865943435043274757556179019763160805346424354431550292862819664101037586776064 ∧ Valid f 40347654345107946713373737062610717910662105703152506315741845513480477481315204173920588034044478031803591334142410752) ∧ (Valid f 645562469521727147413979793000816625956686900897501767135427632202694763891512359165243717709076782274593397265255104512 ∧ (Valid f 157608024785577916849116161419092443387562000216084630876482254142717083918956967763727289696730312444894865052925952 ∧ Valid f 2521728396569246669585858567427709271692346356444011430953379858397460390208789604448583264989825250893292544471334912)))) ∧ (((Valid f 645562469521727147413979793001771486570593691250440101051869528215687639701043266782729408544711648508857461346278572032 ∧ Valid f 630432099142311667396464706787449063584830588917709175787273848114920145653915390139122639418360242679680645713625088) ∧ (Valid f 10086913586276986678343434330821916376803968013829416376094864265133893370813245936878546540590739996473271363387260928 ∧ (Valid f 161390617380431786853494948315373393388310166812416731581016310937437464973362534684709328959348816057170722846165434368 ∧ Valid f 41315998049390537434494706752113375140517996240028166467319649805804008940866769074094682146861545504566877526161828610048))) ∧ ((Valid f 630432099142311667396481329001015952991294539434526596313068028097012459693720581045189371169766311507203102236213248 ∧ (Valid f 10086913586276986678343450953035483266210431964346233796620658445115985684853051127784613272342146065300793819909849088 ∧ Valid f 40347654345107946713373753749945778668511671724063696837604947779576700005362908877350769756093761277440284116465483776)) ∧ (Valid f 2582249878086908589655919188690410592461815811540330592280285251874276702928190959840907914391229439097157469027138797568 ∧ (Valid f 630432099142311667396731639981787934641575206040718340701498032533226129940198749983606037543881230321658918105776128 ∧ Valid f 2521728396569246669586125564788681397285402691023059780763016115937020774972064859331490817778357181080377061640503296))))
def RootsRRRLR (f : Nat → Bool) : Prop := RootsRRRLRL f ∧ RootsRRRLRR f
def RootsRRRL (f : Nat → Bool) : Prop := RootsRRRLL f ∧ RootsRRRLR f
def RootsRRRRLL (f : Nat → Bool) : Prop := (((Valid f 161390617380431786853495215248567732259366911429539740745930535121855770957648818044553812357474337044812701118557585408 ∧ Valid f 41315998049390537434494707019046569479389052984645289476484564029988427246851055357454526630259671025554519504434220761088) ∧ (Valid f 161390617380431786853496016243706202600647809562679554327973511136051654702437548185156745689871504785018959729340186624 ∧ (Valid f 10576895500643977583230646022149699028760437113679613067365063400975208106387199746088330572011944157249421004156962244395008 ∧ Valid f 169230328010303641331690319950014748587577561025107105695680774266832598003101922744133741077543612520671311890162568237416448))) ∧ ((Valid f 676921312041214565326761276519182907175792357541675082106291049037576245672589036337879054695244951283621362725380507415085056 ∧ Valid f 10830740992659433045228180407902546078940088287873034610318496544452449199062331308212785327049271726542622379429739290968457216) ∧ (Valid f 10576895500643977583230662426530134901349869907446316449525303549745939805480472939367878646659438152568845180505789917298688 ∧ (Valid f 42307582002575910332922597212103144813113294689731814975188445722917417784823417538976960747765771825253223357706911115902976 ∧ Valid f 2707685248164858261307045119200235977401240976401713691130892388269321568049630763906139857240697800330740990242601091798663168)))) ∧ (((Valid f 173291855882550928723650886526440737263041412605968553765095944711239187184997300931404565232788347624681958070875828655495315456 ∧ Valid f 10576895500643977583235124418008692245675589811989636397110624015384961958850781511404954950777804879452221147386916947099648) ∧ (Valid f 42307582002575910332927059203581702157439014594275134922773766188556439938193726111014037051884138552136599324588038145703936 ∧ (Valid f 676921312041214565326765754915041900392707510239985105436036609651985999525052618103195679074010812005824162868610462117789696 ∧ Valid f 43322963970637732180912726106725167221802750417631695123927299690394452403761970159977802022960923268093628433026917353041952768))) ∧ ((Valid f 2644223875160994395825579190068506592998078270101672431363568345075500361224445296108467176728302426953411868046266290143232 ∧ Valid f 169230328010303641331708236814326808629756058377100539691095064754225759752774904444056148207536554208546397298352152582815744) ∧ (Valid f 43322963970637732180912739545193620288628013762285378534592968420267435811659179559912407805712150349059300718291876982684647424 ∧ (Valid f 630432099142383339228214331337035659034254018544347039343084203253048347995186211122506025228410838332690739272613888 ∧ Valid f 2644223875160994396094348559129843098264971343769885744738165804743658305412443988224122201269921740399117167238859144036352))))
def RootsRRRRLR (f : Nat → Bool) : Prop := (((Valid f 42307582002575910333209267041096105487969252321626758901817093521208005779591124737735474827652838831254589888740260642291712 ∧ Valid f 173291855882550928723651173196269730223716268563600448709022573359037477772992068638603323746868234691687959437406862005021704192) ∧ (Valid f 10576895500643977601578633856444908730141042089845195034926900637736741649681692248298410375743323022121607817281379225305088 ∧ (Valid f 169230328010303641350038307784309958288958166001272687663242611503594131546396415246343820881274991385543498703286985218326528 ∧ Valid f 2707685248164858261325393090630150751230032148584112569716293985357312369893831983215070388969781685200293752879376681106669568))) ∧ ((Valid f 173291855882550928723669234497870652036870203778150952643681346308327177986841502150713495764517431509551510833512604244803321856 ∧ Valid f 42307582002575910626490402560826500035202974308381126456177841511101954477535297574338237607467833663208212367697582810464256) ∧ (Valid f 10830740992659433045521748229655649870034767400285450625181646180389404467454136461441426151983621282375896792616078790335922176 ∧ (Valid f 2644223875160995570078952619047698104053917126525638564979869635257558518590731149405269399063082871239864040484444949184512 ∧ Valid f 10830740992659433046402451698195837330493322624081452010447527136230024418969370575766004536401599448674783917010367053972897792)))) ∧ (((Valid f 630432174295674316159127934065676918140060704349288711753408557101242637374644173450098450916526598565504544866828288 ∧ Valid f 10576895500645180037033025131137016051320031067986515858019421784164294792758406024223886046558497971448632393976326083575808) ∧ (Valid f 169230328010304843785492699059002065610137154979414008486335132650021684689473129022269296552090166334870523279981932076597248 ∧ (Valid f 2707685248164859463760847481904842858551211137562253890539386506503739923036908696990995864640596860149620777456071627964940288 ∧ Valid f 403476543451079467133737370625470605364016530129566173879790524459476190940131436660882086450021536161859870620741795840))) ∧ ((Valid f 10576895500951805756639976797370266638036846910280684971604892026483838702001651234542849324937118512677747795844175514042368 ∧ (Valid f 169230328010611469505099650725235316196853970821708177599920602892341228598716374232588259830468786876099638681849781507063808 ∧ Valid f 676921312041522393500170607294403474785068767338276154010530877663084876268203487826333573448170125639049689517067720684732416)) ∧ (Valid f 6769213120412145653267612754255575447842863953554239685474803663609915302259828181249937514902684516839334011136239189035581440 ∧ (Valid f 43322963970638040009086130959104528796195111674729986172501793958405551280505121029700939917335082581726853959675374611608895488 ∧ Valid f 693167423530204022722776955367639771789110051215936995978082945664957420297448626429694941347992796198302919028754336759024713728))))
def RootsRRRRL (f : Nat → Bool) : Prop := RootsRRRRLL f ∧ RootsRRRRLR f
def RootsRRRRRL (f : Nat → Bool) : Prop := (((Valid f 1576080247855779168491161604005744552203189570818617866717931736169828870859888424456570650195396625632265119612272640 ∧ Valid f 25217283965692466695858585664091912835251033133097885867486907778717261933758214791305130403126346010116241913796362240) ∧ (Valid f 42307582007501161107471889615632226561535851435348965443025703731055507314654641354249260794568561512106452024702323430260736 ∧ (Valid f 423075820025759103329225797140973465490178997097139980342175228975619706391239261328121094681417782302458375696014949314723840 ∧ Valid f 26442238751609943958076612321310841593136187318571248771385951810976231649452453833007568417588611393903648481000934332170240))) ∧ ((Valid f 22300745198530623141535718272648361506045952 ∧ Valid f 5708990770823839524233143877797980545547763712) ∧ (Valid f 91343852333181432387730302044767688728764219392 ∧ (Valid f 374144419156711147060143317175368453033018242629632 ∧ Valid f 5986310706507378352962293074805895248528291882074112)))) ∧ (((Valid f 1532495540865888858358347027150309183623242721810972672 ∧ Valid f 1606938044258990275541962092341162602526925360265662480515072) ∧ (Valid f 25711008708143844408671393477458601640430805764250599688241152 ∧ (Valid f 6582018229284824168619876730229402019950286275648153520189734912 ∧ Valid f 26328072917139296674479506920917608079801145102592614080758939648))) ∧ ((Valid f 421249166674228746791672110734681729276818321641481825292143034368 ∧ Valid f 26959946667150639794667015087019630673716372585054836818697154199552) ∧ (Valid f 431359146674410236714672241392314090779461961360877389099154467192832 ∧ (Valid f 1725436586697640946858688965569256363117847845443509556396617868771328 ∧ Valid f 27606985387162255149739023449108101809885565527096152902345885900341248))))
def RootsRRRRRR (f : Nat → Bool) : Prop := (((Valid f 1766847064778384329583297500742918515832676193734153785750136697621839872 ∧ Valid f 452312848583266388373324160190187140053165105595943369152034994591191007232) ∧ (Valid f 7237005577332262213973186563042994240850641689535093906432559913459056115712 ∧ (Valid f 87112285931760246646623899502532662132992 ∧ Valid f 1393796574908163946345982392040522594127872))) ∧ ((Valid f 356811923176489970264571492362373784096735232 ∧ Valid f 1427247692705959881058285969449495136386940928) ∧ (Valid f 22835963083295358096932575511191922182191054848 ∧ (Valid f 1461501637330902918203684832716283019660227510272 ∧ Valid f 23384026197294446691258957323460528314563640164352)))) ∧ (((Valid f 93536104789177786765035829293842113258254560657408 ∧ Valid f 1496577676626844588240573268701473812132072970518528) ∧ (Valid f 95780971304118053647396689196894323976452670113185792 ∧ (Valid f 24519928653854221733733552434404946937971883548975562752 ∧ Valid f 392318858461667547739736838950479151007550136783609004032))) ∧ ((Valid f 100433627766186892221372630771322662657932835016603905032192 ∧ (Valid f 105312291668557186697918027683670432319204580410370456323035758592 ∧ Valid f 1684996666696914987166688442938726917107273286565927301168572137472)) ∧ (Valid f 6901746346790563787434755862277025452471391381774038225586471475085312 ∧ (Valid f 110427941548649020598956093796432407239542262108384611609383543601364992 ∧ Valid f 115792089237316195423570985008687907853610267032561502502920958615344897851392))))
def RootsRRRRR (f : Nat → Bool) : Prop := RootsRRRRRL f ∧ RootsRRRRRR f
def RootsRRRR (f : Nat → Bool) : Prop := RootsRRRRL f ∧ RootsRRRRR f
def RootsRRR (f : Nat → Bool) : Prop := RootsRRRL f ∧ RootsRRRR f
def RootsRR (f : Nat → Bool) : Prop := RootsRRL f ∧ RootsRRR f
def RootsR (f : Nat → Bool) : Prop := RootsRL f ∧ RootsRR f
def Roots (f : Nat → Bool) : Prop := RootsL f ∧ RootsR f
end Cert033556
namespace Cert033556
open Q7.Orbit033556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,30,38,56]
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
  if b then [7,11,13,19,21,25,35,37,41,42,44,47,49,50,52,55,59,61]
  else [3,5,9,10,12,15,17,18,20,23,27,29,33,43,45,51,53,63]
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
end Cert033556
namespace Q7.Orbit033556
open Cert033556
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
end Q7.Orbit033556
namespace Q7.Orbit033556
open Cert033556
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
end Q7.Orbit033556
namespace Q7.Orbit033556
open Cert033556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 30 38 56 = [0,3,3,5,5,6] := by decide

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
end Q7.Orbit033556
namespace Cert033556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 5] (by decide)), ⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 10] (by decide)), ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 19] (by decide)), ⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [5, 0, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [4, 7, 13] (by decide)), ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [4, 7, 13] (by decide)), ⟨(m.upC 5 1 [4, 7, 21] (by decide)), (m.upC 5 1 [4, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 37] (by decide)), ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [7, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 1 [7, 4, 38] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.sepC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)), (m.upC 7 0 [5, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [5, 15, 23] (by decide)), ⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 0 [3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [5, 3, 15] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 23] (by decide)), ⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [3, 15, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 40] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 42] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 27] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 3] (by decide)), ⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 27, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 27] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 15] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), ⟨(m.upC 11 1 [10, 15, 43] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 3] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), ⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.sepC 12 (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 9] (by decide)), ⟨(m.upC 13 0 [12, 15, 5] (by decide)), (m.upC 13 0 [12, 15, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), ⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), ⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 45] (by decide)), ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), ⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 30] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), ⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 20, 0] (by decide)), ⟨(m.upC 16 1 [17, 18, 0] (by decide)), (m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.upC 16 1 [18, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 24, 0] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)), ⟨(m.upC 17 0 [16, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), ⟨(m.upC 19 0 [18, 23, 27] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 0 [17, 27, 51] (by decide)), ⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), ⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 3, 51] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 51] (by decide)), ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 52] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 23, 29] (by decide)), ⟨(m.upC 21 0 [20, 23, 5] (by decide)), (m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [20, 29, 5] (by decide)), (m.upC 21 0 [20, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 5] (by decide)), ⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 53] (by decide)), ⟨(m.upC 21 1 [23, 29, 5] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [23, 20, 30] (by decide)), (m.upC 22 0 [23, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 18, 30] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 7] (by decide)), ⟨(m.upC 23 0 [21, 19, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 55] (by decide)), ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [27, 29, 17] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 9] (by decide)), ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)), (m.upC 25 1 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), ⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 10] (by decide)), ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 30, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 19, 59] (by decide)), ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 28 0 [29, 30, 20] (by decide)), (m.upC 28 0 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), ⟨(m.upC 28 1 [29, 30, 24] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)), (m.upC 28 1 [30, 24, 20] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 12] (by decide)), ⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), ⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [21, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), ⟨(m.pinC 30 0 (by decide)), (m.pinC 30 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 28] (by decide)), ⟨(m.upC 30 0 [31, 26] (by decide)), (m.upC 30 0 [31, 22] (by decide))⟩⟩, ⟨(m.upC 30 0 [28, 26] (by decide)), ⟨(m.upC 30 0 [26, 22] (by decide)), (m.upC 30 0 [26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨(m.upC 30 0 [22, 14] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 28] (by decide)), ⟨(m.upC 30 1 [31, 26] (by decide)), (m.upC 30 1 [31, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14] (by decide)), (m.upC 30 1 [28, 26] (by decide))⟩, ⟨(m.upC 30 1 [28, 22] (by decide)), ⟨(m.upC 30 1 [28, 14] (by decide)), (m.upC 30 1 [28, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 22] (by decide)), (m.upC 30 1 [26, 14] (by decide))⟩, ⟨(m.upC 30 1 [26, 62] (by decide)), ⟨(m.upC 30 1 [22, 14] (by decide)), (m.upC 30 1 [22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [14, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.sepC 31 (by decide)), ⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 23] (by decide)), ⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 23] (by decide)), ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)), ⟨(m.upC 31 1 [30, 23, 63] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨(m.upC 32 1 [33, 34, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [32, 37, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), ⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [35, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 51] (by decide)), ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [39, 43, 3] (by decide)), ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.sepC 36 (by decide))⟩, ⟨(m.upC 36 0 [37, 38, 44] (by decide)), ⟨(m.upC 36 0 [38, 44, 52] (by decide)), (m.upC 36 1 [37, 38, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 38, 52] (by decide)), (m.upC 36 1 [37, 38, 4] (by decide))⟩, ⟨(m.upC 36 1 [38, 44, 52] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [33, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.upC 37 0 [45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [33, 45, 53] (by decide))⟩, ⟨(m.upC 37 1 [33, 45, 5] (by decide)), ⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 38 0 (by decide)), (m.pinC 38 1 (by decide))⟩, ⟨(m.upC 38 0 [39, 36] (by decide)), ⟨(m.upC 38 0 [39, 34] (by decide)), (m.upC 38 0 [39, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 46] (by decide)), (m.upC 38 0 [34, 46] (by decide))⟩, ⟨(m.upC 38 0 [46, 54] (by decide)), ⟨(m.upC 38 1 [39, 36] (by decide)), (m.upC 38 1 [39, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [39, 46] (by decide)), ⟨(m.upC 38 1 [39, 6] (by decide)), (m.upC 38 1 [36, 34] (by decide))⟩⟩, ⟨(m.upC 38 1 [36, 6] (by decide)), ⟨(m.upC 38 1 [34, 46] (by decide)), (m.upC 38 1 [34, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 38 1 [46, 54] (by decide)), (m.upC 38 1 [46, 6] (by decide))⟩, ⟨(m.upC 38 1 [54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54, 6] (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [38, 37, 47] (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 37, 47] (by decide))⟩, ⟨(m.upC 39 1 [38, 37, 55] (by decide)), ⟨(m.upC 39 1 [38, 37, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 35, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [42, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 42, 56] (by decide)), ⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 9] (by decide)), ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.upC 41 0 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 35] (by decide)), ⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [47, 35, 59] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 12] (by decide)), ⟨(m.upC 44 1 [45, 40, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))⟩⟩, ⟨(m.lowC 44 1 [45, 40, 36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 61] (by decide)), ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 37, 13] (by decide)), ⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 61] (by decide)), ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), ⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 37, 61] (by decide)), ⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [44, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [44, 42, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 63, 15] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 63] (by decide)), ⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 48 0 [49, 50, 56] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)), (m.upC 49 1 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.lowC 50 0 [51, 48, 54, 58, 34] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 59] (by decide)), ⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), ⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 35] (by decide)), ⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 49, 55] (by decide)), (m.upC 51 1 [50, 49, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 49, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 54, 20] (by decide)), (m.upC 52 1 [53, 48, 20] (by decide))⟩, ⟨(m.lowC 52 1 [53, 54, 48, 60, 36] (by decide)), ⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 61] (by decide)), ⟨(m.upC 53 0 [52, 55, 37] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [52, 61, 37] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 37, 21] (by decide)), ⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 37, 21] (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩⟩, ⟨(m.upC 53 1 [52, 55, 37] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 52, 38] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 51, 23] (by decide)), ⟨(m.upC 55 0 [53, 63, 23] (by decide)), (m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 23] (by decide)), ⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.pinC 56 0 (by decide)), (m.pinC 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 58] (by decide)), ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 48] (by decide)), ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), ⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 40] (by decide)), ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 49] (by decide)), ⟨(m.upC 57 0 [56, 59, 41] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), ⟨(m.upC 57 1 [56, 59, 41] (by decide)), (m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)), (m.upC 57 1 [56, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 25] (by decide)), ⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), ⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 50, 42] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 42] (by decide)), ⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), ⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), ⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 52] (by decide)), ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 52, 44] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 55] (by decide)), ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.conC 10 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨(m.bitC 3 1 (by decide)), ⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩, ⟨(m.bitC 5 2 (by decide)), ⟨(m.bitC 5 3 (by decide)), (m.bitC 9 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩, ⟨(m.bitC 9 3 (by decide)), ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩, ⟨(m.bitC 12 0 (by decide)), ⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩, ⟨(m.bitC 15 0 (by decide)), ⟨(m.bitC 15 1 (by decide)), (m.bitC 15 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨(m.bitC 15 4 (by decide)), (m.bitC 17 0 (by decide))⟩, ⟨(m.bitC 17 1 (by decide)), ⟨(m.bitC 17 3 (by decide)), (m.bitC 18 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 (by decide)), (m.bitC 18 2 (by decide))⟩, ⟨(m.bitC 18 3 (by decide)), ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 3 (by decide)), (m.bitC 23 0 (by decide))⟩, ⟨(m.bitC 23 1 (by decide)), ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 1 (by decide)), (m.bitC 27 2 (by decide))⟩⟩, ⟨(m.bitC 27 3 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 29 2 (by decide)), (m.bitC 29 4 (by decide))⟩, ⟨(m.bitC 30 2 (by decide)), ⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩, ⟨(m.bitC 37 0 (by decide)), ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 4 (by decide)), (m.bitC 41 0 (by decide))⟩, ⟨(m.bitC 41 1 (by decide)), ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩, ⟨(m.bitC 42 3 (by decide)), ⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨(m.bitC 44 1 (by decide)), (m.bitC 44 4 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 4 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 3 (by decide)), ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 (by decide)), (m.bitC 55 0 (by decide))⟩, ⟨(m.bitC 55 1 (by decide)), ⟨(m.bitC 55 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), ⟨(m.bitC 59 1 (by decide)), (m.bitC 59 2 (by decide))⟩⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.conC 6 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [7] [] 0 0 (by decide)), (m.poolC true [11] [] 0 0 (by decide))⟩, ⟨(m.poolC true [13] [] 0 0 (by decide)), ⟨(m.poolC true [19] [] 0 0 (by decide)), (m.poolC true [21] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC true [25] [] 0 0 (by decide)), (m.poolC true [35] [] 0 0 (by decide))⟩, ⟨(m.poolC true [37] [] 0 0 (by decide)), ⟨(m.poolC true [41] [] 0 0 (by decide)), (m.poolC true [42] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC true [44] [] 0 0 (by decide)), (m.poolC true [47] [] 0 0 (by decide))⟩, ⟨(m.poolC true [49] [] 0 0 (by decide)), ⟨(m.poolC true [50] [] 0 0 (by decide)), (m.poolC true [52] [] 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨(m.poolC true [55] [] 0 0 (by decide)), (m.poolC true [59] [] 0 0 (by decide))⟩, ⟨(m.poolC true [61] [] 0 0 (by decide)), ⟨(m.poolC false [3] [] 0 0 (by decide)), (m.poolC false [5] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [9] [] 0 0 (by decide)), (m.poolC false [10] [] 0 0 (by decide))⟩, ⟨(m.poolC false [12] [] 0 0 (by decide)), ⟨(m.poolC false [15] [] 0 0 (by decide)), (m.poolC false [17] [] 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.poolC false [18] [] 0 0 (by decide)), (m.poolC false [20] [] 0 0 (by decide))⟩, ⟨(m.poolC false [23] [] 0 0 (by decide)), ⟨(m.poolC false [27] [] 0 0 (by decide)), (m.poolC false [29] [] 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.poolC false [33] [] 0 0 (by decide)), ⟨(m.poolC false [43] [] 0 0 (by decide)), (m.poolC false [45] [] 0 0 (by decide))⟩⟩, ⟨(m.poolC false [51] [] 0 0 (by decide)), ⟨(m.poolC false [53] [] 0 0 (by decide)), (m.poolC false [63] [] 0 0 (by decide))⟩⟩⟩⟩⟩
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
end Cert033556
namespace Q7.Orbit033556
open Cert033556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 30, 38, 56]) :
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
theorem finishSet (cert : ∀ f, Cert033556.Roots f → False) (p : Path) (a b c d e : Nat)
    (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (he : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,30,38,56]) : False := by
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet p a b c d e len ord sh hb hc hd he).2
  exact cert (assign p) (linkRoots (h.model cut))
end Q7.Orbit033556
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
namespace Packed033556
open Replay
def leaf (v : Nat) : Store := .tip (readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468))) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7379454317793767399558) (leaf 7379454317793767399556)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 23640372502531)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 94017707663491) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559947) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720907) (.fork (leaf 95117487743115) (leaf 95118293049483)))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046280383705464964) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 7527046286980976582788) (.fork (leaf 113809185431691) (leaf 113809185431687))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143082815497) (leaf 26939175837705)) (.fork (leaf 26940249612301) (.fork (leaf 26940249612297) (leaf 44532435656713)))) (.fork (.fork (leaf 97317584773263) (leaf 88520417976457)) (.fork (leaf 97316510998665) (.fork (leaf 97317584773261) (leaf 97317584773257))))) (.fork (.fork (.fork (leaf 114909770817673) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46731190509587) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 83418980840616371656237060) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (leaf 117110136283283) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942)) (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622))) (.fork (leaf 7896026205551489900690) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 31338296188951) (.fork (leaf 48930482233367) (leaf 31337759301641))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846103)) (.fork (leaf 18143619751945) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (leaf 31337759285257) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 31338296188937) (leaf 48930482233353)))))) (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (leaf 88520954929289)) (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 101715094462601))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 88520954912905) (.fork (leaf 101715631349909) (leaf 119307817394325)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (leaf 101715631349897) (.fork (leaf 119307817394313) (leaf 119309428072601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826))))) (.fork (.fork (.fork (leaf 85232590957989897477251090) (leaf 85232590957989897477251082)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 85232590957989897410068490) (leaf 120409073868939)))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263826) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 33537319477275)))) (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 18143888187405) (.fork (leaf 33537319477269) (leaf 51129505521685)))) (.fork (.fork (leaf 33537319477261) (.fork (leaf 51129505521677) (leaf 51131384602653))) (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569869) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 88521223348365) (leaf 103914654638229)) (.fork (leaf 121506840682645) (.fork (leaf 103914654638221) (leaf 121506840682637)))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (.fork (leaf 121508719730837) (leaf 121508719730829)))))) (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 34636831121431) (.fork (leaf 34636696870935) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014166282391) (leaf 122608365609119)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 105014031999119)))) (.fork (.fork (leaf 122608365592727) (.fork (leaf 1318945) (leaf 53328528793625))) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 87045020344130017658339344) (.fork (leaf 87046200935750735069642768) (leaf 87046201075363972919820312)))) (.fork (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972919787536)) (.fork (leaf 87046201075363972785569808) (.fork (leaf 88521357631633) (leaf 123705863954589))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 106113677893777)))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 7084274890716363292816)))))) (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671624741008) (.fork (leaf 8265006124671490523280) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (.fork (leaf 98417767637123) (leaf 1351717)))) (.fork (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 29140078370853))) (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 125906229502117) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (.fork (leaf 8412526040113757855876) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322024707362447522) (leaf 8486285992611741450374)))))) (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31339370061863) (leaf 26940786663433))))) (.fork (.fork (.fork (leaf 57727649128487) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 31339370061861)))) (.fork (.fork (leaf 26940786647049) (.fork (leaf 57727649128485) (leaf 31338833158153))) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 31339370061833)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57728186064937) (leaf 57727649128457)) (.fork (leaf 57728185999369) (.fork (leaf 97318121824421) (leaf 101716168335525)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128104984289447))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 101716705222821) (leaf 97318121808009)))) (.fork (.fork (leaf 128104984289445) (leaf 101716168319113)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 101716705222793)))))) (.fork (.fork (.fork (.fork (leaf 128105521225897) (leaf 128104984289417)) (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 90067113590792198824411146))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913991695816810658) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695816810634) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (leaf 33538393350187) (.fork (leaf 26941055131661) (leaf 59926672416811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179)))) (.fork (.fork (leaf 59926403964941) (leaf 33538393350181)) (.fork (leaf 26941055082509) (.fork (leaf 59926672416805) (leaf 33538393350157))))) (.fork (.fork (.fork (leaf 59927477755949) (leaf 33538124849165)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 97318390292645)))) (.fork (.fork (leaf 103915728511147) (leaf 97318390292621)) (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 103915728511141) (leaf 97318390243469)) (.fork (leaf 130304007577765) (.fork (leaf 103915728511117) (leaf 130304812916909)))) (.fork (.fork (leaf 130304007577741) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (.fork (leaf 34637904994347) (leaf 34637904994343)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 105015240155307) (leaf 105015240155303))) (.fork (leaf 131404458762415) (.fork (leaf 105015105904807) (leaf 131404458746023))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695639569)))) (.fork (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 91882494649641645356941328))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030833297) (leaf 106114751733905)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)))))) (.fork (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827497287824) (.fork (leaf 8855301943827363070096) (leaf 133603213615283)))) (.fork (.fork (leaf 1482805) (leaf 33538930286629)) (.fork (leaf 33538930286613) (.fork (leaf 31339638464533) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 134702591025301) (leaf 103915996881045)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638441930791)) (.fork (leaf 34638441930775) (.fork (leaf 34638307581975) (leaf 105015777091751)))) (.fork (.fork (leaf 105015777091735) (leaf 135802505339063)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 105015642742935))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 1515577)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)))))) (.fork (.fork (.fork (.fork (leaf 94300641436780481776877608) (leaf 94300641436780481776877592)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 7084382990303170461848)))) (.fork (.fork (leaf 9150449853405433594024) (.fork (leaf 9150449853405433594008) (leaf 9150418326558640242840))) (.fork (leaf 9150449853405433495704) (.fork (leaf 9150449853405299277976) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638710399019) (leaf 34638710399003)) (.fork (leaf 34638576050203) (.fork (leaf 105016045559987) (leaf 105016045559979)))) (.fork (.fork (leaf 105016045559963) (leaf 105015911276715)) (.fork (leaf 105015911276699) (.fork (leaf 105015911211163) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 1548349) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373)))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)) (.fork (leaf 95509714830349899919687708) (.fork (leaf 95509714830349899919622172) (leaf 103916399665309)))))) (.fork (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021021) (.fork (leaf 106115557138589) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964))))) (.fork (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)) (.fork (leaf 9298023808193998979228) (.fork (leaf 62) (leaf 190)))) (.fork (.fork (leaf 4362592315) (.fork (leaf 4362592311) (leaf 4362592303))) (.fork (leaf 4228341815) (.fork (leaf 4228309039) (leaf 4228309023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4228243487) (leaf 787367948510286715755654660126)) (.fork (leaf 12953575611) (.fork (leaf 12953575607) (leaf 12953575599)))) (.fork (.fork (leaf 12953575583) (leaf 12819325111)) (.fork (leaf 12819325103) (.fork (leaf 12819325087) (leaf 17114325179))))) (.fork (.fork (.fork (leaf 12819292335) (leaf 12819292319)) (.fork (leaf 17114325175) (.fork (leaf 12819226783) (leaf 17114325167)))) (.fork (.fork (leaf 17114325151) (leaf 76773873955543052686049438)) (.fork (leaf 1581121) (.fork (leaf 35738356260921) (leaf 35738356260913)))))) (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 70922862583869)) (.fork (leaf 35738356228145) (.fork (leaf 35738356228129) (leaf 70922862583865)))) (.fork (.fork (leaf 35738356162593) (leaf 70922862583857)) (.fork (leaf 70922862583841) (.fork (leaf 106115691421881) (leaf 106115691421873))))) (.fork (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 106115691389105) (.fork (leaf 106115691389089) (leaf 141300197744825)))) (.fork (.fork (leaf 106115691323553) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (leaf 109414629007491) (.fork (leaf 1613893) (leaf 46734412128323))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55531042086981)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (.fork (leaf 8412670172896167501956) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 56630687948871)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023109831)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 119310502125705)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (leaf 119311039013001) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (leaf 7969930299079227113608) (.fork (leaf 8560226109437932765320) (leaf 8560262142083443769480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 1663051)) (.fork (leaf 50033081294923) (.fork (leaf 58829979639883) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 113813212455051)) (.fork (leaf 129207314800843) (.fork (leaf 1679437) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 114912724033677) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 130306960629901)))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548)) (.fork (leaf 8707800064226900869260) (.fork (leaf 8707854109071898132620) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 78) (leaf 206)) (.fork (leaf 5436465227) (.fork (leaf 5436465223) (leaf 6376005711))))) (.fork (.fork (.fork (leaf 6375989323) (leaf 6375989319)) (.fork (leaf 7449862223) (.fork (leaf 14027448523) (leaf 14027448519)))) (.fork (.fork (leaf 14966989007) (.fork (leaf 14027448463) (leaf 13893198023))) (.fork (leaf 13893197967) (.fork (leaf 14966972615) (leaf 13893165199)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16040845519) (leaf 14966972559)) (.fork (leaf 16040714383) (.fork (leaf 71939277558301698440085646) (leaf 44535523156041)))) (.fork (.fork (leaf 53331750412365) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63228026216531)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133605361377491)))) (.fork (.fork (leaf 133605092909203) (leaf 1744981)) (.fork (leaf 48933972369429) (.fork (leaf 51133264076821) (leaf 48933972254741))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))) (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 119311307415701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 119311441748119) (.fork (leaf 122610110881943) (leaf 119311441649815)))) (.fork (.fork (leaf 135804250415255) (leaf 9076798002144061571270)) (.fork (leaf 8191327264458147414166) (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)))))) (.fork (.fork (.fork (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 104576584825608357357961290))))) (.fork (.fork (.fork (leaf 104575551798932480008470554) (leaf 104576584825608357357895706)) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 9224371956933029675210)))) (.fork (.fork (leaf 8191345281055680184474) (.fork (leaf 9224371956933029675162) (leaf 9224371956933029609626))) (.fork (leaf 9224362949183415074970) (.fork (leaf 9224371956382669815962) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909)))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605901)) (.fork (leaf 51133398229021) (.fork (leaf 68725718605853) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005)))))) (.fork (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766861)) (.fork (leaf 121510733389981) (.fork (leaf 139103053766813) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 53332690034767)))) (.fork (.fork (leaf 53332690001999) (leaf 52232909938767)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 122610245099727))))) (.fork (.fork (.fork (leaf 1843297) (leaf 70925010329633)) (.fork (leaf 70925010313305) (.fork (leaf 53332555800609) (leaf 70925010313249)))) (.fork (.fork (leaf 70925010280481) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474209)))) (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (leaf 1876069) (.fork (leaf 59930430971973) (leaf 59930430971941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076773038304034852) (leaf 130307766132933)))) (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 108203214782563847118798918) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 9076870068535266394310) (leaf 9076870068535266394278)) (.fork (leaf 8781695141208057757862) (.fork (leaf 9076843046387410583718) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 128108608659625) (.fork (leaf 132506789404873) (leaf 132506789404841)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 9150666052578913616040)))) (.fork (.fork (leaf 131407546245291) (leaf 130307900334251)) (.fork (leaf 9224444023324234498250) (.fork (leaf 9224444023324234498218) (leaf 8781713157805590528170)))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234301610) (leaf 1941613)) (.fork (leaf 68727060930667) (.fork (leaf 62129722712141) (leaf 68726792478821)))) (.fork (.fork (leaf 68726792478797) (leaf 68726792478765)) (.fork (leaf 59930564993069) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 139104396091627))) (.fork (leaf 132507057873101) (.fork (leaf 139104127639781) (leaf 139104396091621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007367613317292) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 132507191861423) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (leaf 70926084202545)) (.fork (leaf 62129722695729) (.fork (leaf 70926084186161) (leaf 70926084153393)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 132507192107185)) (.fork (leaf 132507057856689) (.fork (leaf 141303419347121) (leaf 141303419314385)))) (.fork (.fork (leaf 141303419314353) (leaf 132506789224625)) (.fork (leaf 141303419117745) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 8255332435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 16846332147)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309182643) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 65428660215895) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (.fork (leaf 135805995376855) (leaf 2039929))) (.fork (leaf 66528440295481) (.fork (leaf 70926621024345) (leaf 70926621024313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956299993) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 136905641107641)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201)))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 67627683504219)))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 138005018665179) (.fork (leaf 2072701) (leaf 70926889492541))))) (.fork (.fork (.fork (leaf 70926889361469) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 141304224768221) (leaf 141304224653533)))) (.fork (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 139104127525053))) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 141304358985919)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 2105473) (leaf 70927023808625)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926620958785) (.fork (leaf 141304359002353) (leaf 141304358969585)))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3318163)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3383707) (leaf 3178761))) (.fork (leaf 3211529) (.fork (leaf 3227913) (leaf 3260681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (.fork (leaf 3260685) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3277077) (.fork (leaf 3162391) (leaf 3211543))))) (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3162395) (.fork (leaf 3195163) (leaf 3244315)))) (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3178785) (.fork (leaf 3211553) (leaf 3244321)))))) (.fork (.fork (.fork (.fork (leaf 3293473) (leaf 3178789)) (.fork (leaf 3195173) (.fork (leaf 3260709) (leaf 3162407)))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3260711) (.fork (leaf 3162411) (leaf 3195179))))) (.fork (.fork (.fork (leaf 3260715) (leaf 3178801)) (.fork (leaf 3211569) (.fork (leaf 3244337) (leaf 3309873)))) (.fork (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3227961))) (.fork (leaf 3277113) (.fork (leaf 3178813) (leaf 3195197)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3244349) (leaf 3309885)) (.fork (leaf 3244351) (.fork (leaf 3375433) (leaf 3408201)))) (.fork (.fork (leaf 3424585) (leaf 3457353)) (.fork (leaf 3375437) (.fork (leaf 3391821) (leaf 3440973))))) (.fork (.fork (.fork (leaf 3490125) (leaf 3375445)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3473749)))) (.fork (.fork (leaf 3359063) (leaf 3408215)) (.fork (leaf 3473751) (.fork (leaf 3178841) (leaf 3359067)))))) (.fork (.fork (.fork (.fork (leaf 3391835) (leaf 3490139)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3490145) (leaf 3391845)) (.fork (leaf 3457381) (.fork (leaf 3359079) (leaf 3457383))))) (.fork (.fork (.fork (leaf 3178861) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3383707)))) (.fork (.fork (leaf 1179664) (leaf 1245208)) (.fork (leaf 1277980) (.fork (leaf 1376296) (leaf 1409068))))) (.fork (.fork (.fork (leaf 1474612) (leaf 1638472)) (.fork (leaf 1671244) (.fork (leaf 1736788) (leaf 1753174)))) (.fork (.fork (leaf 1785946) (leaf 1835104)) (.fork (leaf 1867876) (.fork (leaf 1884262) (leaf 1917034)))))) (.fork (.fork (.fork (.fork (leaf 1966192) (leaf 2031736)) (.fork (leaf 2064508) (.fork (leaf 1114120) (leaf 1146892)))) (.fork (.fork (leaf 1212436) (leaf 1228822)) (.fork (leaf 1261594) (.fork (leaf 1310752) (leaf 1343524))))) (.fork (.fork (.fork (leaf 1359910) (leaf 1392682)) (.fork (leaf 1441840) (.fork (leaf 1507384) (leaf 1540156)))) (.fork (.fork (leaf 1605700) (.fork (leaf 1769560) (leaf 1802332))) (.fork (leaf 1900648) (.fork (leaf 1933420) (leaf 2097280))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem exactSeed (f : Nat → Bool) : Claims f s0 ↔ Cert033556.Roots f := Iff.rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem start {f : Nat → Bool} (c : Cert033556.Roots f) : Good f s0 := init ((exactSeed f).mpr c)
def a0 : List Nat := [1879214080,2952955905,9395406850,2953021443,5100505092,9395472389,36243146758,37316888583,39464372232,37316954121,39464437770,43759405067,52349339660,39464568845,43759536142,43759798287,52349732880,52350257169,28589718407186,46181904451603,81366276540436,151735020718101,46182978193430,81367350282263,151736094459928,81369497765913,151738241943578,151742536910875,310099059050524,327691245094941,362875617183774,433244361361439,327692318836768,362876690925601,362878838409250,433247582586915,50579951028260,85764323117093,85768081213478,332089291671591,367273663760424,437642407938089,332090902284330,367277421856811,437646166034476,59377117923373,94561490012206,94565248108591,340886458566704,376070830655537,340886995437618,50583172646963,59379265669172,59379802540085,332092513290294,340888606312503,464033908623416,340889143183417,393665701316666,464034445494331,464035519236156,85771840227389,94567933249598,94568470120511,367281180870720,376077273892929,376077810763842,499223113074755,17450240068,17450108997,15839496262,14765492295,14764968008,12617484361,51814172746,51814041675,51813779532,51813255245,50203428942,50203166799,50202642512,68457171025,49129424978,49128900691,46981417044,307095495732091419955759189,142952888043606,142952887257175,142951814039640,142951813515353,283691450140762,142949666031707,283691449878620,283691449354333,424462228686942,424462228424799,424462227900512,565200790915169,424461154682978,424461154158691,565200790784100,424459006675045,565200790521958,565200789997671,21745600616,25504024681,25503697002,56109664363,56109533292,59867957357,54497085550,59867629679,53423343728,59865794673,64160761970,213327001585779,213327001454708,459650896267381,494836342229110,459650894432375,494836342098040,530020714186873,459649820690554,494836340263035,530020712351868,213330760140925,213330760009854,208931639756927,494840100784256,494840100653185,490440980400258,248519427590275,530028768364676,530028768233605,530028766398598,31947655303,31947065480,31946541193,33020283018,67385329803,65773602956,67385395341,66309425294,67384215695,67383167120,56645748881,274910391470226,266113224181907,266113223657620,274909316679829,556419732113558,547622564825239,547622564300952,547622563252377,556418657847450,556418657323163,556418656274588,538822175262877,538817880295582,266113761118367,266113760594080,266113759545505,261711419115682,547623101761699,547623101237412,560817241295013,543220759759014,274910927489191,270508586010792,556420268132521,552017926654122,565217435945131,565217435814060,565217435551917,565217435027630,36307191799637357660348,2476173882671779535910869469373,37931100006169802606798,297428516880006673366550742,32765381124220571683032,3693270590666705113,4219210385158174531934533093618,2505859052777657095877707860218,425560779717879937260062972,2436559801414575300723966413053,11463895314386833014762952063891791780754786571,2377126584660870721916435204373,303476392154815392549308694,37339579102378276292890,35568493493115262372130,12444736035362177051131403071187728049929619765,2456343869352380624130215545188,32470161152635783121259,25975898278440523270510,170826244345883414785159336016453339508,10839360103991512551949996985421406836252510623,31584104815608620845474,43392575034479554272422928598224162677559217488148380877359608,769330818976264961912378713862677395305114701216385535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 2048 (Replay.Compact.unpack 512 2048 49801348243149552635433037730569825427703556294284399506594163862207162351072709810707802029781088875163317656393252281017513822093196696355528695061045108338145714940793914216456057222987465786108123457695127468396989522768737032080737203873061263750116200452443560390538447328106047522925776846669288082960134354672068652770709908733366966742320315719256250626617696176099098979124314929548038538025086725205428966027126901235029679614128008456000371561566557037336252835003427744057812281462315917754326842744234219695196294813328447395825463912589194168310864874202143937779723621036108719305486137072258167699047204503165861528569188495259636100382727244686219130055915747055071157713479004383440125799220690805645376516495633053740515076000859842262392215942498840478006077494804739410679298647760522570450175357841360644435708154157020576491887115871564173446835786204567856036390636641388657619023556561644876196186447796678236030410366316929321887210643144513908889373140874002244200913037195861737438046864769688896451467807432994677002453960180633141494085687512633449053151659208093981033773908283689582619496509545766222105706668056367190727177717262479760291312130747286136933539531990474623517784131990085547257191394837775755449734881123988020349943976915989608654146271761039285636226873408245560227044900946517327061476713457260004681064021301623365748653220842175265538289520456930721644455170087434777199132655674234906027106879564445467954168285595578569838995275543021273045496465299479821025967914459432930566472198923743254186882018357431612917607684732227229641005168768447714568984516479989705811154037920091381814447804511395342329913032999569033274317711281107532228784608025870044539687952099106399927606538190744479435204350565114925724139753030198697919413085206193458945999810460651864452672321853285167924547368195669281817261583710337241832938774627384000829374951498824964158832857907120250557810120489864517065168470030220459558329745424143817263882559243844201124475521158282295012064877116218108949445772467379626657188495037056978501048790776958143229761438965932839675375942117754714657219331098151430123812437027690949014811636009237729729360198827001563903847357571533626491064777493501871911897510782672683209548527366061758262310541985913983877248040687645572012062181894355108344932617704892927795318996270338027346084207058368604580114570097952211446771765624580482555316234010935011566428253097511217795282336873804216885211589324131877497835986540938411277072651170592432004221072990504036430291756320772883734554926325740401667157849226839706400526383925907643300669284583242991352101602228466938281847566668135023581169234819685290590918379370651747267737429056557809858277087093132160872590772209770396878263421428471352138180897682201736434955671161296482782026779915779917431233957910850002266294448884086212666572324771433843479180194948001826406965236388692954930943311411526680600528600251314529444062582003691057845190469073959871359848926609001738792292894641043673524501244370263645925260709351863834671815327137918501525064330971627913142644869091019232190945835468495483219569623234466835832315699786132643173771912013725585567178360696763448030243649129017326680937043818190349833413372130070115422963183596382592067828052761682620020064816351241441530428329522259216469442832091704846968208750380446648604273514012441487544441246867972554457002806985383304173281473602150030232233833315734630435551983679035137875684639357407770454938072949477068841309784880534858633121382042347904423690242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2540135754765568633,2377077015308912526807676652154,11463966105756879932307530863569305834936503070,3819265813159119647,223677398821756770650983222,3333000215347104729,2828597056546409434,1268706265006882880348597446459356425489388,220050180064399344265268205,214004665216293288909507573,180150756797487268753869817,230927855803482415207091199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 2560 (Replay.Compact.unpack 512 2560 2490363225076087398406765792134223224632553291400895721102636349967616818947260059773590692735146556087515648258579551732133769139590775630786609622586639194998202674003519438247002087457396103511388410461861420486830642875452863731178903719362544147306167033340957528775597276417818223733850943778328950527435591051149443227946832687450184942187504612933550534890911223551388542934476120137085473697133072233288953913201177339206407384690746751070558872826693149126192163012005309434005957148286636020409961835710281550672000545575775681982105566732650437804964155284049345254366334105051624119176755725920352661727524907797265022201930893178423645768317808662308931033153329659352624046860611455522508695461240517374660400347974568409246692494313939396732958963569765539309351430914075856324876118676472915817329324322227394989776599960094012610300257483032954779842067514284698711854618637055800177135514356936834203590111144088202433857441937207111622631556573524021692771565611809261186207205403287351193257579708897678019208006282999744311588085983973165553094316500706279467518276908914676077056842267679796809386647863419225804414738238472612493888978653370397745820678522685111231280800869385446038042831268353484894318875395253119566319671625158721562588626604190985903289048969024662025642724030503345770183974365953112750077866803197545221943529441539953431597021201485723161494706598839304956795533743142128329905327203607803885412817346947545261953495105532358295006531722251415441271917649605503505822965950293406971787377966771335495716743654362831624670107805995834570363739844820830555550261805616148560347438781735792261602818281808235288410776026287819092218184860941840792229156886496300195117948272060724095036566850777200135742682892716406318616411245013374075834216845763543084528758849460243237069803980366311971707482282084459923757630066190573644164161753927816522764288781459947180565369155593399977259827759966817148978228250246804421731584365874177441658598391658419722252443380422843814740198999606091086744300597389691012778344435562522902252144657697587325091540559074038538299365949359469679940939380980329432833385793423592052595354851434702770580228409458637474619551702535478743717647394148581948594223457066046547144083503129905632588440353445464785756509818206443881891581354266800261727994685953237478484741290250788140660372185795568584681603994828982069705399516598843391185252633092206150289954471639031322001440207974777364824264508504270546833165939922628462890637278009447041944493699959629338286208448361112428570696153013152192676827952059975827033406120476621301263859097676791782870605664210369255239520834492527655184824326680640919740968635861328114106279590809029208411417279660984416993493076102089573)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [23024257088235590290435,31879504994943732681743,32470161093272627973147,27747218134252147837982,298640688876356875850484767,4341982460720319520,4341859296895831073,1871979343621863316974859619375,34535655966783267245105,31878730294433223314786,3927413777941302627,1001908938848861300600215701959237936909729,4467854532539092386,104431062435,68698472365813151794997301747928053407710349397433,6302382016123354716459659056537985176447298586163351424458,3464771149484097290886773138712737780914573201424758836879599297924607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 3072 (Replay.Compact.unpack 512 3072 894612722856195403353126693035886139244238601759616319795797939710001276233269410433128168252089239370108065847876566610598944906311482980912651081803233736889501971800826941557067262709694476953960229841098204764462886882602527184318657397001604502091907330731630603817627406047403931528203768348987592466196093870444805144114493570548400254979269746945738479023098741213255868328747619266318723440250655242774837478386725868001066761008637836150404822252523255897599259319239432760608601609569146836931735114881385056993500641838103616119723490203453825138599369845853842142675663132359926792042206991030199643884744460022894767080105221085281698694621254840087745525214764071783635957329068196419505625725256211587272169091927101183338657559029350443159271214720056849596683572865402825008626159688511934996940979334439387155177018339475996379191247104134022358972692356381952441458034705399202791417722215645187670596110066821797359930626224952883963039993756381883465612560316542153179969211413125189329997183612548093871428051173192624375875015734399308607555514020843834718665300230500555837768604765980561728549945449647625512195087171365781673999701838160742748302511586939858609794130117017782035235737899340321269835563856572989684037327152837550085650846025970050094633787951627715143284640460322086913516038413159872718051031019220345583843219882902133394390266941031818750976312749563090787217689731791085384940175913392432730182823333649772900028991096326230926913032852573492971283649542003599644896232888922265809148444798467699436909188070495602725155203186723773243402667206768355909147414896371598104141147862547591688600888275314458237646235313628695177191298483844744357605180985445326659522583967754569210940350339630755153969586856069966581018202718086121373719848984155240088562217220013932229262585931323642653582762458633630068768748818551756021708085839001002632893266066068706986629661275599162805261655720579691433520744196651995507020522863161382434176731547803347144858781113390966988288740022684528099242158026362281872818367744018613354455940978461434490198745650509454344885652470425456354504714826825200696627850568017572235039857351601311899499572867586188521347692091184884402237742410091875856536117232798672547255611055420644576153539868160613851374196630774776479631144612103537857609253722974693662750221873957562508119920040958184579708877375461460255508193391799969257388703656142739278817731107649201031518633789072180460293281149377034681649501718571574596235090564533863697651584717680747526086182399361385106214857143285387427618764889765713454999827394929109529940152383050769113544718584091123756619608069444321107179063060960683016835205190108209101756666439982690152588646364342162387844050713432815056137368779714725040)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2756535063118122865,3981527350535130995,3188928983308832629,26123706435805958410139,209166453072569743375503260,75641229574890201168336432588113567567999522607039,483841465564589320897417701918252830687559104891366732002809782945858427163721052333253484132903883902964,86601688837414249680409368600262357367838310797311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 3584 (Replay.Compact.unpack 512 3584 63271842678299173391204878349760682026857025856805164042032616058236444082312429345297808205002800598725990018392587179193154381772394266961804374706437188469421996944761059285964269515478223434353262601132925247378631935938315301283550114131800227943910453990299554418410916722851769803036973207704202750990660993724754554902608028569300309140762367343324361730414662974292458693160959887860988936090352182289969701474645567300432447210818354067024030865029259167262220216969956741020282397288081372794679486839563279168568232492177189783614680243302953370415771851928345344115855952605016329793283746656579288578062484473054433996301490433206013595520971999308446704375886909392241482515372712025984566658037480070361438020237308872447777994046794783551956811554771248416687579179403584143933995158653903652516930375458089729054824804994104780182017772040908865805407142238237907637864853633707240984911921669018589284853917162691369088380638662047203829598118292534060533349499853533955879866442960157647167577917503954596569766412404826012987027849583030698258772098484505649150783770459181385682565122330352430377056451389868048477331921639453020614194790616305136209619603306067059519047325002261047410417702297594266032377101269219150436979141662303013765618385292071687906604035401966830316351297666323866941151117588723450429278703781484168094973869925569801846563241301862999769371242091872371564872347354426686548308433248062223557660985532658473640197679248565347418190415955138899922112170840996864414738759249596332609423129244304975065190176952213844254971837426509591348043549142993520194326748844157588712907953794885390440158588784309157468537841474361961801384032545428892355817178029033941195607124933221451158321063325088420907840504708398217830110555599450278395531985713056239419022375971409502788124889192362381059272722596487810416274197466356660435098732010697565739370969131917559740841472734287744207876724352803061246384427827290558694119398551824007591319356120341192501923910232284820363324284126704365940004706268077539713534555631450487429126357166927100408554238547603841064576757399010398370346778796581383369129100178929199401000725963899248897307798377503942312390457967841438943377457748548296422204820930251214167246482941941089620721212151200528881891225191473457049629596909187465275393005757560130399505254919126062050135286985404055814095733587439957114773849386076049217176339250366697714076795722452258772556319989893365240301694664897573290898515137414953442890281617060469917680383499395667520696037025104586820851152039855981576497729589477254866815475704271844152734526769063379213840335598195590242604606002194819615943846450368785284477269912133376911486423704442597147389)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3116827433233322061,3603110617860575328,34240904431154122461284,224885883414924251632046183,25385728560050860101744,3170870628761768326,14361580265225176042225362287235511,2307737865261226092911621738942,261151148759670366219047366,3062808398505873864,4708398057064456628635306649729618057109633294354375381473,1437454416067416241081351222268434787373554,260559700576982455825467982227689065763924807023611774351219919928809453261311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 4096 (Replay.Compact.unpack 512 4096 18977860384326981403296621785505480246064418536869171602460767115300284076562948144158967960046431403325252349372242646582707713424095034202551414696038158975217988915730001268966173337648512500302019584927405369773696495381109915544544536389614073255808768388198806362938652373097338483801664330746831940299002066114116503056716049201767409538311464954295108504986023589267179612616748677188385854886280226858042538783481466069721043071938744580161452459583958213673332365848117660161619864814994666725048200422844851380735680701702807806469982227580979259207716139067693685199733251824755001654714984135616473305201334444733355019596744757466358934386035247394367313484592195806977727551925303029236505081540513373179159524029259433421136889983812423444203088906256515700030645227392883579912210786586477093905151649340827609138065492460153796142469474600837866991804650914791809759604063431548003353144753113320084542593456696859317176723005910422041092955940764426111929968908036162496369040600527567773390265461308480013575314155348420863015795192899541672995030807337783557339593731460933164067628574432460406701757804056808462979518874248667109425432956366091005027455771253652185281496788555236524197104862797271033361259876077425623221909083707970695271848777367411386301715512616537540986196584222978632555435983683063036813191513231304499936922496346834439410311595346405126292055810102455389239189066283708835498818718575131798036863019915042989647143563980053717168958486349107180798174962135277527800347914565379556060522864778145788753814667741086583053962207690871626223117819679096996279019004409041569804139381239324492203099267898512092643036312971358100666291357268066658053221748803665066090756880487856344211715519932864288507367580017719754617197012790898642454017913300620051869512835373279651626662835200590996562874784825067292975323442731156000107986123526024833236424269863714403989326668347860639443604015330609594345281100964628900264430133280918623467168027695360093038659314656284822803452611189300469492682325022123284230193676949334075015149889425755126464210376455768681998042798229432346193744382715296753400244886689876232428451811339149886190854485336097850565510270565507330864998274279575629241237936172766966250496711320034764679066794318690736946752506642568872218617461548035429954353151030172126493032325310788395213641988341253377662800006946799865082526176691075025308294875001208427023206250174946356327465385899539188922563247167570091704422575722135558805491832050070530251101558028332426244528653532372935119141811663705491489434255698368285367923906232172795891301379848572568024935450997116395362504368874513248032581395825327609734855659086415801365401549013900316735343955778035813187554125811709)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [336491092939434,336094070185633119392731820,2139382853407813157679600276145,104430539584,22581427135285853983650,3531053029193454499,3405128186182374308,2179035624423099521137911042995,32616671978620901954487,14753779859071314479418683701717647328038325257381000044705024763761094889645298684883,24407163551460818910080343713065231685294004218355099883815975035477562367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 4608 (Replay.Compact.unpack 512 4608 2088029676631043939284899256844710311704770279368234112509920866791344459775454867908121085866378550217802544058178506245131744680533711287253453543769002469162831768676378889256084054535958961017108522538435008081692660334948907772244640724813931299865555533404581497566995569964534010746442455329622084802892053474670788705668728484080183053428362256426872493431624678436919881132064213807905958915143194934933592396372679336326100643267860390618471271166051988538876809284440657468660866127616960797030608529411868817904870653646829999380818054184269065946333346569912811612326771027280869156281208780497157632052128490550386382650692660175276549847706837552120452550447614138787424175652205260698794688665970608441600359671831127278890448320621759956156232651571042519127574413691871069950461857606453832184553563107872597774910522329597331690282424209595929985861538050695161282801085771809032894781754699423958660519947675525598185747192836709408798912011199014432803504073816107709986258953203646629471661342027027897368430866148714042804476087881413939389468585815080774701399871131932013900011416654417920087116694659356727627867945687859400662606582339857413034145835777975692000074160997646181214100893848321826586473944952398099201679294775088567535769467057286832853893044806850017400152437648437230145650504669975067352030631961598741175821350846477151845522393716528711344579042957763257619803674748004757311815707473679166863056647716202804663453243612998884602287009396327052174625386887707372564975793023866053079017936201820443518944046598150467018665028906600055341465431966859752412277863992711556753571236762383345812955229183085392605997465163888848129711982365616941913325429618529297917680159971663075472886287622774421027409053234613597538076743395050145442062536196153880472165398045076740474414870972690749122486762924421893421294337791877371361616020423042333372839297844588296203825188868753523468206256481798333586900435227429961198222577132729288318841354642830011809746740238188605158243544051660729157280079174615370748784715929041825831221716926737877600856891046049505027782854558862991598035146345778733960309293704380667718414412005303764198831220129327673349925761202132964375999775081565028551509127024544493015347499369726978656490740319358228714217375655064102301257987328947002166917555525247065262416011722696762313578673555710715913879774832601203287078233955338751915601732729590626389653330921253215517297049536400731010263239357229214964661824463857428181168308363279604152561789880084411919965168457942352824678514460036956391689672029875578992090885949275199107799686712631143897725370859369003841803188462009370941775222910397763914229895980508974857574301892390605129139905813882210685)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2756521867099542655,272040924878296685224301747,2228559257340912263492192605364,217632033277264906562966709,267199910072583987666130265,301052194781513403197330820,18905345134665100027932606253274581,3921871422940492483140948334038,2307743907086004531154067166704,900461913685155143950272907760417425664423434990260191153131971688286597308860898443400451583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 5120 (Replay.Compact.unpack 512 5120 65777972679998704867735133923810307303017339046976681304106701024207284540206611800653086529064495645997138353559015543185044188906916235091631908761355938751467012035670315956324136536127534755669545260759914707398241836462181136446920503549890200192275686315574006043410431783148391979638059700127009872263468217080204428470380366025651430012610760399121461247685222403471016036028593822464177387680176637505276583238933103728515208347314584118302069978046907284731759761209836297964314165975242241100916024718167523061379076483160181100824358831203531950588854890470789363615028131146726427291614359677125980609708783689989031075709391341001603335514564102612961850366919610024392301304985723335172503023380428198304764864659939384911792206742421210467488802968292616607057587286537937585673378761153288536537070104200934001170105875383102397952411463038045532914734793725286622226742784669253688524350613557791634388579075166917886410623222167610325014017386768049384229212001702755110351192496117110144238932916923288144306452441261250166213425374497093256688178184929251587044891358197179188413950451842522440781021590856288680373048215799085532838924763295709623139765247313040398816554481925475597997756910189792873487056788288335020067763080933928081718287631310253131267686428234152449399828040377606820702617910597655244201510756151812711577695631152339540245284503063759015542560538372616207804867402560194981011485980464842969813912433332238255508070914162784750565806667607640618983263924354574663871185926320762422277638017041239943082955526935845076291341603341496521568655316988384254022690672800559786340257389776043563714752606399625668021313207967420212249034690247199461122600846568562598843469090220317820300963150382387193685116604497340933810296291751019307066560066915315035690071262931771281096467062228287217462778278431899220389586013520807698436909758162467034519093210257073522085065914238186406691182755468056507053830743498958955599931565249394452506321233951376847673453913693469218634969104626852356153900245673475715369638565358075540905604819524652316069452044829591182751775864127404582301871704070735253928850791382314563388616746569667767921075448361423218718814874956029308149007153760597350741440395176637793999179075116343761114808877854115896846868590735015062370194419975932316384536798374893470374563820725656111013371104884671376794482330701369399968706383848328960502349715758399041786030490630458396543893864664819903910952909686288864444704830985819325493799349508360820009533037239967816490596400739850068065269596511402569888023148105662373661819997436222190553723245371562691952103447606519009727861483137273890929968919485328529568302818480965152096897392069298)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [17931799409858066803716856757229233,1513751430541174545852962467316415988962996,25394111662230323090619718370105019,154206431872269986465403656426927298243,3981518560077846499,2307743890407968038542402426867,305890997743625403921405940,2406823850372768725339598657535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 5632 (Replay.Compact.unpack 512 5632 2115403040705105191487492854604515995180245170365563224427816583829637137046181993918262911320584146505727768937937644355039675236211429167956685417601556069934356469000591152205693158530470764909903730278076231822678910446003619171604319323833411855428139616533439312440984975059301394280936405209085207450850415680598001155648493362183124571558893857173259556520790947228954828916938171236610218167522248349557693237314748678654579280469091957496256865261519228836016791227260785141506400037739451559373209464524330122911132135580940494898928527976677187891807183578615070876856932556377664821933036643132704921810068662520991095136747450316968280403185330764780071369758627997817794954432271452193014755377627637129615355430046111293054561545669716132752587834386593422388196723468905970329919709493504600119082573538778143029479491140136897655739777097816985088322931159624940248707114872080398884110662638147136945186168035452024985538092566715405405866009112855826248322494561529828105612549959101047434663413165136784144828351511417540051769641568482747704408294589813613930868735889747537130235702296297460466086764390497641365036903114283822117568694816262963170420789256754834980211119248689701298299321350878260477828275688924098667935323010980786490903962228789889029245363324270099323282598235680161460258716689866825342823723212114030700764840012190535663501403912786015253148773484376161371690818127922535704635111565187947916385036477464900464057490053611020154147526399603905197091693107892622463654857729265539186317986960365100230076993765793187029636064439410187774845258477097538271808153089628232228077143728134363586675331537969444980755330046574572945420405427658065914523111761934935435270710578467718957439443793623693631504290892390939890266523559277675566910087078631425622919997997815374299598463217689027245416894346543324543196573852676621860031082503771602193714153309530326939184310234063884268642650543939424260928700984791975544640120133395028346709383177460188450888921978464760280380415836513420362163996131334321907379014774861668613609228860208098275080405206310776278304745576906152216574641676580904125659325043037119952920972024526833068346867316413131888691751933579884119341872986629227369708423478345182814911813863562179102738832194347042992179193253267158455044967796414272546116054535938150492199710867747377432993827048604260092331247261390462812523157837744686664139625718023399767525388392617575122467064668901659723580117007718373543764788722323575074418607395371217248920268462251146527649903297800075102252973605582471757771334202514977708510755612315850300936095291067974740869035938640584702589534027295832394542068390012171882615153712410213940419421853221658404)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [483841223989251,72576089692432,68176969439505,354085430466834,354085430335763,490425409313044,349686310082837,349685236078870,490424872179991,107764757403928,107764757272857,103365637019930,389274098047259,389274097916188,525614076893469,125359090276638,120956748798239,406868431444256,406868430919969,543208410683682,402469310667043,402466089441572,543207872764197,134156257696038,134156257171751,129753915693352,415665598339369,415665597815082,411263256336683,191334621354284,472843961997613,508032092182830,200131788249391,235319918434608,481641128892721,191337842972978,200133935995187,472847183616308,481643276638517,481643813509430,226526510553399,508035851196728,516831944218937,336489482328429,75976382831,204328682173314389668174194,2139382852816490495808790993279,1197937503114775518976808151042524124846486,2218650914458909873474227968467,5321330417047785867058862592110593325868679502088460573154,8207507343997275076094485180029348120791128575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 6144 (Replay.Compact.unpack 512 6144 125537507713686172722057322595235146326657522070437596701202309516509228886661830076831099573999780163774035054513932343453962463499400989662824543205209411622151942342731943191526535823775191541105231336650518348278506736295377655283565332671312709880468890804756268667539905699000946360575359738841919177454382721830958874262441122084003685488876837653345656058946757156318436351919760399511860554623948532398513200219981605460450752921788328092082159923000703081714188577128049442575922993244859229345111107616823200160924023300734439639123613346798905011002977525444654493921395188453667431062599498190070443082104362450119617651364932659178968174685103894056226099888164000306045988776005915836629540012030159621297231848880489011453724016503004659827221961542691887644380031712995874382603570301025106168626646247925817489600717173503830453293577631123197799472192867557024481129773369104332699504514654247273423675773096145972189721644481905551250985187426039378664641913755414927402054762341290445104286931162306747932314786827199976657374023530395644074508131840820788160203259608928431812508049191283711968836305351433052845214711530281777155066114287075746750156833534198379803094061187620982444259698052313745164642904836270210620319200911919868449044390612060182463362064574426996127167925972669525843946902303647661653502406413522591873381605385792180930580809352672753221960449126071227422429165665626954351569928427694707601166974795437366122341036704493417328001123696532334800578626512766444972329902915379226033251601137576150346433087864295212133824644347029715855558768587754982533071892046387498537054160380867548926483878355740957465333861749827203460678742159925939572174988549782195812795244017207248477134428290564575351463293696147065499893140156269858696459785438021338423562056409716715396210818513469608925853824636307821748326364366000472229811509485993878413873084346773360679378880715063833682692564573053694473619775632214050429135902614422853108694274965500691016380285645408403464363377445565641505649120561744008508285240681527669052995806454879909357386561595912527405096079639568494486199558185062007500178435156265078428360950737495773842558692578382084434348791267532785636409881431438107672582886440765865367718616082351831369748649310353364172866524552976393808047545287191693534087897853229540161099477965313755429691802817785582508673117430268203589334061467572781379496727665655813111756762352585961645307604793331198717427035101640299793494642736497995925106988836777149078072273590189901478823031847412797264552096644564371612461200217022528473505681739392700148427853192807631546455408989846001808371691642532748251688418662769113819692855533471008194850631995128421725454239777852536268106494013760380539799077470338567356342425068766110189164783804465086443127443088999785646505323950825974460336693227589692841561179879494162234781595243491729810871158717629534558891871768682932)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [32173932251604737923607,18256357509891264440874174022556187,198726806630698185601343437070714772004,2753243935120869557086483716645,3314985787041290957,232139881054463198639954652,3909529137908325231,3603284363247131537,2792866477530537432780441557908,27894593840468563631000,1225160094415472781486201784388486000941981,3314985785162079193,370281917825114420790356576517061124446140773422505037753576102898,673521344509464562882275001146421185073886960223132671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 6656 (Replay.Compact.unpack 512 6656 78064973677416007048527792192290738098449415771669792400788715066397399891574601063479975747347239033649710341504158623516732787632303258246314022400488209927138960814519647502627173315008958023456403532304670609027838509417073183643811484483029439076084643261339992063317394539199591013473960201346337256782628766035584950247464119727997395141182918415627846925898558929040518620184300317511675597839792202381461009740029695242047314397327427220646625030134907334261877864545893570845468812592122732596062722506664033665856393791975068372772116792234789403266151006990495138705839383075844507714417779150156621381349921405933292343444615000756254590078797615235974050761030343998374374912172915956765729947990269495514134274459041167298326170575511392645116125367994638614687955453351249208106976359119423522527301304510511589294663947384626344214787756354999358608463081025883617215031445088467058482702025932813549220125651675349255566566505978452149931225151563203363961190385633368541362147102123708840383913536325131688643762432865837713079957033455244109982075824319272968282797982880038678057656662161477488546879262877448447970626586678402920661816513387185176072835391831887781903704250610935042642898149599108699590384532678811316196745368588461551995429356031173194220375795921455996382938652297754685420256236980082289718586890611677129767541983548483937671529519835165296927631164136718929583173782709880790008668302449684233433824308280996750531734966878512167688986913899886070810559794422736387385590102206438365167203378882848708873510899661784422943056951366966344841632799234178501470531997471146883917981320678149284127413441795329160086983179181561547773703637034626909439179115584693010428556703441549089986507953858824091793738122844864375889481686159467904825282609700919047044273046474764754703719304107038882782025736326978687668328061009878143891406137176835985806179556554768158631798455755759171981941622523655470688694900695068167938085369014857467720288696303799215431327902162165905090977721776160514843707847793913560152634641690435354675751235797399564961262197293835556242232049984104987746885331170621875991373104891034877087033660889535134479186944702352194300289262727513419719808238048023080943834167106815773452353731149505611424704021712505715465197129796047261951311186747969783734679064046539627265773681028388303843710863160497415408839379741335955792103924957560007208883982067620471410292050620044066231309392507827064049345404591873150016080257822371901722837286417736438378321017418173054106407326071907896014522193978357642945912762719710780229001391395911220676063050922372447614694938752667667145044401438029838667797765554259184435135298379981702511164839676661709078638086945984131282372857985510784633597)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [404661350734873,1225163416187675267501574816730978523094050,149556080721015938934925745760584244263,343088699579488,2733445356677856841115412012130,2792568257378295005,232139881054463192462433511,2954697843963632993,2951319178143078771071861890402,2852369815078922762141347618148,290169500915521919155346794,38551182007751329056991778404355612018,195420355246834775157031738967657552829484789101975460391910740034250793721312,1045470399132382672481059731395041940643309,1007353456800666509112418398435267272154623]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 7168 (Replay.Compact.unpack 512 7168 2409666260355733237644969254902472894376844128662973552562781752098027020835655292239705323924381844910056091965236343173303707583407413850653389847830911926078219380991042959854350660729748359142450365188154651299137991103718573050756551849092337098239031398146158514348622897690373194858221452545768896807994680196512685529231327256231194480038135679577303118920923774939420168256798118291288140601122404966649365951221940809199398106709764701012788370528218769320438741362748726914286116690364155406321204278298915382611546253560223355221790379878624616289473226053361140899577467836166773082811179722162480067500601541517299037700299644304610607078807666939363487267740947170394930679105623898327916182488855353499850107423316911813617799590862736179580575734460778275701556559232253356737587380360892926526884107871431054971662432543038956267057547892831069390072180451937982963310032905904730277907324352338544928942744257391838639131206275804530921747328270118515051061187835211495980451322689770653001930894884344737330269604880263742363888058309404141772106845789872840010250179248414837488105247983431347849389098134138979488952867949319247832453492409731500358273083735654444391412003760607326829238390750385061167817174589109478153322546680565957369593402068146784474352566975862767082773138759040132605350875353406438838480688117231721067819057012345563142216021187339434972787812803009188316202739654203820608989475625095512780336363399318148922049897796464527934397494400968663929859801144988857136289181451528395455049576256110874903406479591340000908308911946888801847199167786588737501207045943857789404104453555852352949424601419151498859144031408870049551441601932928614416255079500951587250096850112551751462261066232591137162416151390060827898987624583631980577553475223925592727049186727868284734505344918479492523126125144116403132325457851993111809281450137839171933271041260269094938957682977768797127352391366153756789996975352127883502999362146919720378467487327416255730259840251748220793066571763928389994769637616205469395960244405384183313860800010469016161199106652760376687825711179689151316497445400103559548508171091603842308328189808269640159093245180846220931582317908814887435814783277252449869673018799812821225847409032823645555765219092959076442328958399711203247321053862217169990580920371894731247752469285870373734675275373123335853420409483088959097986297539714545636973007273258444967832113372538401018572794193676975077588724016720879950027170647023010094052330782560539049851017561782405653473922295455837717009225294009914044195550495364858948117563623524485289983322858721301070286420955532173044011229654067772514518210160295863338429062191717285214432703113496420177296603361190464645587012784)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [41071714003,336094069645185769334316757,261155133544699850486587095,185440044280573063987269579527294459624,228513103613583102558117673,1203382686005047675364029703428855807745860,36307083919984822001478,36749805773339696504649,32174472690159777062731,2198848714699557401332013539158,272040927202303614715862876,101698112589082459252129757846152060927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 7680 (Replay.Compact.unpack 512 7680 35376879831935017250406232965209057313178744413787019624099297851595906476873887680248498249397648154835362371538129699430080178212130263645915259230775309996309481553260163155244896529195617688678312651593342116693983316284609462190134539121944842951768441794584993427640751667353114420949404965173571764386716647127228137458201772675954123586564352176754746641126435026174825385415594608268403647895558731657022989146576221304349642098988524930030880133275466606033022458957839635865378423339634815377966152770921192046713160457724614504346057291484362428277372041956068589271001251180692649718805911693754084395253150675660506879999981986753669528329539822143518581021417946375799707926094496421814382097344928451712745435333563665211466188274643498133067102898594389656269428768665214424146888889193986863627306411344199954613632185420854071949214006519337059839026095321241596374107968032548750024404397120675767023822803030160345440039738106495328905333183268446689269457337328918357939605018672794278952730490590620071793775553549140907127351686328070215268023908763578215186196272105343266343937707763239634898247711700825305251681488678774869063043788621782930344907329058224595524019222231541952062353528903412323610075399850865842843262906443686656154856793303600662356828389247033404044244304019636717110207015408612667789521570016624277989437104664886261066042334409670988159638209401911512950630810700080540892229254364135326281072988095087025653036718071558450734742051665803942496065775183192007122115494634785347350509062189973472892008457769089003422919631211053165095457887538286449014408492199823976381082541945139958244309522932681491147558792265050248819310680395153510666764931355289312566966794849546908690737282525310959397298986113399597687436573055668243426099640500648493419408774014086986039460513646816363317017329117412476534435454318149546987398143163922494727240489846650327351834059104886304898396525726997130522486646141989779787336757707853204452181003515342020868261890331400890240300115072740272358272773393469963778107631653276790911299974696180068777867904566543600308593038659504475093915991052646874820425362310898460243567297664668234474617069444877364797856264531754460450157249189407669622906893044699842185556574715285918023141307486240725325036620922564641639349405089813273608505104219360285568749900800455244739440415616716307407047212338590167551427716363202583571652154692967661563565993409928149848633011375672158804897811859802558862704348356484022217610183022829276293985257931703561587032314589863853624173923606976363790658269598242867685476448439718213201179837546651634529433227052877857641111237005009107346483939021867428564155939403995170759908766659501755063653067591162562377653)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [184972144069329559530938370,81123198993735849848985700929373252691450833838094,37339579102369415078048,3927481964307456308,4630248034129551669,2810587057157480898,17768955757623824591111652968669636,224883226777493272588362218,17931819192718556835115640428077551,754357002969703933566678960004855092037245033438159359]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 8192 (Replay.Compact.unpack 512 8192 73465553865655560464247040248060054646377510712150520470847079472816415800376723549134088528180815842588238644329864364990257343365187874738231728009921416839895153949412373872810692412333354614398044406381958216336350537558407951899330561737814604502284085692559763704897792518336624333309800298044824074992945253801829886920160748924119509254399963987568673790072548717061570418372066494859840846111966848567274115625223754214305302604662399782857294978701408510783604050761973077439788694193149720787959050622959667136881906511223265112857194976110803934878419842733043625431538875055124022779118063095987274975019094634549052824704873005065846721944747326466064769398185037755429423194405754314985142091848405921956109841386130360891442305803857462979229575159787710457227379690739038051676517589249123161603524529413991964820802050839358987544460120068107141004110599812796309311593754561018515521735157875410149872053421511110431084066818576386661932852990451001690141868539317146888135848649888297488283858049561277147673933705958893287858987165028301929713024787660697995085369444534118647488356600175662721676054584176861080679413941869027770926620187284784247093131941042008388200189675973880447259365698819649050451206884287432107130414620237087000873439057199487692846195938549293827480337056586787049005896787010257056352258325931686167321369316490112797031990845410605403468672421093621271169301022071222309299756125301495141162836701445562065437451475641755297122634181117632909003368288914813613931325856537116690735968775978558331923697783739340934510865076757475126275205608025518530886232469261461650660171908933419652634844254421380909451828643531427525959124161987300913817289734835812268439814940963175756822370409564113490177024705549192996874889297636259591655502840595439085260470818493769440900174177363464403023095093180611272094214129129764431599390681226395566411279781999608416745869802064797646951919405640625818859710665050753362266733045285029829123488545578014842082613588849228987154507664802035437256322595987943654122220673735292563493796598564117706035123497779968020105944803269222359488672660876371305357283775172716121676475430696456827397588546722269352899094038518914024937076353467499815707372693313971372407319329968054689699285657790969379313152323960118068539749693341678357149544858883187290188562570292587512342251039571637689093009798176675448550293789830119929533922211681043357885057502136547906809415921359902225447198142519600232555248934206128379005887211889715732039656759181363754920038899071703221603767362648833838259027787544992846846515510870422408139681818100903644679422974616989642786762426072634128760778584099216527783803586683486870435640364036246145866260950246942168014330043333452)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [343089240384187,32765380981253992751904,9563933578112608475737610479460466102869834091314043724799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 8704 (Replay.Compact.unpack 512 8704 9109383620213285293633832506407754356044399314623822141435593838451425419749845762104559655004052943035164214857775729577486061324905794737496216272980735833127947198607578578956579538745683460202338396475967329300806028893486357902121678929788451993823116298855390078552483013485708669223765677185490872419924965570382631458688704395050258349183331415245253239167454690907372645773433088386090124794795947854818663706779431368322385573360941710814010716994730341425984073803454070182456086097039970153076442946646613552317893632946692891572626168242942841209208132843062179631917969135361879671707220536278081563583612140270755198115451397685229547576870786565462047760045591417678796970865598828607613072635032391270492429569175162169161316320261496404047728118663392298956596709227193698964206910911567092691271041084362151078491677005781040195546319747085223596904317461346340012709354562646972198837186455392393844360057977123339622558125847541230968430332104304687220509316592235668689199374298776620590868566345279863126495371663784183573830952342455039233931600638446214599458012996590460140549959064768645770545958032348913426481461867170876389961233112793440228871436182822478415802094612674769210699223602058250426219265645999104083797249926472913749008951476848364540775396292848588622054665602166918356605785642451053630154523809915643347716135866876978929453933009715654151232414324815435092672256952066084996448223841357596213716887727717344197061847023189671875354661651838842197731909855750546302146896480103834174050879798922858000946790331488838515699564831260351097388455708524533990964975055278939383957461693572391727055133947711124417828044480076755986600245753257871176468668687924759994635193606461248864160186680612791387106293500060257570014609565892210942609269602895435008422196751338683928405037646384071059429995297206087635637662548074933850348927099524751243237184389547825428737179803035042670753677732538289821917030729995226001817066573810239850602795669239648351874186087320868215986829468226629466256766930126710580810048854467987163784670345169998658770145364380371027703327053758417423704396748706960493318601053066136471779979502328658478172139507599850584009354104304791990936139270398421810472758900551173844568651734839696803759767944359425721930622928024414691042729331118348039166437794946156737204474250629590702901286830135562908033416382520948379467362093425017732615091380864671846555345357536543273849369517123638899881580534879747671829070409338610165487669560418818593414813431739986522377024690613717009763904963111861013376571484707175290290581041721048090060168449090599746438115495489066468422840567474724667598897567146670604672569683304868595946467402324627434827532728817505273469)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [343088703382548,43980442973510736651328,17931522062926479340391014620374145,228513546245360080799442060,2810582650249848154,232139881054463197834650971,1901689905598162472657563723103,3188891624877106582,2810582633338414553,232139438332605423433557466,363694475591430981287947200984318039830473488280628706450879522303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 9216 (Replay.Compact.unpack 512 9216 254107503370470397178425762813485118520713691700654294759371011412209432582724109313683287532139431108850902464280021308438769431981199578926974546125045933124217419070101951587656471532427652218470159130521761818137053844852842289430568092216309527866177275482064795604397822857885424445078180130156170035352282711937114108210272909532847922246656360934430992277533151942126162120818539790901046054282051765028601508104119597891064144387259157369334617178711432567067441149601509546196050551789025202738969320115139322916546870503475071779693863386210446625652650539075612481001429660275642593325661634894233032078106191260834748770322091808619860853955048276973430303551925979143525558799996624127624110690973715922583319858357140055742883787356441152291090191347571922956888663067670603011188670062599701589914382214918126071162692049479644664301491515163744485667066911642573953815068786960743342004189939834564162265447626686295031199967745556271121252797188161934466307038023361389803943216008778916126670200961387611281398858363926430544783030001933513045444091839733308358228647139999956930803010257869770219626683174033976188247863974681774133102590352096075129022736396331082747182116585396951435245874919270214314549173445425821329959597479177924585887569976708465696493235456533019736772205052164642118300888559567317187296842284571527290943523240987258151929743718590528589284869656480472285163593361693226212712190160025596219599562157649633566150822492000419710163439296898718207480138998401400645196776670831716148154533694212181491197611012203477194427823051244179312661389385068440896066609803926662117445731309834246046884108815583200372312028567834981961346167567620683644394768359260851662010248512370095175033731855026875415157333818157240227301127307951223563322869801059450258721323113751184911357453459568682547209498742401645917534339091622013876241095177023119877781098437867912270663814098453680696363763578168669765694903312486184770159505381169944056014654595305235384959743667526955271652174346814364237512468130704812010508222331823243195423776296021689311606626810697750798623475971213271318140151725159924722941630828069329884914466209113995688690134108664765836021388810178397066351437922831566843497628864486165321347529906714644656641782115456600947256170109081614392150861429133918730942957353689516759692504553469246459633073379267620448890382898462676379447526303402812781890713610428524241040014786748466632106354259337079918518792855703637681061948930441191868160057718054162494681506181512417721587618603386361342672324403644859284509991055754307800828296705909346223540879221128206138517850004772008417183613198988781798244566244265078101067100343313459629995623497337020691966795415106191710994194966775452)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5023676,796605,2900637055174715326,343071519320018,1197937505224373928951235556132041718933464,3019830000760782711022699002783689074605531656658717069445083772889064,2535562350866339824916989913087]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 9728 (Replay.Compact.unpack 512 9728 4409185981373130277388509863854988436501810763800180528163493420892460448425464940736303743625104709464003514018453847748860858200640321853414253454150970933552214138059243896070762114094352970158379433935451424222070383364298111404977216771264759669118483466168563242866557906873761252028225546003140113642719506432822507267247595885193037326594756281649919213296915814893995327834563956817953251697172234287206265038969426536045596169496879024388045330985611564282768643512014407994465156154595564542882802883708450326551091548684236548670971652241347928231943807846589978693044990219852996903304527655300988859741612661640543650491648999092690203312769273323891399476335474784336614293270803715122352381414372185778082531750456445064090913833848775508732380122154799883371272843868907441248936490441680130438654959883655562661136471322537310354880898415105399548841259098479292190300364469701311559109356290669802305897504559289400985354956770188472987378834799266808548670632323397786430696414284528457493676214836458864262025381482434567420336798110700887088635404042693761185232332245667856209366765631292788967104713447522802471646905906914792009249678914485878044570320685844396406469546975911865692038602763302612247483432299400421344482448131140405312947010613262337987556641963188923003991511053011330268525132566812808475336748177816200890188404250389609358170716122718638368241271370950953415759633902066926116273466564169489268664723920713723983054168711800702722045829331875539054947286529166468715860732258614085773116186145788767211658088237375414102298597589795690807220294659116081673096391628488812107604112477891677377839043800077571979324145620140719148326908756813185242842282671591187148755591671948633296446940497171305241006235882389747446135244751035047149689163087629726654439710901579978557346060733845013290620349356185113315448002239402880049326246842563383986302320888710345219063272798128650617534103096778995299481106998816788068870401183777055936534189110929249200491107305972879016110244855201130165278294183432950210629141704528948545960730635204583659071419698682794183032256798640649114432429803422381019425560871545057696931812464538827021859838786123378837785991837353782201366179259036705840435840721647163010319128323574497251854273558615757384484748421673960343137058678375109490141588351508572626780503031013501000323444559877118111963710361296376567597699154728297774192040684380171977871626344048179825210933871958316622419289690851479193620999086436283482345071921778487295727065895299550795198135954978479696430143872987956075084761685374709550434211864845252293504203638092805487605355711790015880380375581220633240131228410236431065088558176162548195908319316733)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [57986918457,3603249176462534920,17607241217937654042202537195776267,265992017414759288553482672,3963592126797326782,4486062474086590911,2149321437736530034448547490244,309521907705489559727778245,17282514678259826932113010571782607,125627056377522761336503810774383340024,3855481545679415803,32765290783917925378559]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 10240 (Replay.Compact.unpack 512 10240 66666304067953073976716061525945025462954208962810760725118810229518671424274747222611942983629833588839023096680121272184148137890447053667461794482061822377000336362019805346775863976193075227774116919328450118272559602105703256556056490964571399295837185512021192593072939776455884241099612920609656302788683285494948830020277078417011434788712281307664425589942146320850906846590069988827469158455950827133462960886651088850097066899551308236957638946330167991960773831931023898837375937256430788184809709766148713313184495559061509548293512427803821303550337323153253023969267013891535244919122799336035273919814475991572653087676155681072257093185790707500495052528746460190999448740454937201398797142963078851344673329198876459217462544521470233366961488710137620208386621438504121741767576505313805102619544117498417816468233625041435372210468159453969017475305445636920166036991617689811597872106819339797199966341725853116854622686660314119769505987382922358065421241104009644780550306554392609521286892463765756855013784344607804751811697013162742718264140367101791514132073487752452200180649954526961135812280153776600125673182081883753046489598492059847609917701611547351461979074069086537148582619071899831772683327089453304576035694535129712578699442113098887912937530556047888116365990055329137847381573037670827868172358451242897485726986147347778330663844667777901490334502883415952099957357981503727329503422849935954076689313776589533193988018046001284791531080089150056914386004924881861889709009730302509261018302510127978789408299688816772896548954032978591028919257315235365038024114048086712760639440192301969856323068010455821859637686635526969211636925430771455857050777065757170818449038905251142637418491338049364526674663196711672268086900534604025281563886078037757385641556146560711852783685388173960457810563277909038264779339436538095834524618302932253146759690211493169638247475645675032017105107832256840070365301527501285179537476549369484215816379828879313527250097982596530005626566496095992977433626136260125428188183641275434647637530664998081977780623982747745497840602939334002793183844612558790292932374671456343113166729456312303197068299457355331408021385598904731591632380996257370135123006061232331152416521369551132332730151536728752521614037357620107492935044227596366782812419708305202596740789960577955725865228641354629552834525716722684747655251749077287415416429718988337525251301001564673597670222453612010156703103958352553162841727554204184092444009662196801132918467587304481317989203347668258883849417372041429329169790218494188213860214146633084644739559128254427565031427270725831419909190728709278551154421511594046820376470072280008619705510215260937710419248146942973)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [149555756786852194271620332682586925587,3873309009761708566,4035698081091201559,59060661132,3873564112030673884,37339110648826418834431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 10752 (Replay.Compact.unpack 512 10752 435340779662909137797556031405895442764185065026370185567629713167322184957269625751866612997810900804769235480684577257078525848987198027501638176357740052176950076842483383366413978041731978960355822534152003924118971782045334268136310655900541283245849070966120583911316008252067177476284407370005409416079581820655954133591003421504967480651450384260503971035437292191428385296230041151789744200900973358667622425841094682282605073945057246130546646134770855711676304369773141820545609656687120465960830095581273355538646813027343005285686412578979154037685278035578982375112743380615339321856106258865890137309789366613521374368218422776162018747832638380907317096916331913630318644781042194852178377718616518592793220005152187538558481005947362580479311219244660953424315969285605338328819696608601776677841354963134492549055501907895711167238387718519953524270920219455198217473886005624768824289309056167535102040453821419108161978076614664295362356707019407634458916439402634284576289292338696328639244667953668545937909757817864554563472881506030112280939216276183508228384491247056923506942577923270581373277601769514746881509871763843384143504787728124378443566619496563568823921366460113326145805816587113760035383471423086791644518629162939678889634160020475675194347295117282776639363275078696700503938648784368098545186844840374884040869932282268466897489711936147410424024800349288948852051429502265338221284183514685701838251272805591969213835837303295312622312549662787293263088183440620720864204876400320370943397157110637882174960961690990482405569704484042080157496990579890005100139387637634427100703904041785798967958127687136344559267270975432293669689936369583388917700984991190955281934275291617106897845736026478167084058142186058706901162622003079073306958135940693276716707564884063450976182515836828792187017326045947359841993210583822719463995246291529352322994207804343354873117919514406084945101590510163734747657824530798854008869072119057192858287850241849709472399184224695711823126314725655068691967319117823498833867017006990668969737065379296735700665529551979525565007537124635222939804995332326641171575327858662802387564656521601455896299229444357772797860396789305100904538278073574398105218454385455834230260109695360789521666933398191113747333357738373814619647610301657477192147893766238982269729347073208449586077540954797838510654371626782500845399786897042298150442891121177620969940841193088332785261921568856548058877736644756444592133700829769153784820149177301490610188312597397463736921831017364083431917205574720268213311622204884489223373982857472621487998268965218012178144117387410064175383506917917270457878629404265091452885729959698821411535435847367318272022545870)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4557996905374329858,234625374069992936557459633443967675409,3945428180745497629,80757645156660803582827835023723733818285371337993,24517982455024483316160244632049637924342400077378458521831190727567683071]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 11264 (Replay.Compact.unpack 512 11264 800806607828943050296187851705716683211981974260168566184574519523375716928121912529900493955148062985399481639299062067877112380014855956304433810480481879111997395032022768707235239561695976946418730997546782502001548628580931680092713252626719372878068267587896674782745262906926859525264248300710224795935662970016136913489417099295077326155816133158559893678712741070801576090518151658689418007117292915968576330068919679974926883053644016705385647591663663938558069733779977011589036040967182886305757277104858757252207079986824287715081910287965390668873653914445984866495512384958324458271754509804389597641367428628742062767721637538344104606690549046103055571663146612896238093289975188449177173569292142677801364847930361271036247901725317015165350813245129595594235211693928856322897708753362457907338396260647976018860384645022943930874760753949618978676129614950428353867331477149262919405616144796686381570224587965967051068359864605393021037182659066607921841636965054658447482749116430408522144192116189981218850966695207301222755109370710327796870239861437301629159726962561891715145785912946187947619621645351395389009948334930221502593732661652920280349580823641899004069262360346311973487739041615201630210361023295874145198014273860131697452804755028910646443591728690728774144125354462839227969878521454437936780838141656891706978653826169278839701884253250814780618923357237311954296653599527579857280344695056933326969871685330573566670680548179903273834333792942803735331156931496164943654726111685248513052555776971197195172850062013549642607347997157013791121146242615458907951896571698549663073747479340598939721484631673349577366101246038284825841897217653897502215509791745600055703196989512023074960107874218453768438343039967739115368423379922320148417363325847165516223125552823871700669722262253170548334992021029913416935405144767549565173636552786038324020199813364960657098725539421246960501737687848975956901122620367722233387710377846813538873140005801105407633795034041516673282231696426811941424292516084125207225361751688476577837515497554754180758647306929640464245306435218852115190574556615578504504286304654942294053342284238680245466842695883381071564434104119022597680688773347351415436609681287770341955387044315835264075115050335224819768754544260620072514172558651407187623390140799587965692700255731491714083832099087422461598932335198322753126389212188521694244887730609716624695187317856914217417494869403813697613130236078731075098063535305011258902090198397907646168250465478831127649927445898047364159642259285418725783803104768269012618460563567677045271293494557103280323331148257058002696239856450761465447993789862023463100776395210059248450042485734594073100688864)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4861885,700350,33060546984413800378305,2456305178561046598756122537924,148890980391009438448967036918743871475,763345238931384160574428486392121950401831104464859135]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 11776 (Replay.Compact.unpack 512 11776 13826578584210166504284052763460535199074931486486145718309928769408675271457419810930704220020295781116348470400631614222829050704797880385026028706631488490041437770935181830501677197343449007094679548550040974577615406348443592236176576126898899882193731222884600049674751244561346878004457551415384400107745925823088918934298394162160527113088646311925879291217071057039310247546666356772026606554047362986170955760712814111261950806955825142504602310766683547526335985988827540247868528170587104204091207797759334066971908905591053242337906242600567084320601119877850581144116879188619389618634017426413599782898166679853692136244107226686076303004557380958739568248638110411445156801168028310433323347559714061451960432782725033880585800042495146769018094310928926303880626218278430898259848754432066069791451549039698697307861583754295999357042071730633789063517753510525239760838114814384607270935894992538525333756439503532203944583871012655215789937741101199812927952972759126089809641661680704249505592821014501180372944077733757031088294705228065359370728953256021080684529113098234342220298937306050251366806018317853023037201661190737429255614256184377458635882421133003317371597272972242060528805416527816247732838160941497379520141051868080510089455156686686936462716973205622633674975598041498773530705519692056623760815043639541953127294830757042079831944010068976580603572228945486707763399321236077058700529113697471016129705565352975578311765014199016990055253256513987954798429859430256665120839747822641604303423580717864368602455330678585493966793221611740180590199479164736517095479181538152663897928152094578734388603179226701927567525492279457468005794684701001219929389512379761596805972448649303143409718068966282605043293876193280865380319586427775146453543741143528532311848829799054742569453668619295846394050154299439461691516949692070942263892702212021758626065570566791014203864875947899215984208380055394246969674584059200997722508978355816944526420848266534560590067814723730788764355707116084698079025840322814869307528015048972949678230431269364429482939863879148107633101678577921739161020419541783772766887738208798867203526221164582865768932614749857073650414383893018202098946622575186842794987117296650852767127398288949984296080288008383487458190906155966036776631002585657766658998196025230914586389229768805441614850565652275881933601483539962047699852090389754261824375632844437541578645088632223078982362016616396743932992342564628861873413673426797624852044119241938628633946750566751828563327279288317675846243267904044948166408636768368884423677976272981394878860419555290116392001715056002934836300066988758580776297417405577170532291673647255271729664409438876444540278957133447824612)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [20203498610109253349988810246467704,4035691510598938865,223674596051736231342813427,191032713460400309522936052,3855428767238369590,301052047207622384026956096,4486080066007020020,272040335861640579265704440,34241318830494662734331,297429992349415552027079165,280500013126272897355231743]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 12288 (Replay.Compact.unpack 512 12288 237282078074996684473751013436324388247102805021016259042105233718920678370191809091959419668517843132326678639580928151769447235384825654946161733284003387585734754284539317831517586979796977270611497311057583869214858857124816134937143291642587084453384952293249378130799822092406569051304950747284244122392217786813965423599971240298373517107819585287897261423819158826757435115522054362974562493197075258843430668220116085539877366870825977431353864404744955300245537844420650352615878234245208468061589311313688729346112929289327204267903469313233249892084508695493879119883523619073261273961580230547886669700839558909981263426358213481776647067347144876372967511234523475206888115935315347871229406699785022837925888555173607991426113874082822640178082275144555713025335015963988823219103191205727261852825694950850349959893239635083020455829944604447378158513760834293052081240593614217343817241237133378496321516634931323710469692692929382839660936245466086175684575767788670162768400592656598946412362588337748271838134300156498483636159022076548100724406944857870245881570830399147338689244242028148108388438693622117848362442401779893483744991670467530054103723763937711948628532824840703781363672434315588782041576127051296722033106231318850651397574089971009498226701856195652584240318432329935180801473182398971995074463055002789929789186021238407403195714449327987861662905828853615871585584703538425716322706392059289388414091901301272622553821486428611170154572259122343279528179629882373788235249282436193730368330164909704417492339685840016018657047058777068834128064370234875861154529014668734680316286257154245794468007905672583518306900270046384402588521709306367106358447845834833397969961287424095875292742858733856436323415049789039478094872431184076266184803601811868502459773944755021386474481829889057958824710716756985197106958409196608322664934121704517660683044573374794338715514902693817896486438991667908909769028110865384173764469120197348695360098167276471647569371399790449641340300998768581411323639816129222985001038811626086744570603524898862360155054395464920224156579179829286707651814366855969675395514591511032436796099070893265806558930459884365342636055808982252391138620336651538707457251119841026033852300453935694751838379434871071335741051790213725229014901144334554919594691558299720088829589083173401358262510817504735932013398398725800010041371519591149404395670720205067675049746880228464484608247662675201873771968175662670321507016700646945369116062432338867049831957757731338124011968233308069621712213955698989218191502344461728383282924127248282791021314823851689879772052489155775377702598815637367161791723867744700792370666695397368247862150752828715225089092856674476040648262813)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [265994379228487066405188273,3855488142749184762,3862435793206980989661481153345,104356162100574185480481832299633128271,18904760778607161901405992054403926,2099778443704793980450055697407]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 12800 (Replay.Compact.unpack 512 12800 12230926326865448667380429352390601229554652990077563936486496105963214824065576776935887800898408452183431028251779331182988041677731929897694390047328570744514134448286126403585136441707965018297845299918981365587123174196590227630332271528172430267510502980031136659660828886606173065747751932431471535643195509815795423632067428225808961376393046377481618515941869764275998987453202930680817717541684646703599357156661729335983854089947028154711116309061049688100741757698966743301586674694817903739472462165996300277399406433532327134240256021658677707904613938778790634022585883457705222589689693139214678705613457486376908815150643882116072644540230690144028427851761199905296772348568676663952694731573362473447579278838141745761944419483716071599252253869460963724503482917404435872344569769781888059453831465922278657649586297798481657825090015388647833952003645171095817756142239292386557901198539681337920087555876198786109710821554553013148129674424478205609550892412083747683536837134871762076714067500289731046367873013993453152078159763127727306311704184600786291413962332686126213484152534229772754794813360677894087631748749073791607930119715552922658213133953077636669146126275526657661340133708725191062144622443020824890279827120282959184974866047776107054550001111669237888255704119763628072515429516363476748901015541870808321689641804540292451798338739561616608685181662252892783999278759284576164929778768743937990938293723542839082250030648433358656845153802482763818367616513648003893010863502000829700828432534932781697286837887778052508193102887711433816595382451243215809232988862945587151627383721535659406888335317414216550797533699685647073304213243800651793128592649157044369309420357544061189693859589541007090195782324532606380870091197442059925191816112091444306358376883790817545848888037763540702906589974674637803718632375814658482155499598993399532551707383415222075759191300485924464413167124838232395889076081927846888867611406244924557658870068806920563699057335735998419145931456615759407989904684580750313958106671333740546671975733888876653564738988245840259954796347575904408438360167965660442774403517387945973584493338815093985820759712789277411489318819959477802351598344782001211242300720344500836970676239232882851268533620996912351809993079402265610964580938947828099234143576704129394614241953356404277867261924573399532463933471753304782589282284623363480464760375909598235956217845618681048629968601661483069697948097641352413213024733166477855250314760660731059535393780962994778490937808283959727647567860783673133031372356651803001815429140784037522755696303947837873753605381820265385399126036742237427783082884247327023761228259611117320491649576680575992308)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [466244474975235,280503998199519558263157776,4035647521006957643,43390075096760826180770,26861305978377312973988,36749805773339696870699,422254882370997,4035647521002599893,82219146783089378804132087369641174256405589571071]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 13312 (Replay.Compact.unpack 512 13312 76856162837342406903785367739602434366144155796792197586342266140899148882837087240511681092627515333933831275329560589858408353692414697943024768378403780944574029820217018694192158270756985119163665269887545069089143645718757383217781773329030443797045191863690782246430142945348057987881508729465522924446614769458762376229111282147934559885474011310703816724057030145919805474812654539812058548628735217075553175013531500853075104727874283454797934105946645210421181565037800667642729312205216855919472186749634254319825266263650191901870909366884360488520408217335231343207639422863346037380094841313334369717660479730090464938709362850581228663029072631806542024442527694251149892314338450896068133952552947045079861540640688222444307853328209763016237867043225657727197278044349724830061174889097149810680412011333991649696826707517498786150381761030710388622389234522862590849648154235886423375448205263115837186454042795907192609067322327078738243133190258555706995736710842623044355149649973608769438839655814543718666267530875322244230155711013793789030257257818657246192306955967486127935182585170835541421887679830492238488091294085747605094685065606371103278433546095006127154277578000164653568940929168693977664768035135419467821074093048269897305576928572229235884829601059276599025036775731663419891451871976146146573226015007428191870019858097228513497975367511104682978221641797957292427130683435503929927958343394847190306441491435004221403605588878225271039526794816540351167280940568676809781552493535224074574953346163846122861980612223018205112025051048753733444504259942793269561557164446371082009519791879249441851196726992553541986337826453754505754470533628469184805664101365004595164508401504311406635150292962941793534200307960979111596484033637832911814155823390001381665921866906440795700784326933817383102297454450708336711460382690042638906432727863184219097514972407659007200409641999808828654682562418942984258457049338408881794218692280680303135569041129139150671502995542826768292267510842724641791367449024371365484483745150524456749802546776416347240034630828295931468802509575313846670639681708694723469937050162890330423642723851343440741543772707729717735783639377760438573714164539853940527182019605878362825158163966832007048357401228436441860830849926253412871724920133915567205211783990418300612227210892035526681804990576454390803046339107472685393166802573055886694521203426115219883181593941414492709795585752177782442520749304997780196685169189405834747998325012526580481878799381528325368823096659495259507967704233269867466715796405599696795475191712292209104299406641664168097508545622147507887807741233059364106852322260531576311021241589340769144123493612402257731243097445476271263101)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51544798915,42417764102,257216083947683718923894091596982040331,4035709085869455117,42413897560,45102348140,44028606393,1393962082617864601998055285579689788094399,51427706689320619957575762782606642778016091043473250068248575]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 13824 (Replay.Compact.unpack 512 13824 561549294208343821309674449624511513045244526712059444267237831981464309570029821902291772199380213339190594288197637041264834053316096920146699193025589356828352008428351063210954318647662706800233403236265337841146722791804656237948723254692578654608695017959099510027747982174541090476118613349503093856803095872463785368748042898109595364394031184104637783668689203292031844398456167447797198751714022336290705614665950093884918276449761121097621404298407563405981914868426292737545965377999234360390950355596801570249041094823756559501105379407579650142488094470239784835929428900365243412192789932880845457939481902483425788778078073987108215584683880771151348138469344992961686299299676618121837296835047915831600177583210998081443960917155925986949146835050403200452586502089948040002990027546339940978901795698651098805355933583283483141339641992807940753369046736500294452457726841121094753562970664037918641399855019981788735304140100260572197934767955077863729155107367713121540125923810951949730926982989859512312357160255948657189574186233675789880847354465659807362934241785713472932551511423702322111157779026416117226969734875476171327884619886911799349743946147696407296284123088656331257292261262479475383399900960676191483202785681244444176719160940529000963846443124536590539790864654527837481945049722052293358872811320197662441937705247353953400162981151578156261835832417541187495899343771517691350048068149522966479990447346845237111645301759065388635348823105450104006975901760038649808358781803878305139193448888261329884312837964013357068900342842912380001547688896509455726110938337473701394359290511759058597932539207844533541631932682948242190020130794587838852857895437431360082249392872729342856760270339157485343033072678639733875812745129343287035444297980986092980611820994963889468953524839299201861811779366536619692842572925988451567089117364550027626200002083105752898125832609467315108217134694350532925141881126242893568392205889035471132065260714675389592830887694251556093753778454225464958381535058441179731289258458990587985804520153114741686913832597151013469111232994208525424076828629098965312477096385880921964790068561641609749134923945468237090925762119671697583947748615183166434543962761896062017150828878983565707625075805393066133470637762182961180227570524473126915536740275455498668908969063072244633995376169940670905611209774595852388070755852533164663214824589311119292652512674272921628790958455247622157072028610348474719000397804553515456145231512328285356165747561654367278869117195545275419804026117128343448172556833908357690737559077467946042454377800329149556175690621237134681885231538475426313520096046482963839961232308122709474452226953787215613)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5191706,1030171,6338588,6141981,6010910,5748767,349653288302625,15301130277,354084891310351,466241253685523,466241253849365,48320395587,57178765711,41877944789,545374142708219,162184639849822091509509902315161827839]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 14336 (Replay.Compact.unpack 512 14336 19262749837395594186121721084111699677752822302168958087600040875574194135715586527899161537716881243902339094383655057225328344000291327245025828621028393944029896432219290627254757745663137532321519569955665848461927643671275978994258101991555426935842978953011698255898944871277448674213362178991154264518976306563344001602980003989491986039404861254377467817370904947346580088395425633224689788286135318630979106958155981469487943561864879281739301211090036613474455264190894575292889252893237987722352927655732338498015042961640930262513441091556467203914924244432277470312353442884441610430357653458367382866153386455577044255336030626671745744184031819765250430296450574401815881116782930319637032529967250068285839404366013854306282350788433708812896438904220600526133679957741949008770380282497765831962074809831684169311103356514421887917934949532948865189253271996066877550117735712237568506109065734176357790629192036121395453326283516457877676531440070294329051830761845891392273268013328243016121295900939406606212001368485272419146962759573676211063016690075229766857584566026018607720830479934559422980277925801822102787225304531294447322989445115464401505743069663552310556659302905578318516305367361201340775339700289067251644317224657789465802058136765837371195973658121091989953070224944268105950424311695446937868769109633867333126731870857374388688230852249085973503638961872059523497738274030616030884718150443362396721513536202224648673355680238603310211849573595793249009822508669333302725990111165719427772114879493803108786628038601623780008968181794716906619887098517861847020049656161846483318716110170155005954191532168492324229975824038760581170120954395831852293078465186868406002933215929073435976879526869398107520085748107338677014592319786659979868241963537827171131286976300084332633707031622764613672316972547665490923459620253552752872272552208219361263571102505398983728232527654429023080722692542012018767323600517966177037377927204695369645784919818897563797679516744224057148530474841207660528837733102334838421862083517405129987624981818918427241549041455362599904755966259953185735112677120646298361162227921047187904727945252228276436814141781989798028876032890134924325442678555416929242531480098184770403813260449731021793151583941728379444223891329385822577710117512183510720306838841087581308444053830912507439444062872847144334271685336165299111397323118169320953501593435028250757766904375448904453756067630365321358670493759889588195002009876635592578956483358090908737874135392465740278257023845752807286893074946550424408268031506762962022379280210975845659525953687221921654168940311345695679979925854364433466947962748221319418343109498856541410106287915656847787528073153293063966860141197499309900)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6175515,49666079521,369472686046006,510215544159107,510222791916522,637611154447617417133192472542548258956793414064978943]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 14848 (Replay.Compact.unpack 512 14848 20698041442333452352662480501043623969883327785288638612858777946411700481595818341652723047445791254385668394038112360957411965382588660017198987184496774929404093332083044375693900216668271933722349323609106702896004923129245512239932330421156733995941826102790782041763785903163405235695442018104718332133237887302896388923849422664132207384211172292145967921822496588452307866338440508163782411041508417002502680493099908377482329066531484475237766268736381506707117185138870267255524390902196031065834598101085547997757773964942840488067372289775786226904407063871624154828977284282624281907967532000932696707126899671369283041768292497465071010272165945767823294883944530887771750552424523564226260809405225371004092032913189854737200799922276038365889356535276721852753817730392294765781102396468277327598633968216655694588069427414018179569132487137402963263459185616000610090927992389047263795213066214566451456835854323027220913619328557124148557121807575929511064916712484266044566649267101504343724833177469112535636604393449556232519446711145131600190301811279233872991539016847781240509248609105323861734497221081148656144387769624945464276129600714715312134919152463009934242011809073297385966885012209208106550603711529070364829728274126365586885162633230436109726427049339710413358358477249968745367596071680981746880270221897821745527811920488575736894233837927883783126936729878191804928789557083740906037446010715893513241283005700127872397644090119074730834012306732667745727479652062304865598528445330110912918579444808643332884989726607658088959031966540161802251910944175042669289743891553952980575164201176071228076915073804286691555046432058194041578837472974873148564432588690312558738860648362364032838181674167813731181662611893109246247746893840024510020871984959487556242459970771985826031799333360593033778403394363770213514865945342502417180133747450435861553103173719150900928858446755961255870690782670877811697787808371905613319817218320811807773116392176109551655882707682317438100392604570284278831782083325887363381141704824513531156589421599935835055509787972788689347087067358930258587560557253696150315603687279215441250812620872688855961964135531116383055782823368893320543524670061257964810264143845838864252555722362005454688385038319012802015634244021802682158239909426294327558324281805508924842684659119271438931219857920519188501637116064249977708955214224556408944611436554235335541390784289864477535688038061446866030515179891388689731470239309384666042724205189142687509013946444868985490891776258494935177450407164981522343641590947854973999303363194339435563454439504177263104915443549792280003834310479536615933861936442522719505879800340051775325181)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15649]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 290 s26 15360 (Replay.Compact.unpack 290 15360 100909065605947285757044576575201712303977241770082469057955662732602358631514939367346754716904788098987154660294469720854947909753682941340708384359780028372921544695949556783122244871656818245979838991418707100613673632421896800111986364910781263567579553700287521340783169730598152175351592159390564907883989243020607656624896489648518159892888514824711621147873399434959957880809058362414859563167505036875552543142012639448368420896464882425374054316173629722136942654547022140980851881447642078368273625791484393255090161198476485330256449353405135179339380690292537088505298912209552066597490468788561840111822509261390169792128579592560131123422712597398984420419843695877693398700150147646342126110451462721030760618039898025414003481336638275664208871027616835490516559784888948366421470729254282751768971212271659956954608332682687206507066073447940313181064616107619677817572626565596271599443569421884142153313069410337850072596082810421208237827946138714787807431374849199253264694489106270166466191234149333803144654718239023675793183859038839741102785048299358855628914662185223850746651386819867363912964224180468060457927762315150459863731079197650972070876388610130779630290232830116325165861935300138351388520098459121873684810152989559662263167834084877233529465564322429837034319321526866222290196691481249004412056860807215776161805746921599577610216459268578525951134971674376335913443814392225504690916979569707491351435964294723725481450184748352275301624333026851606958749711357186143555125387561956846938253271228252228165443325)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem done (f : Nat → Bool) (c : Cert033556.Roots f) : False :=
  Replay.finish (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) (i:=15649) (by decide +kernel)
end Packed033556
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  exact Q7.Orbit033556.finishSet Packed033556.done z a b c d e len ⟨inj,adj⟩ sh hb hc hd he
