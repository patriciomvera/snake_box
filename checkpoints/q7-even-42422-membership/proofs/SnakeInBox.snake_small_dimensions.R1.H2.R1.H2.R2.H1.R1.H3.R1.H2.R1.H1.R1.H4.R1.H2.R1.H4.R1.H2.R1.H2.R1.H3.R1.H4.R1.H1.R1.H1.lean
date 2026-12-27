import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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

open Q7.Orbit112256 Cert112256



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s530017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135041812513980596) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 3383707) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 864777997927317534) (lf 68723570860077) (lf 68723570860077)) (lf 16443400389)) (node (node (lf 9597722763) (lf 70927023792191) (lf 9597722763) (lf 9597722763)) (node (lf 15369412773) (lf 113262784528456) (lf 15369412773) (lf 15369412773)) (node (lf 96111964126363120197550110) (lf 9371756733043346669614) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 876647)) (node (node (lf 113810124972175) (lf 3293443) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040452263) (lf 8855247882485865283600) (lf 16040452263) (lf 16040452263)) (node (lf 11953832472922519257092) (lf 9298086854736732602422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2056427)) (node (node (lf 1243022086335799300) (lf 3260741) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9002839869819446395028) (lf 9371729701549977747484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61029271330831) (lf 138546787385416) (lf 61029271330831) (lf 61029271330831)) (lf 140203773452463))) (node (node (node (lf 1138821) (lf 140204310323383) (lf 1138821) (lf 1138821)) (node (lf 105014166282395) (lf 783712100156727324) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 86869472444446) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 65426780905495)) (node (node (lf 42334217707533) (lf 140204310257855) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515685) (lf 1135020364117164099) (lf 1515685) (lf 1515685)) (node (lf 105015911243935) (lf 9371873826633658515502) (lf 105015911243935) (lf 105015911243935)) (lf 1892547)) (node (node (lf 18143082831885) (lf 3326223) (lf 18143082831885) (lf 18143082831885)) (node (lf 16174686381) (lf 864770298124697616) (lf 16174686381) (lf 16174686381)) (node (lf 126457663250626) (lf 8855364999165921312826) (lf 126457663250626) (lf 126457663250626)) (lf 110016382146554406048989228)) (node (node (lf 12282159251) (lf 3359067) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 864776896133988380) (lf 135802505322675) (lf 135802505322675)) (node (lf 8781650092566125297862) (lf 1080977167783559246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363565))) (node (node (node (lf 13221568645) (lf 17114816755) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 1080950779503992862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 9371729710346070769708) (lf 139101174472861) (lf 139101174472861)) (lf 1728667)) (node (node (lf 95118293049477) (lf 70927023743073) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259734666) (lf 8855139796094808195088) (lf 102266259734666) (lf 102266259734666)) (node (lf 70922862583841) (lf 9371810779537410097204) (lf 70922862583841) (lf 70922862583841)) (lf 16443547813)) (node (node (lf 114910844559503) (lf 3359007) (lf 114910844559503) (lf 114910844559503)) (node (lf 100617462112403) (lf 918813496874467344) (lf 100617462112403) (lf 100617462112403)) (node (lf 59928820162629) (lf 927847082797678656) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007368016167116)) (node (node (lf 1515669) (lf 3195245) (lf 1515669) (lf 1515669)) (node (lf 12953526455) (lf 9298086840443081441308) (lf 12953526455) (lf 12953526455)) (node (lf 62127843434513) (lf 138546787582048) (lf 62127843434513) (lf 62127843434513)) (lf 9445818464107210014896))) (node (node (node (lf 11208351879) (lf 141304224719069) (lf 11208351879) (lf 11208351879)) (node (lf 10805829789) (lf 927848738507571264) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211759) (lf 864785694508711980) (lf 35738356211759) (lf 35738356211759)) (lf 6510338127)) (node (node (lf 43432789811215) (lf 141304359002353) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218125) (lf 7527046280379342618640) (lf 15906218125) (lf 15906218125)) (node (lf 7121298999747529801888) (lf 7600923349557583544374) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9076870068535266164902)) (node (node (lf 3422724115) (lf 3195197) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447603) (lf 1143993478646005776) (lf 103916265447603) (lf 103916265447603)) (node (lf 130306155323533) (lf 1144019866925072448) (lf 130306155323533) (lf 130306155323533)) (lf 110621361578709332567638062)) (node (node (lf 33537319477269) (lf 3228021) (lf 33537319477269) (lf 33537319477269)) (node (lf 16845873339) (lf 9371729702649489375262) (lf 16845873339) (lf 16845873339)) (node (lf 101553901350691461164236816) (lf 1622086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16309182643)))) (node (node (node (node (lf 548869) (lf 69827109511255) (lf 548869) (lf 548869)) (node (lf 8117414157133615939732) (lf 3277185) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221912093) (lf 927828389891997726) (lf 35738221912093) (lf 35738221912093)) (lf 2007261)) (node (node (lf 1171595) (lf 141304358985967) (lf 1171595) (lf 1171595)) (node (lf 15503581351) (lf 112156629106723) (lf 15503581351) (lf 15503581351)) (node (lf 96114251527134608588390430) (lf 8855301942174068244526) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 942187)) (node (node (lf 113811198697611) (lf 3514795) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 6863008529720864587792) (lf 131403384938639) (lf 131403384938639)) (node (lf 15369609413) (lf 9298239977124063477814) (lf 15369609413) (lf 15369609413)) (lf 62129722712141)) (node (node (lf 1482901) (lf 3211591) (lf 1482901) (lf 1482901)) (node (lf 34638307680279) (lf 7527082315773431414812) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609573945543) (lf 1144046255204073544) (lf 122609573945543) (lf 122609573945543)) (lf 9372026984762366017710))) (node (node (node (lf 1204359) (lf 135805928259766) (lf 1204359) (lf 1204359)) (node (lf 105014166282383) (lf 1080949679992365084) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 9372026940224896368670) (lf 139101174472891) (lf 139101174472891)) (lf 761939)) (node (node (lf 81000834017446539126980612) (lf 9445881521099733975230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 1135039055815114787) (lf 1450121) (lf 1450121)) (node (lf 140200551833775) (lf 1080959576134516782) (lf 140200551833775) (lf 140200551833775)) (lf 1089999768121016514)) (node (node (lf 82209907356971112272592904) (lf 3227925) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8855301943827497320592) (lf 8855301925681393827856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1035941177349128326) (lf 9298239979323086733370) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104396091627)) (node (node (lf 100615985488019) (lf 3408225) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9298023790048298139676) (lf 105015642742935) (lf 105015642742935)) (node (lf 8781650092566125265038) (lf 1080977168320561230) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192074449))) (node (node (node (lf 11074183301) (lf 9372081034555501134010) (lf 11074183301) (lf 11074183301)) (node (lf 1318945) (lf 878307491996762156) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 8855247897879028072492) (lf 139100905906333) (lf 139100905906333)) (lf 9224371956932425629850)) (node (node (lf 6346382602072256233604) (lf 70926889590881) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128655344124042) (lf 6641539514444890226704) (lf 128655344124042) (lf 128655344124042)) (node (lf 106115691421857) (lf 9298077846437966217268) (lf 106115691421857) (lf 106115691421857)) (lf 7986864231)) (node (node (lf 114909770817677) (lf 3277089) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 927820694518611984) (lf 102816619585683) (lf 102816619585683)) (node (lf 59928551661581) (lf 9371873836529263165504) (lf 59928551661581) (lf 59928551661581)) (lf 9298226494919463764140)) (node (node (lf 3959676955) (lf 3342701) (lf 3959676955) (lf 3959676955)) (node (lf 1581241) (lf 9372026939125384740892) (lf 1581241) (lf 1581241)) (node (lf 62128917192781) (lf 1144046255204139120) (lf 62128917192781) (lf 62128917192781)) (lf 9445818463007429755056))) (node (node (node (lf 13356032135) (lf 141304224522429) (lf 13356032135) (lf 13356032135)) (node (lf 12953329823) (lf 1080969471201927232) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956079) (lf 927836086473392172) (lf 69823350956079) (lf 69823350956079)) (lf 139652943691934)) (node (node (lf 43433863667727) (lf 141304291885248) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 7084333429808762830864) (lf 103915460010125) (lf 103915460010125)) (node (lf 9445602264933327044768) (lf 9298023804341949300790) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16175145191)) (node (node (lf 12013707411) (lf 3326269) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 9297870667660967264284) (lf 103915996995733) (lf 103915996995733)) (node (lf 130306960629901) (lf 112156629106760) (lf 130306960629901) (lf 130306960629901)) (lf 132507192090831)) (node (node (lf 88521223397517) (lf 3162487) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 7600878300367170224158) (lf 12819325083) (lf 12819325083)) (node (lf 132505178579089) (lf 1998964) (lf 132505178579089) (lf 132505178579089)) (lf 13724936103172250681444)))) (node (node (node (node (lf 548871) (lf 69826975031351) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 878307490117713936) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 918821191845249054) (lf 68723570810925) (lf 68723570810925)) (lf 2007189)) (node (node (lf 1155085) (lf 141304358953151) (lf 1155085) (lf 1155085)) (node (lf 466993) (lf 113255469662243) (lf 466993) (lf 466993)) (node (lf 140200686117051) (lf 927837185985019950) (lf 140200686117051) (lf 140200686117051)) (lf 942115)) (node (node (lf 113811198828687) (lf 3260685) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477613) (lf 7600878292670588829712) (lf 4362477613) (lf 4362477613)) (node (lf 47834058006599) (lf 864793389479493690) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930661)) (node (node (lf 47832447049751) (lf 3342663) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091763) (lf 810733702887145500) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609573945487) (lf 1080976068271931468) (lf 122609573945487) (lf 122609573945487)) (lf 9372022478413690945710))) (node (node (node (lf 1597587) (lf 13872528070710259515496) (lf 1597587) (lf 1597587)) (node (lf 105014032031895) (lf 783713201077731358) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399599773) (lf 6715398563727063498796) (lf 103916399599773) (lf 103916399599773)) (lf 2056413)) (node (node (lf 112709673787531) (lf 2105473) (lf 112709673787531) (lf 112709673787531)) (node (lf 1908873) (lf 6346382602065745772560) (lf 1908873) (lf 1908873)) (node (lf 9371810785588751548590) (lf 1144009971320422446) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7852564549)) (node (node (lf 79724190736521) (lf 3162391) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225878454323) (lf 918813493921644560) (lf 63225878454323) (lf 63225878454323)) (node (lf 12101532530700077006856) (lf 105559559307328) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 132507057823949)) (node (node (lf 10134659209) (lf 3514795) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 1134992876326420508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750412365) (lf 1144027563506466894) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347177))) (node (node (node (lf 1105927) (lf 70926889492541) (lf 1105927) (lf 1105927)) (node (lf 35736342732817) (lf 1144009971319988270) (lf 35736342732817) (lf 35736342732817)) (node (lf 9298023808194401632412) (lf 8855256905078282829868) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8389369885)) (node (node (lf 7527046286980775231620) (lf 70926889394241) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685025453) (lf 7526983229984559317008) (lf 12685025453) (lf 12685025453)) (node (lf 141300197744801) (lf 9298086853637220974644) (lf 141300197744801) (lf 141300197744801)) (lf 16577798375)) (node (node (lf 6493974569610265067656) (lf 3162419) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1089971177462849682) (lf 9371873810140984098832) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130305886871749) (lf 1080969471202164800) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574767)) (node (node (lf 12550643867) (lf 3260783) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559987) (lf 9297933719155262193694) (lf 105016045559987) (lf 105016045559987)) (node (lf 53331750363153) (lf 1163278) (lf 53331750363153) (lf 53331750363153)) (lf 8255365235))) (node (node (node (lf 9731907719) (lf 9445872513900345131228) (lf 9731907719) (lf 9731907719)) (node (lf 106113677893777) (lf 1135012667535679552) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216705591) (lf 1080958476085887020) (lf 69823216705591) (lf 69823216705591)) (lf 12987084341976450695200)) (node (node (lf 81605370723245044590043146) (lf 3162371) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1433647) (lf 8855220860888101011472) (lf 1433647) (lf 1433647)) (node (lf 1614019) (lf 1135007169977581622) (lf 1614019) (lf 1614019)) (lf 7449976939)) (node (node (lf 14161436819) (lf 3277119) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 774704902646890524) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132620) (lf 1144026463994478664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192058031)) (node (node (lf 103914386186381) (lf 3277175) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 9371765731446508404766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1080978823360118928) (lf 13724936101522781798452)))) (node (node (node (node (lf 286739) (lf 113038991888536552793096246) (lf 286739) (lf 286739)) (node (lf 17044242358287) (lf 927820693310562320) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919687724) (lf 927828391100006430) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16443285653)) (node (node (lf 42333143932939) (lf 140204578889967) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515687) (lf 1080977167783411779) (lf 1515687) (lf 1515687)) (node (lf 140200686117039) (lf 927837187193028654) (lf 140200686117039) (lf 140200686117039)) (lf 1990885)) (node (node (lf 7600842271574581174410) (lf 3211535) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 9371765723749927010320) (lf 11879702673) (lf 11879702673)) (node (lf 98531217785703672605851654) (lf 918836583665827898) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 59930162339885)) (node (node (lf 10256777044238822162438) (lf 3211601) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 7084387479601361141788) (lf 135802505339063) (lf 135802505339063)) (node (lf 131406606491847) (lf 9372026965513663807564) (lf 131406606491847) (lf 131406606491847)) (lf 70926084202577))) (node (node (node (lf 4630618117) (lf 17114833147) (lf 4630618117) (lf 4630618117)) (node (lf 122608365592727) (lf 918821190502735902) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115557138589) (lf 7600842279266732589100) (lf 106115557138589) (lf 106115557138589)) (lf 2056415)) (node (node (lf 112709673787525) (lf 70927023841345) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550774923) (lf 702640711539064848) (lf 12550774923) (lf 12550774923)) (node (lf 9371806279240076607646) (lf 9297978767246163886132) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16443613413)) (node (node (lf 88520417992841) (lf 3293463) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031301390908245950482) (lf 7600977371862391160848) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15772278987) (lf 8855355995265201438784) (lf 15772278987) (lf 15772278987)) (lf 132507057627309)) (node (node (lf 1237129) (lf 3260771) (lf 1237129) (lf 1237129)) (node (lf 9076653868811560468630) (lf 918820093944234012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843434569) (lf 139646433427542) (lf 62127843434569) (lf 62127843434569)) (lf 132507057660081))) (node (node (node (lf 9597689991) (lf 139105067245805) (lf 9597689991) (lf 9597689991)) (node (lf 10625756967207516225564) (lf 1144016568389681187) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356244535) (lf 7600923344060025405484) (lf 35738356244535) (lf 35738356244535)) (lf 16980353229)) (node (node (lf 25839664226315) (lf 70926084087873) (lf 25839664226315) (lf 25839664226315)) (node (lf 11611185293) (lf 9297870661063897497616) (lf 11611185293) (lf 11611185293)) (node (lf 141300197728433) (lf 9298239976024551850036) (lf 141300197728433) (lf 141300197728433)) (lf 16040911015)) (node (node (lf 7674638256168252850312) (lf 3309875) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538661834773) (lf 1080943083460100112) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323589) (lf 1080969471739166784) (lf 130306155323589) (lf 130306155323589)) (lf 69826438094895)) (node (node (lf 12550627467) (lf 3457393) (lf 12550627467) (lf 12550627467)) (node (lf 12685107379) (lf 783713203023888414) (lf 12685107379) (lf 12685107379)) (node (lf 101553310987325458780586000) (lf 1458226) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16846348531))) (node (node (node (lf 1138699) (lf 9335178535360133824700) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 112155286896675) (lf 12148121765) (lf 12148121765)) (node (lf 34638307647519) (lf 9372026947921477763116) (lf 34638307647519) (lf 34638307647519)) (lf 876645)) (node (node (lf 87420906365063) (lf 3227907) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040468655) (lf 7084360451406527102992) (lf 16040468655) (lf 16040468655)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (lf 1941739)) (node (node (lf 1243008891726479364) (lf 3506497) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 134702859460757) (lf 774704905868115996) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028331806791) (lf 1135020364117164104) (lf 61028331806791) (lf 61028331806791)) (lf 140203773485263)) (node (node (lf 121506840682637) (lf 3449251) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 7600923336363444011038) (lf 35738222026781) (lf 35738222026781)) (lf 1728659) (lf 16980549861))))) (node (node (node (node (node (lf 90117) (lf 2023543) (lf 90117) (lf 90117)) (node (lf 121508719730829) (lf 3178881) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 9298023791147809767454) (lf 35738221977645) (lf 35738221977645)) (lf 14161584277)) (node (node (lf 10403029131) (lf 70927023726655) (lf 10403029131) (lf 10403029131)) (node (lf 1026919682631049348) (lf 13087014984) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 96114251527134608856891438) (lf 837765193034842158) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 942183)) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226767) (lf 810727105817378832) (lf 12819226767) (lf 12819226767)) (node (lf 97926681079912863791333380) (lf 9371873831031705026614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925323)) (node (node (lf 10537312403) (lf 3293509) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 6715425576528734748700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858300615) (lf 139646433230920) (lf 114912858300615) (lf 114912858300615)) (lf 131407143362735))) (node (node (node (lf 1204357) (lf 139654554599654) (lf 1204357) (lf 1204357)) (node (lf 88521357582479) (lf 878307490923020316) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187765) (lf 1144001175227203614) (lf 106115557187765) (lf 106115557187765)) (lf 12618104422856248672326)) (node (node (lf 42334217805837) (lf 140203773386943) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351817) (lf 1144027563506122787) (lf 1351817) (lf 1351817)) (node (lf 140200551866543) (lf 1080959575597514798) (lf 140200551866543) (lf 140200551866543)) (lf 1990891)) (node (node (lf 44531361898509) (lf 3457297) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460881) (lf 7527136352371890192400) (lf 12953460881) (lf 12953460881)) (node (lf 113263053914246) (lf 1080966172667281466) (lf 113263053914246) (lf 113263053914246)) (lf 110016824881924623630434348)) (node (node (lf 10671546503) (lf 3490139) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 864776896805077020) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191291231262545068174) (lf 113257751511118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107217))) (node (node (node (lf 10000375941) (lf 17114816747) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843104910) (lf 1144021518340046878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 7084360466799689891884) (lf 103915996946589) (lf 103915996946589)) (lf 2056395)) (node (node (lf 112710479093893) (lf 70927023743041) (lf 112710479093893) (lf 112710479093893)) (node (lf 128655344124076) (lf 9371648630159615164432) (lf 128655344124076) (lf 128655344124076)) (node (lf 70922862567457) (lf 927840484519903284) (lf 70922862567457) (lf 70922862567457)) (lf 15369543845)) (node (node (lf 88520417976457) (lf 3178785) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945179827) (lf 9298077826646756917264) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535388872717) (lf 8855365002464456196160) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167084)) (node (node (lf 1319049) (lf 3244397) (lf 1319049) (lf 1319049)) (node (lf 1515703) (lf 1134992876326535196) (lf 1515703) (lf 1515703)) (node (lf 53331750395977) (lf 139646433427552) (lf 53331750395977) (lf 53331750395977)) (lf 8892402629997261095088))) (node (node (node (lf 13355835527) (lf 141304224719037) (lf 13355835527) (lf 13355835527)) (node (lf 88521357631633) (lf 105558888153123) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356211743) (lf 9298023798844391161900) (lf 35738356211743) (lf 35738356211743)) (lf 17114587343)) (node (node (lf 43433863553039) (lf 141304359002305) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915728511117) (lf 8855211853688846254096) (lf 103915728511117) (lf 103915728511117)) (node (lf 9445602264933595545776) (lf 864791189785149494) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121098345)) (node (node (lf 3422740499) (lf 3244349) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 6420178592157042720796) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306960629957) (lf 9372081002112122585152) (lf 130306960629957) (lf 130306960629957)) (lf 110621361578709332299202606)) (node (node (lf 33537319477261) (lf 3277173) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325107) (lf 810734799177547806) (lf 12819325107) (lf 12819325107)) (node (lf 132505178595533) (lf 1704016) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)))) (node (node (node (node (lf 90119) (lf 69827109511223) (lf 90119) (lf 90119)) (node (lf 8117414157133615939724) (lf 3309953) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 86867861635102) (lf 68723839311917) (lf 68723839311917)) (lf 1810581)) (node (node (lf 13624270987) (lf 141304358985919) (lf 13624270987) (lf 13624270987)) (node (lf 12282290311) (lf 112156629106755) (lf 12282290311) (lf 12282290311)) (node (lf 96114251522628260181950494) (lf 9298023799943902789678) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 876611)) (node (node (lf 96217938911367) (lf 3178765) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 7084369458605781860368) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758931077) (lf 9372026953419035902006) (lf 13758931077) (lf 13758931077)) (lf 68726792478797)) (node (node (lf 12147990677) (lf 3227975) (lf 12147990677) (lf 12147990677)) (node (lf 65425170161715) (lf 7600869292068403839004) (lf 65425170161715) (lf 65425170161715)) (node (lf 131405666967751) (lf 139646433427528) (lf 131405666967751) (lf 131405666967751)) (lf 8855513644349823500462))) (node (node (node (lf 1597575) (lf 139654554501302) (lf 1597575) (lf 1597575)) (node (lf 122606352326799) (lf 1080971123422527516) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665325) (lf 1144001175227400222) (lf 103916399665325) (lf 103916399665325)) (lf 104576584825608356753915930)) (node (node (lf 81000834017453136398098442) (lf 9445881521099197104318) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1908913) (lf 1144046259834699888) (lf 1908913) (lf 1908913)) (node (lf 140200551833759) (lf 9298239972726016966702) (lf 140200551833759) (lf 140200551833759)) (lf 1876069)) (node (node (lf 82209907429028706310520840) (lf 3277077) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 864770301345923088) (lf 1466419) (lf 1466419)) (node (lf 44535120453701) (lf 1144016568390189114) (lf 44535120453701) (lf 44535120453701)) (lf 132507057873101)) (node (node (lf 100615985488007) (lf 3440993) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 9371810766343270563868) (lf 135802505322663) (lf 135802505322663)) (node (lf 8781650092016033906830) (lf 9298239990318203011150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419363537))) (node (node (node (lf 13221666949) (lf 2072701) (lf 13221666949) (lf 13221666949)) (node (lf 35736342749213) (lf 107214061240366) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 9297969755648862617644) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6510321741)) (node (node (lf 7526974222789667537028) (lf 70926889590849) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 6715326490739862650896) (lf 1417261) (lf 1417261)) (node (lf 141300197744829) (lf 927840485727911988) (lf 141300197744829) (lf 141300197744829)) (lf 7449927751)) (node (node (lf 114910844559501) (lf 3293473) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213631667) (lf 8855364976076177129488) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724082885) (lf 105559559422016) (lf 114912724082885) (lf 114912724082885)) (lf 9298240007367613317292)) (node (node (lf 10671595675) (lf 3162479) (lf 10671595675) (lf 10671595675)) (node (lf 1531963) (lf 1144000075715772444) (lf 1531963) (lf 1531963)) (node (lf 53331750395921) (lf 9372081028500401651824) (lf 53331750395921) (lf 53331750395921)) (lf 1990771))) (node (node (node (lf 7305658333200028598407) (lf 139104664527069) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677910161) (lf 1080971125838446656) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956063) (lf 1135001672419442732) (lf 69823350956063) (lf 69823350956063)) (lf 70925010214945)) (node (node (lf 81604190059559036492267526) (lf 1157564759124345024) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 7527055287578597376016) (lf 130304812884133) (lf 130304812884133)) (node (lf 9445602263833815416992) (lf 9371810780636921724982) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16175145189)) (node (node (lf 14161191059) (lf 3162431) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460787) (lf 9371657643955939688476) (lf 134702859460787) (lf 134702859460787)) (node (lf 8707854109071898132676) (lf 1080976068271767624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192090799)) (node (node (lf 103914654638235) (lf 3211639) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845889723) (lf 819741999371829278) (lf 16845889723) (lf 16845889723)) (node (lf 131955422773452) (lf 2015350) (lf 131955422773452) (lf 131955422773452)) (lf 112434676557187077582389300)))) (node (node (node (node (lf 155659) (lf 113039213253971786519593046) (lf 155659) (lf 155659)) (node (lf 18144022421519) (lf 918813493921603600) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 8855355976573503766558) (lf 68723570810909) (lf 68723570810909)) (lf 16443482309)) (node (node (lf 24740152582155) (lf 141304358887647) (lf 24740152582155) (lf 24740152582155)) (node (lf 466953) (lf 113256140750883) (lf 466953) (lf 466953)) (node (lf 106115691372719) (lf 1144009971320029230) (lf 106115691372719) (lf 106115691372719)) (lf 106994141370981130044981282)) (node (node (lf 6420178585566483398790) (lf 3293453) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 819734303461523472) (lf 7583703057) (lf 7583703057)) (node (lf 43435608825863) (lf 8855301948771138011194) (lf 43435608825863) (lf 43435608825863)) (lf 62129722662989)) (node (node (lf 10256632915856606773254) (lf 3375433) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405666967695) (lf 112158239883340) (lf 131405666967695) (lf 131405666967695)) (lf 1974385))) (node (node (node (lf 873778601320824964) (lf 13872496543863466164280) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 105014032031887) (lf 864777994168983582) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 6862972516317008347180) (lf 139100906021037) (lf 139100906021037)) (lf 1810587)) (node (node (lf 95118293049483) (lf 70927023841401) (lf 95118293049483) (lf 95118293049483)) (node (lf 8560118009300832780424) (lf 6420169578360718196752) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9371810785588751548574) (lf 9372080992216517935150) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15906709733)) (node (node (lf 88520417992845) (lf 3211543) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284424723) (lf 927820693310603280) (lf 32439284424723) (lf 32439284424723)) (node (lf 13893214411) (lf 1080969471201968192) (lf 13893214411) (lf 13893214411)) (lf 132507057823917)) (node (node (lf 12416376981) (lf 3162467) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 1144000075715379228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62127843434573) (lf 9372081009808703979598) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721))) (node (node (node (lf 1543626759) (lf 68727329366077) (lf 1543626759) (lf 1543626759)) (node (lf 53328528777233) (lf 1135006070465912884) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298010295745849426076) (lf 7084387488397454164012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1810637)) (node (node (lf 7527046286980976582788) (lf 70926621089889) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686285) (lf 7600770206279531741200) (lf 11879686285) (lf 11879686285)) (node (lf 106115557171361) (lf 98964100350004) (lf 106115557171361) (lf 106115557171361)) (lf 15638257863)) (node (node (lf 7674566190327676371080) (lf 3195187) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376486105234) (lf 1080943082923098128) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 112713566560397) (lf 105561170116672) (lf 112713566560397) (lf 112713566560397)) (lf 62129856700463)) (node (node (lf 10671579283) (lf 3285391) (lf 10671579283) (lf 10671579283)) (node (lf 12819341499) (lf 6715398556030482104350) (lf 12819341499) (lf 12819341499)) (node (lf 62127843385361) (lf 1212436) (lf 62127843385361) (lf 62127843385361)) (lf 7986896947))) (node (node (node (lf 9731907717) (lf 9445872513900345131196) (lf 9731907717) (lf 9731907717)) (node (lf 12953329809) (lf 1135014321366990912) (lf 12953329809) (lf 12953329809)) (node (lf 34638576082975) (lf 94566053838892) (lf 34638576082975) (lf 34638576082975)) (lf 12987084341976450596896)) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61027123585039) (lf 783705508053106704) (lf 61027123585039) (lf 61027123585039)) (node (lf 1630403) (lf 1144014369366540342) (lf 1630403) (lf 1630403)) (lf 16040960235)) (node (node (lf 7748434236364146507923) (lf 3309887) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 7527046286976412385308) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854107422429315212) (lf 113256140750920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735759)) (node (node (lf 88521223348365) (lf 3309943) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (lf 131955422773392) (lf 13724936103172250566708)))) (node (node (node (node (lf 548883) (lf 113039213253971785714155574) (lf 548883) (lf 548883)) (node (lf 34636696838159) (lf 927848735286345744) (lf 34636696838159) (lf 34636696838159)) (node (lf 95509714830349899919687708) (lf 8855364983772758523934) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1098999269451923604)) (node (node (lf 42334217674763) (lf 140204578889919) (lf 42334217674763) (lf 42334217674763)) (node (lf 1368201) (lf 1080977173353726030) (lf 1368201) (lf 1368201)) (node (lf 140200686117023) (lf 8855364992568851546158) (lf 140200686117023) (lf 140200686117023)) (lf 1876163)) (node (node (lf 7600842271574581174406) (lf 3244303) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 7527109330774125920272) (lf 16174686383) (lf 16174686383)) (node (lf 98531217821732469624815622) (lf 927843783054786618) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68726792233005)) (node (node (lf 10256777044239291965446) (lf 3244369) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 864776895194464284) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609439662223) (lf 1135019264605880396) (lf 122609439662223) (lf 122609439662223)) (lf 70926084186193))) (node (node (node (lf 4630683653) (lf 16980599027) (lf 4630683653) (lf 4630683653)) (node (lf 122608365592719) (lf 918821190502998046) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 783720899605282860) (lf 139101174472885) (lf 139101174472885)) (lf 1826971)) (node (node (lf 95118293082253) (lf 70927023808625) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772115117) (lf 7526974222785304559632) (lf 15772115117) (lf 15772115117)) (node (lf 1581121) (lf 864790090944610356) (lf 1581121) (lf 1581121)) (lf 15906676933)) (node (node (lf 114908697059465) (lf 3326231) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031319405306755432466) (lf 918813494592765968) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 13893197963) (lf 918839885153534016) (lf 13893197963) (lf 13893197963)) (lf 139104127590605)) (node (node (lf 1515671) (lf 3309923) (lf 1515671) (lf 1515671)) (node (lf 8120639543) (lf 927827291588378652) (lf 8120639543) (lf 8120639543)) (node (lf 44535523123217) (lf 131949449314400) (lf 44535523123217) (lf 44535523123217)) (lf 141303419314385))) (node (node (node (lf 10134560903) (lf 139105067245757) (lf 10134560903) (lf 10134560903)) (node (lf 87046201075363972919820304) (lf 107215269199936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244527) (lf 864785692227010604) (lf 35738356244527) (lf 35738356244527)) (lf 14832738461)) (node (node (lf 43431850270731) (lf 116061638510497148659695680) (lf 43431850270731) (lf 43431850270731)) (node (lf 15906218149) (lf 9371657637358869921808) (lf 15906218149) (lf 15906218149)) (node (lf 141300197728417) (lf 1144013269855305780) (lf 141300197728417) (lf 141300197728417)) (lf 16577781959)) (node (node (lf 7674638256168252833928) (lf 3326259) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325524299827) (lf 9298239956233342550032) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912724033677) (lf 9298239982621621616704) (lf 114912724033677) (lf 114912724033677)) (lf 110621361578709332567834702)) (node (node (lf 6862900449933387776138) (lf 3482023) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399648923) (lf 8855220868584682405918) (lf 103916399648923) (lf 103916399648923)) (node (lf 101553901283135817486237712) (lf 1540156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577880275))) (node (node (node (lf 1006739467) (lf 9445872510601273245884) (lf 1006739467) (lf 1006739467)) (node (lf 11611185285) (lf 112155286896707) (lf 11611185285) (lf 11611185285)) (node (lf 69823216672815) (lf 1144008871808794668) (lf 69823216672815) (lf 69823216672815)) (lf 942181)) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 7527082309176361648144) (lf 131403519221903) (lf 131403519221903)) (node (lf 55530505183301) (lf 927841584568451126) (lf 55530505183301) (lf 55530505183301)) (lf 16846282987)) (node (node (lf 1243022086335799314) (lf 3178821) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 6936804533563976614036) (lf 9297933718055750565916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523106831) (lf 1144027563506122824) (lf 44535523106831) (lf 44535523106831)) (lf 140203773485231)) (node (node (lf 121508719763613) (lf 3187075) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 864777995645616158) (lf 68723839311931) (lf 68723839311931)) (lf 1728709) (lf 139104664461493))))) (node (node (node (node (node (lf 155653) (lf 66528440377431) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 3211649) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 9371810767442782191646) (lf 35738221977629) (lf 35738221977629)) (lf 16443400341)) (node (node (lf 1155211) (lf 69826975227967) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 13087211592) (lf 12282355879) (lf 12282355879)) (node (lf 96114251527134608856891422) (lf 7600923345159537033262) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 843843)) (node (node (lf 96217938911371) (lf 3326211) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040583343) (lf 9297969740255699828752) (lf 16040583343) (lf 16040583343)) (node (lf 11953940559313576148996) (lf 1080963973644025910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1941613)) (node (node (lf 10537312389) (lf 3342661) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131405666967755) (lf 131949449314376) (lf 131405666967755) (lf 131405666967755)) (lf 140203773255855))) (node (node (node (lf 1597573) (lf 1144050111280365750) (lf 1597573) (lf 1597573)) (node (lf 105014166282391) (lf 927827290380066844) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557187757) (lf 1080950780041494558) (lf 106115557187757) (lf 106115557187757)) (lf 12618104422856248573974)) (node (node (lf 80999653353768227677749252) (lf 9445881521099734106334) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1908901) (lf 1144027568137027662) (lf 1908901) (lf 1908901)) (node (lf 140200551866527) (lf 1135002771931267118) (lf 140200551866527) (lf 140200551866527)) (lf 1925315)) (node (node (lf 44532435656719) (lf 3178773) (lf 44532435656719) (lf 44532435656719)) (node (lf 16174817457) (lf 7600923328666862616592) (lf 16174817457) (lf 16174817457)) (node (lf 1035941177349128326) (lf 102262635233338) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110016824868412175078228012)) (node (node (lf 12282224791) (lf 3318163) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 8855301932278463594524) (lf 135801968418983) (lf 135801968418983)) (node (lf 8781587041621250719886) (lf 1135020364117311566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192107185))) (node (node (node (lf 11074117765) (lf 17114816699) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843072142) (lf 864785690750451747) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 7527082324569524437036) (lf 139100905971885) (lf 139100905971885)) (lf 1663131)) (node (node (lf 112711552835717) (lf 70927023611969) (lf 112711552835717) (lf 112711552835717)) (node (lf 128654538801290) (lf 6346391609265000529936) (lf 128654538801290) (lf 128654538801290)) (node (lf 96718788228421268288241696) (lf 1135006070465953844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9003074085041038983332)) (node (node (lf 114908697043081) (lf 3211553) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 9371864802941729341456) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928820162573) (lf 927847084408291392) (lf 59928820162573) (lf 59928820162573)) (lf 8855504637150434525356)) (node (node (lf 1515681) (lf 3260781) (lf 1515681) (lf 1515681)) (node (lf 12953526453) (lf 1144000075715493916) (lf 12953526453) (lf 12953526453)) (node (lf 62127843418185) (lf 1144052852273938528) (lf 62127843418185) (lf 62127843418185)) (lf 9445818464107209818288))) (node (node (node (lf 11208417415) (lf 141304224653533) (lf 11208417415) (lf 11208417415)) (node (lf 106113677910173) (lf 107215269396544) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823350956087) (lf 9371810775139363586092) (lf 69823350956087) (lf 69823350956087)) (lf 14966972575)) (node (node (lf 25840603750411) (lf 141304358904001) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812916909) (lf 9297933711458680799248) (lf 130304812916909) (lf 130304812916909)) (node (lf 9445602264933595545760) (lf 864791190456238134) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584161865)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 7084261378811794538524) (lf 134702591025331) (lf 134702591025331)) (node (lf 121509793800333) (lf 927853678659469384) (lf 121509793800333) (lf 121509793800333)) (lf 110621361574202983892762670)) (node (node (lf 33537050976269) (lf 3309941) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911276699) (lf 9297969747952281223198) (lf 105015911276699) (lf 105015911276699)) (node (lf 114912858316945) (lf 1933420) (lf 114912858316945) (lf 114912858316945)) (lf 68727329415221)))) (node (node (node (node (lf 155655) (lf 66528440148023) (lf 155655) (lf 155655)) (node (lf 8117414155484147122316) (lf 702640709056036880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 1080950779504295966) (lf 68723839311901) (lf 68723839311901)) (lf 2007237)) (node (node (lf 1269899) (lf 141304358953199) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 1080976068271767619) (lf 15503646887) (lf 15503646887)) (node (lf 106115691405487) (lf 9371810776238875213870) (lf 106115691405487) (lf 106115691405487)) (lf 876579)) (node (node (lf 113810124955783) (lf 3195149) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715618958) (lf 819734301850910736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1026932878448541828) (lf 1144014369366933558) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 68726792478765)) (node (node (lf 1237015) (lf 3260743) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 810733701276532764) (lf 65424633258007) (lf 65424633258007)) (node (lf 114912858267791) (lf 927853679867445324) (lf 114912858267791) (lf 114912858267791)) (lf 9372026984762365821102))) (node (node (node (lf 1204363) (lf 1144050111280365750) (lf 1204363) (lf 1204363)) (node (lf 122608365609119) (lf 1144000075715076124) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 9372080983420424912926) (lf 103916399665309) (lf 103916399665309)) (lf 1827037)) (node (node (lf 81000834017453136196747268) (lf 9445881518900173848766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515657) (lf 139646433427491) (lf 1515657) (lf 1515657)) (node (lf 140200551768223) (lf 9372026949020989390894) (lf 140200551768223) (lf 140200551768223)) (lf 7852630117)) (node (node (lf 82209907429036952849072136) (lf 3293461) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 32439284441139) (lf 9298023783451228373008) (lf 32439284441139) (lf 32439284441139)) (node (lf 12101532530700077023300) (lf 918839882200711232) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 132507057873069)) (node (node (lf 819742003734659206) (lf 3473761) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 918820090991411228) (lf 135802505322647) (lf 135802505322647)) (node (lf 1712209) (lf 9372026966613175435342) (lf 1712209) (lf 1712209)) (lf 141303419363505))) (node (node (node (lf 13221798021) (lf 70926889558125) (lf 13221798021) (lf 13221798021)) (node (lf 53328528793629) (lf 927848737299611694) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 7084369473998944649260) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8389402717)) (node (node (lf 7527046280383705464964) (lf 70926889525345) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59927477723149) (lf 7084261372214724771856) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691389089) (lf 8855364995867386429492) (lf 106115691389089) (lf 106115691389089)) (lf 7986798663)) (node (node (lf 114909770817673) (lf 3326241) (lf 114909770817673) (lf 114909770817673)) (node (lf 837769598330101906) (lf 927820696129224720) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 130306155323595) (lf 1135012667535835200) (lf 130306155323595) (lf 130306155323595)) (lf 1957999)) (node (node (lf 10537361555) (lf 3211631) (lf 10537361555) (lf 10537361555)) (node (lf 34638710399027) (lf 6420241643651337650206) (lf 34638710399027) (lf 34638710399027)) (node (lf 62127843418129) (lf 1144052852273938552) (lf 62127843418129) (lf 62127843418129)) (lf 7986913395))) (node (node (node (lf 1122313) (lf 139104664527037) (lf 1122313) (lf 1122313)) (node (lf 10805813393) (lf 107215269593152) (lf 10805813393) (lf 10805813393)) (node (lf 34638576148527) (lf 8855355984270085161004) (lf 34638576148527) (lf 34638576148527)) (lf 12987084341976450695248)) (node (node (lf 81605370651179753903570950) (lf 141304291786944) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 7600842263873569800208) (lf 130304812884109) (lf 130304812884109)) (node (lf 565315) (lf 927841584031531062) (lf 565315) (lf 565315)) (lf 131957033582820)) (node (node (lf 12013723795) (lf 3211583) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 6420241642551826022428) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 112158239719496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203907735783)) (node (node (lf 86322065875085) (lf 3228023) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824091) (lf 8855256897381701435422) (lf 12550824091) (lf 12550824091)) (node (lf 114912791199888) (lf 2097280) (lf 114912791199888) (lf 114912791199888)) (lf 13724936103172250681396)))) (node (node (node (node (lf 286731) (lf 113039213253971786519593014) (lf 286731) (lf 286731)) (node (lf 34636831121431) (lf 918841536031588368) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 9371864810638310735902) (lf 68723570745373) (lf 68723570745373)) (lf 14832672917)) (node (node (lf 42332338626571) (lf 141304358887615) (lf 42332338626571) (lf 42332338626571)) (node (lf 1368229) (lf 113262784675918) (lf 1368229) (lf 1368229)) (node (lf 140200686117047) (lf 8855355985369596788782) (lf 140200686117047) (lf 140200686117047)) (lf 1892581)) (node (node (lf 7600770206283894702214) (lf 3326221) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 8855256889685120040976) (lf 11879702701) (lf 11879702701)) (node (lf 47833655336967) (lf 9298023806540972556346) (lf 47833655336967) (lf 47833655336967)) (lf 68727060930605)) (node (node (lf 10256777031044682629126) (lf 3424585) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669491) (lf 9371756723147742019612) (lf 135802102669491) (lf 135802102669491)) (node (lf 113813078204559) (lf 1144026463994642508) (lf 113813078204559) (lf 113813078204559)) (lf 70926084202605))) (node (node (node (lf 1089541) (lf 13872528070710259417144) (lf 1089541) (lf 1089541)) (node (lf 105014031999119) (lf 878307491057238046) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021021) (lf 7084333445201925619756) (lf 139100906021021) (lf 139100906021021)) (lf 1827027)) (node (node (lf 86321394720901) (lf 70927023841393) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550791341) (lf 6641530507245635469328) (lf 12550791341) (lf 12550791341)) (node (lf 9371810785588751483038) (lf 819754093999734836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16443580645)) (node (node (lf 97316511015053) (lf 3227927) (lf 97316511015053) (lf 97316511015053)) (node (lf 92484965266054652776169490) (lf 79171280240656) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15772262603) (lf 1135012667535720512) (lf 15772262603) (lf 15772262603)) (lf 139104396091597)) (node (node (lf 1237141) (lf 3195235) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925142) (lf 7600977378459460927516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 44535523155985) (lf 139646433230934) (lf 44535523155985) (lf 44535523155985)) (lf 141303419347153))) (node (node (node (lf 4764852231) (lf 141304224768245) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293661) (lf 864793387331960867) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 864785691287486508) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2072797)) (node (node (lf 1171471) (lf 70926621089857) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 711647912404434960) (lf 15906250925) (lf 15906250925)) (node (lf 141300197728441) (lf 1135006070466150452) (lf 141300197728441) (lf 141300197728441)) (lf 16577847527)) (node (node (lf 7674638247921714299016) (lf 3227955) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1089973376620322962) (lf 1134986279256850448) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 130305886871693) (lf 1135012667535917120) (lf 130305886871693) (lf 130305886871693)) (lf 69826438324303)) (node (node (lf 10671579275) (lf 3309935) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 7084333437505344225310) (lf 105016045559963) (lf 105016045559963)) (node (lf 62128917192721) (lf 1228822) (lf 62128917192721) (lf 62128917192721)) (lf 16577896691))) (node (node (node (lf 1122437) (lf 9445872513900345000124) (lf 1122437) (lf 1122437)) (node (lf 864779649745649808) (lf 1144019866924613667) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 69823216705583) (lf 1144008871808598060) (lf 69823216705583) (lf 69823216705583)) (lf 12987084341976316379168)) (node (node (lf 81605370723245044522893318) (lf 3195139) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819243183) (lf 9297942718657935556624) (lf 12819243183) (lf 12819243183)) (node (lf 1663171) (lf 918834385984782390) (lf 1663171) (lf 1663171)) (lf 16846266603)) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 7600833263271384809500) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898083468) (lf 1080977167783411784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203907735727)) (node (node (lf 103914654638229) (lf 3342711) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026805) (lf 864777994706092062) (lf 35738222026805) (lf 35738222026805)) (lf 131955422757008) (lf 16980549875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113039213249465437307715638) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 107212048367632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 95509714830349899919622172) (lf 9298086841542593069086) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 65426781003799)) (node (node (lf 24740152582149) (lf 140204310388959) (lf 24740152582149) (lf 24740152582149)) (node (lf 1908903) (lf 113257751363619) (lf 1908903) (lf 1908903)) (node (lf 105015911309487) (lf 927837188803641390) (lf 105015911309487) (lf 105015911309487)) (lf 1925351)) (node (node (lf 7600842271574514024582) (lf 3260687) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460909) (lf 7600896307069098344464) (lf 12953460909) (lf 12953460909)) (node (lf 98531217821735768159698950) (lf 102261024423994) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110016824881924623630630988)) (node (node (lf 84023517546408279781031942) (lf 3260753) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 7527136358968959959068) (lf 105015642841255) (lf 105015642841255)) (node (lf 131405532684431) (lf 1144026463994839116) (lf 131405532684431) (lf 131405532684431)) (lf 111225898279995991730552880))) (node (node (node (lf 9463472261) (lf 16980599019) (lf 9463472261) (lf 9463472261)) (node (lf 7010483411371519295630) (lf 927828389891694622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 8855220876281263800364) (lf 106115557073053) (lf 106115557073053)) (lf 1728715)) (node (node (lf 112710479126669) (lf 70927023808609) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791307) (lf 7600761199080276983824) (lf 12550791307) (lf 12550791307)) (node (lf 35738356260897) (lf 864790092555223092) (lf 35738356260897) (lf 35738356260897)) (lf 15906676901)) (node (node (lf 97317584773263) (lf 3391773) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319406406267060242) (lf 918813495263854608) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8634004080183119200394) (lf 9298077853035035983936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307497500845)) (node (node (lf 1319061) (lf 3342691) (lf 1319061) (lf 1319061)) (node (lf 8120639541) (lf 8855364982673246896156) (lf 8120639541) (lf 8120639541)) (node (lf 62128917192783) (lf 1135039055815114848) (lf 62128917192783) (lf 62128917192783)) (lf 141303419117745))) (node (node (node (lf 13355786375) (lf 139105067180221) (lf 13355786375) (lf 13355786375)) (node (lf 10625756967207516225552) (lf 918839882200645667) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244511) (lf 864785692898099244) (lf 35738356244511) (lf 35738356244511)) (lf 16980353181)) (node (node (lf 25839664226311) (lf 116061638510497148122693696) (lf 25839664226311) (lf 25839664226311)) (node (lf 12684992653) (lf 6420241635954756255760) (lf 12684992653) (lf 12684992653)) (node (lf 141300197695649) (lf 8855274924974350483510) (lf 141300197695649) (lf 141300197695649)) (lf 16577781927)) (node (node (lf 1204243) (lf 3506491) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 9372026932528314974224) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960662733) (lf 9372026958916594040896) (lf 130306960662733) (lf 130306960662733)) (lf 110621361578709332567834670)) (node (node (lf 1286173) (lf 3178869) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 783713204634501150) (lf 138001394393267) (lf 138001394393267)) (node (lf 101553901350691461298487312) (lf 1556542) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577880243))) (node (node (node (lf 1812062219) (lf 2089087) (lf 1812062219) (lf 1812062219)) (node (lf 15369347237) (lf 112163272884296) (lf 15369347237) (lf 15369347237)) (node (lf 69823216672799) (lf 6715425586424339398702) (lf 69823216672799) (lf 69823216672799)) (lf 827459)) (node (node (lf 113809185431687) (lf 3260675) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819226791) (lf 810727103535677456) (lf 12819226791) (lf 12819226791)) (node (lf 42336097181701) (lf 927841585239539766) (lf 42336097181701) (lf 42336097181701)) (lf 16040943819)) (node (node (lf 1243022085866012676) (lf 3195205) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028331806735) (lf 131948912312392) (lf 61028331806735) (lf 61028331806735)) (lf 131407411798191)) (node (node (lf 103914386137229) (lf 3219847) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504349) (lf 864777996316704798) (lf 33539064504349) (lf 33539064504349)) (lf 2007251) (lf 16980549813))))) (node (node (node (node (node (lf 286725) (lf 66528440377399) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 3244417) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 918821190503039006) (lf 68723839311925) (lf 68723839311925)) (lf 1810629)) (node (node (lf 13624254603) (lf 141304358985975) (lf 13624254603) (lf 13624254603)) (node (lf 11745419399) (lf 927853678659469347) (lf 11745419399) (lf 11745419399)) (node (lf 96114251527134608856825886) (lf 864786792409727022) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 843811)) (node (node (lf 113810124955787) (lf 3350935) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040452239) (lf 9371756716550672252944) (lf 16040452239) (lf 16040452239)) (node (lf 11953940561512599404548) (lf 1144014369366736950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 68727060930667)) (node (node (lf 1286293) (lf 3162439) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 810733699665920028) (lf 1499191) (lf 1499191)) (node (lf 114912858300559) (lf 1135039055815114824) (lf 114912858300559) (lf 114912858300559)) (lf 9372026984762366017742))) (node (node (node (lf 1138823) (lf 139654554599606) (lf 1138823) (lf 1138823)) (node (lf 122606352326807) (lf 927848736091652124) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187741) (lf 9298239963929923944478) (lf 106115557187741) (lf 106115557187741)) (lf 778333)) (node (node (lf 81000833945388945089052676) (lf 9445881521099734106302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 6443155491) (lf 1515697) (lf 1515697)) (node (lf 105015642808479) (lf 1144009971320225838) (lf 105015642808479) (lf 105015642808479)) (lf 1990851)) (node (node (lf 44532435656717) (lf 3195157) (lf 44532435656717) (lf 44532435656717)) (node (lf 16174686353) (lf 864770299735310352) (lf 16174686353) (lf 16174686353)) (node (lf 126457193447558) (lf 1144016568389992506) (lf 126457193447558) (lf 126457193447558)) (lf 110016824881924623227781164)) (node (node (lf 12282159239) (lf 3375457) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418967) (lf 864776898415689756) (lf 135801968418967) (lf 135801968418967)) (node (lf 8781650092566125297806) (lf 1144027563506270286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419363561))) (node (node (node (lf 13221601413) (lf 16846315707) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 864785690951942188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 810742497369554988) (lf 139100905971869) (lf 139100905971869)) (lf 2056347)) (node (node (lf 112711552966797) (lf 70926889590897) (lf 112711552966797) (lf 112711552966797)) (node (lf 128655344107658) (lf 6420178585559972954128) (lf 128655344107658) (lf 128655344107658)) (node (lf 96718788228421268288176160) (lf 1144013269854912564) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1892455)) (node (node (lf 97317584773261) (lf 3244321) (lf 97317584773261) (lf 97317584773261)) (node (lf 133603213615283) (lf 927820693847523344) (lf 133603213615283) (lf 133603213615283)) (node (lf 59929625468997) (lf 9298086860234290741312) (lf 59929625468997) (lf 59929625468997)) (lf 9298240007368015970476)) (node (node (lf 828750302433935496) (lf 3309933) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515701) (lf 9298239962830412316700) (lf 1515701) (lf 1515701)) (node (lf 44535388905489) (lf 1135039055815180400) (lf 44535388905489) (lf 44535388905489)) (lf 9445818464106941382832))) (node (node (node (lf 13355901063) (lf 141304224653501) (lf 13355901063) (lf 13355901063)) (node (lf 10805829777) (lf 1080969471201902627) (lf 10805829777) (lf 10805829777)) (node (lf 35738356146207) (lf 918828887084433452) (lf 35738356146207) (lf 35738356146207)) (lf 17114587295)) (node (node (lf 43432789794827) (lf 141304291885296) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304007577741) (lf 6641611572038928285712) (lf 130304007577741) (lf 130304007577741)) (node (lf 9445602264933595480224) (lf 864791192066850870) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121032777)) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 7600770212876601507868) (lf 103915996995749) (lf 103915996995749)) (node (lf 130305886822541) (lf 112155958018120) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735787)) (node (node (lf 85837127663781805736280076) (lf 3342709) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610995) (lf 7527091324072197799966) (lf 138001528610995) (lf 138001528610995)) (node (lf 132505178595473) (lf 1949806) (lf 132505178595473) (lf 132505178595473)) (lf 68727597867061)))) (node (node (node (node (lf 286727) (lf 65428660084791) (lf 286727) (lf 286727)) (node (lf 8117414157133615890572) (lf 878288798419763216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33538661785629) (lf 1134993975838048286) (lf 33538661785629) (lf 33538661785629)) (lf 1613973)) (node (node (lf 1663115) (lf 141304358953183) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652230) (lf 1080976073842098252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115691405471) (lf 918829986596061230) (lf 106115691405471) (lf 106115691405471)) (lf 942147)) (node (node (lf 113811198697607) (lf 3244301) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719377) (lf 7527091316375616405520) (lf 3288719377) (lf 3288719377)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (lf 59930564993069)) (node (node (lf 47830836371475) (lf 3293511) (lf 47830836371475) (lf 47830836371475)) (node (lf 65425170161687) (lf 8855247889082935050268) (lf 65425170161687) (lf 65425170161687)) (node (lf 131406606508239) (lf 8855365009061525962828) (lf 131406606508239) (lf 131406606508239)) (lf 9372026984762097385646))) (node (node (node (lf 1597579) (lf 70926621139061) (lf 1597579) (lf 1597579)) (node (lf 87421577519247) (lf 783713199668355102) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 6641611587432091074604) (lf 139100906021045) (lf 139100906021045)) (lf 1810635)) (node (node (lf 81000834017453136398098436) (lf 9408965512754617893054) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1908921) (lf 1144052852273938467) (lf 1908921) (lf 1908921)) (node (lf 7084410014100092207262) (lf 1135002771931463726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7315693637)) (node (node (lf 82209907429036952849055752) (lf 3326229) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 32439150206995) (lf 9371810759746200797200) (lf 32439150206995) (lf 32439150206995)) (node (lf 12101532530700077023240) (lf 927847081589669952) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 139104396091621)) (node (node (lf 10805764245) (lf 3490145) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 927827290380369948) (lf 135801968320663) (lf 135801968320663)) (node (lf 44535523156041) (lf 1135020364117508174) (lf 44535523156041) (lf 44535523156041)) (lf 132507191877809))) (node (node (node (lf 7231862348606289805445) (lf 70926889558077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793617) (lf 1144009971319816227) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808194401697948) (lf 7600878308063751618604) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510321693)) (node (node (lf 7527046286980976582794) (lf 70926889525313) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532865974057410572) (lf 711647910793822224) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 141300197744825) (lf 927840487338524724) (lf 141300197744825) (lf 141300197744825)) (lf 16040927463)) (node (node (lf 114910844690577) (lf 3506477) (lf 114910844690577) (lf 114910844690577)) (node (lf 1089973376620331187) (lf 9298086833846011674640) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912724082829) (lf 1144019866924793920) (lf 114912724082829) (lf 114912724082829)) (lf 62129856929839)) (node (node (lf 10537361547) (lf 3244399) (lf 10537361547) (lf 10537361547)) (node (lf 11585104751532957909018) (lf 7084324430306089467934) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62128917192777) (lf 1146892) (lf 62128917192777) (lf 62128917192777)) (lf 7852679219))) (node (node (node (lf 4899086345) (lf 139104127525053) (lf 4899086345) (lf 4899086345)) (node (lf 12953329821) (lf 1135012667535654947) (lf 12953329821) (lf 12953329821)) (node (lf 34638576148511) (lf 9298086849239174463532) (lf 34638576148511) (lf 34638576148511)) (lf 12986944728738600452128)) (node (node (lf 81605370723237347941498886) (lf 141304157569216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 783705506442493968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 581699) (lf 100062001168438) (lf 581699) (lf 581699)) (lf 1925227)) (node (node (lf 12013756563) (lf 3244351) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 7084324429206577840156) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 1135019264605519944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192058063)) (node (node (lf 103914386186389) (lf 3252619) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845856947) (lf 9297978755151535980574) (lf 16845856947) (lf 16845856947)) (lf 1080978823360118928) (lf 13724918087124272316468)))) (node (node (node (node (lf 548875) (lf 113039213253971786519461942) (lf 548875) (lf 548875)) (node (lf 34636831121423) (lf 927820693310300176) (lf 34636831121423) (lf 34636831121423)) (node (lf 95507501207548606221221916) (lf 927828390428917790) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16443482261)) (node (node (lf 24740957888523) (lf 141304358756543) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450151) (lf 1080977167783411747) (lf 1450151) (lf 1450151)) (node (lf 106115691307167) (lf 9371864819434403758126) (lf 106115691307167) (lf 106115691307167)) (lf 1925349)) (node (node (lf 7600842263877932630150) (lf 3162383) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953460911) (lf 9297978747454954586128) (lf 12953460911) (lf 12953460911)) (node (lf 56630687948871) (lf 9371810782835944980538) (lf 56630687948871) (lf 56630687948871)) (lf 62129722466349)) (node (node (lf 10256777044239291965458) (lf 3178833) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015777091735) (lf 7600878299267658596380) (lf 105015777091735) (lf 105015777091735)) (node (lf 131405532717199) (lf 1080976068808933452) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946257))) (node (node (node (lf 1409392645) (lf 13872528070710125199416) (lf 1409392645) (lf 1409392645)) (node (lf 122606218043535) (lf 107212987498526) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 7527055302971760164908) (lf 106115557138605) (lf 106115557138605)) (lf 1827019)) (node (node (lf 95117487743109) (lf 70927023841377) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016813) (lf 7084252365015470014480) (lf 15772016813) (lf 15772016813)) (node (lf 9371810785588483047582) (lf 819754096281436212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638241477)) (node (node (lf 114908697059469) (lf 3277079) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319406406334308386) (lf 1080943082922901520) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758980235) (lf 918839883542921280) (lf 13758980235) (lf 13758980235)) (lf 139104396091565)) (node (node (lf 1319063) (lf 3228003) (lf 1319063) (lf 1319063)) (node (lf 9076653869361651826838) (lf 918820092333621276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750412361) (lf 138546787582038) (lf 53331750412361) (lf 53331750412361)) (lf 141303419347121))) (node (node (node (lf 4764917767) (lf 141304224768189) (lf 4764917767) (lf 4764917767)) (node (lf 10625612834976808796176) (lf 878307492936286266) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (lf 1810589)) (node (node (lf 17043571204107) (lf 70926620958785) (lf 17043571204107) (lf 17043571204107)) (node (lf 12684992677) (lf 8855148803294062952464) (lf 12684992677) (lf 12684992677)) (node (lf 106115557105825) (lf 1144013269855109172) (lf 106115557105825) (lf 106115557105825)) (lf 16040911047)) (node (node (lf 7674638256168252850316) (lf 3277107) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 1143993478645809168) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 1144019866924875840) (lf 121510062301381) (lf 121510062301381)) (lf 61030076637231)) (node (node (lf 12550660251) (lf 3342703) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 7600842271570151194654) (lf 138001528627387) (lf 138001528627387)) (node (lf 101553901350691461298487368) (lf 1310752) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16443662515))) (node (node (node (lf 1187977) (lf 9445872513899808129212) (lf 1187977) (lf 1187977)) (node (lf 417827) (lf 1144021520621748288) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 9298239971626505338924) (lf 69823216705567) (lf 69823216705567)) (lf 843877)) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702671) (lf 9371729694952907980816) (lf 11879702671) (lf 11879702671)) (node (lf 1728707) (lf 9298077847537477845046) (lf 1728707) (lf 1728707)) (lf 15906726091)) (node (node (lf 10182836931262867980292) (lf 3350935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 774704904257503260) (lf 134702859460773) (lf 134702859460773)) (node (lf 1695823) (lf 113257751363656) (lf 1695823) (lf 1695823)) (lf 132507191861423)) (node (node (lf 103914654638221) (lf 3424633) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 7527136360068471586846) (lf 35738222026797) (lf 35738222026797)) (lf 1990867) (lf 16443662517)))) (node (node (node (node (lf 1106053) (lf 140204310421687) (lf 1106053) (lf 1106053)) (node (lf 88521357615247) (lf 711654505380560924) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714816837451367415836) (lf 1080950779504492574) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 65427317907479)) (node (node (lf 24740957921293) (lf 140204310388927) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450149) (lf 1135020364117164067) (lf 1450149) (lf 1450149)) (node (lf 140200551866551) (lf 9298086850338686091310) (lf 140200551866551) (lf 140200551866551)) (lf 1990887)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 837748701971038224) (lf 11879686289) (lf 11879686289)) (node (lf 127007486173319) (lf 927843784262795322) (lf 127007486173319) (lf 127007486173319)) (lf 110016824881924623630630956)) (node (node (lf 10671546515) (lf 3359063) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 7600923335263932383260) (lf 105015642841239) (lf 105015642841239)) (node (lf 131406606491791) (lf 1080977167783477326) (lf 131406606491791) (lf 131406606491791)) (lf 132507192107241))) (node (node (node (lf 10000343173) (lf 16980598971) (lf 10000343173) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 927848736225869854) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 9297942734051098345516) (lf 139101174472877) (lf 139101174472877)) (lf 2056403)) (node (node (lf 112711552868493) (lf 70927023808577) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772115119) (lf 702640713149677584) (lf 15772115119) (lf 15772115119)) (node (lf 70922862583869) (lf 9298023803242437673012) (lf 70922862583869) (lf 70922862583869)) (lf 16443547845)) (node (node (lf 114909770817679) (lf 3490077) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816619602099) (lf 8855355968876922372112) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (lf 139104127393965)) (node (node (lf 1220745) (lf 3178861) (lf 1220745) (lf 1220745)) (node (lf 12416639157) (lf 927827293198991388) (lf 12416639157) (lf 12416639157)) (node (lf 53331750412305) (lf 1144046255204073568) (lf 53331750412305) (lf 53331750412305)) (lf 9445818464107210014928))) (node (node (node (lf 10134610055) (lf 141304224719085) (lf 10134610055) (lf 10134610055)) (node (lf 10625756967207516209168) (lf 927847081589604387) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956091) (lf 8855301941074556616748) (lf 69823350956091) (lf 69823350956091)) (lf 6510338135)) (node (node (lf 25840603766799) (lf 116061638510494949099438144) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906349229) (lf 7084324422609508073488) (lf 15906349229) (lf 15906349229)) (node (lf 141300197630113) (lf 9371783759039157452854) (lf 141300197630113) (lf 141300197630113)) (lf 15503777959)) (node (node (lf 1543675923) (lf 3178813) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299797) (lf 1134986279257047056) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510062301325) (lf 1135012667536113728) (lf 121510062301325) (lf 121510062301325)) (lf 110620845065368920025317422)) (node (node (lf 18143888187405) (lf 3195253) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107355) (lf 9297942726354516951070) (lf 12685107355) (lf 12685107355)) (node (lf 101553901350691461298454544) (lf 1605700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16846315699))) (node (node (node (lf 5033287691) (lf 70927023792239) (lf 5033287691) (lf 5033287691)) (node (lf 12148056197) (lf 113254932742179) (lf 12148056197) (lf 12148056197)) (node (lf 69823216607263) (lf 810743598491795502) (lf 69823216607263) (lf 69823216607263)) (lf 827427)) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419407) (lf 810727104206766096) (lf 11745419407) (lf 11745419407)) (node (lf 11953940561512800755778) (lf 8855364996966898057270) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1958123)) (node (node (lf 10182836931262867980292) (lf 3227973) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 61028197523471) (lf 8053850184) (lf 61028197523471) (lf 61028197523471)) (lf 140203773452495)) (node (node (lf 121506572181645) (lf 3416479) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 8855301933377975222302) (lf 33539064438813) (lf 33539064438813)) (lf 1728661) (lf 16443547829))))))
set_option maxRecDepth 524288 in
private def p530017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c7264f8785e603d27c2c95713a626e27c1c8f3126206627c0c21b03253dfe16e8dda9efb27ec4984f7b826637427bcc87d111a22446f38ddd0af23db46f286f905c2383435c885f0ec61e4c3a14f778f22178c3c444ff8d6213fa7bac3071bcd3dce6f38f71860a37727b7c6ef1cad3d6e000819881130b2c0448f5a9edb1e5c7b5c6f10eb5219e37c886705be1d0a08dc7390e560b1208cc119004e046a7b4c6ad10a60b340f187251ecf02ac7b2c9c7122726944894f63842a06527b0c3cd099923ae43384db11d53d7e29a85330f213d7618382cb059a373c0408f5b8dfe0b127acc2f10dfe1e2a7abc3a107c612e27aac6ff0f0d175e3cd85d69ea71b2c37887970ebd3d4611a8ddc927324e44d289f29e9f1b6c7964f4d91d637b27a5c8ed1bd93d263ad8ef99df2262a75bceb71bb93d1e040813303e6032a7a2c9fb130d26764e9899c82d70c1c6e8416782d6059c3244f43860e045a7a0c4851e7f24d44f7896e9e7b3ce40cc4f3b8f46379279cc98d126d3cde1e583071dc13bd677a86951e293cd64fd89169e6702140194f31912a3772797c6bb1bc93cb6278852680cf13c403385249e57263c349890313753ca64798f2793ba1fa2792cddb06d23762791c4f10aa6021c29e4f218bce056278fc91b1e3b27bc4c54f1b8de21e543b04f19923e26944ea4f1589e23c5278bc21103293c562bb857f1e2714946f04f1190961fb2787c7dd1bb13c363d58de29e171c8438e82cb10961152784c84b0fd13b0e0b48ec29de713c47794edf9dbe373a783c3a110593bce3e587cf1de53c1627885770afe3bd46f086950a413c0e4f789349277241c49d4ef39de637a2754c82d1bd5133600380051d5112de4ee87f087330e6426684b69e033b846e74eff8d6e1b0c1594efd93e2207277dc9fb13b93be64f789ce9cab021416e8e549def256476381989d531f3c7544187830e374a77ac4f10afa378c2ad850c9de71afc3544ef18f9a1fc2777cdd91ddb05a41b483d106a53bae29f871c9d7b1b5475e4ee98bce378a307c60f1bbd3b9e1f18ee09dcb1a8c1644ee386ae105a770c0850dfe0b2276fc08505913b763e686ad1db723dc4da86929db31b1c36d85191bc13b5e0a4855b01953b56264836907a2112a769c9331da327f44a94ecf9d8e064a766c4f10c423b2e2908de09d9305a41b483d106993b1e48189388317062c6e94ec58df2395a761c7dd06a93b0601386f907c60b1a75fc903123d3af644f87909d7701ec75cc2e11b9d186630c8de89d6f19e433b887d11221d6c3cc8dec9d6b058c1ac817c9d6719e433b888505e61d92758c3cd066d39be33f867b079a39ba757c029070e0e3c756c3510fba37aa755c38f03393aa61ad833a9d4f0c7c0aa4ea593fa2462737c1631cdd39de0138e769d3737840338dd483033a6c6ea417b830200140bd4ea382be05ea750c3cb059113462688dd69d3f23cc2d4c92502f116962d286370b513a7637987a10e853a6e02f8dd09d3305fc74bc01301593a561ae817c9d27241c4824e91930e27ec4854e8f83ca3a360f181bd9ba606f46eb4e899d12261a745c32702a93a264fd89969d0f3a1c7448da311aa3502744c8d311b23512743cda91b42235c6a14e85869a3762741c3270646326c46c8c849cf339e46f34e8182be05fa73fc81d1cfb27c44c6c9d3131939ee25b8ddc9cf31bcc3d0878c80cb01946ea4e778df20b1273ac3191ce939ce73985d30baa35ca73ac07101f60552739cb490b9e2cca738c4dd11d939be1c4833c9cdb27f44c44e6b9bb20f646ed4e69824603ba733c02b0daa391a2b3c027003e159c0664e658ace373a731c36506de0aca730c4bf109e106272fc02b003e15642864e378aee144471b8de09cbb26140568915920e245272dc6d50b261e8c3c54e598d721ed442f87429caf022418183e3059139561e982c09ca7057c728c1df02f1393e0b4803306a201241b182b29c9b05a40194e4b859a02b2724c7b51bc9391e3ee86a89c8b220c25f84888be315843da85f09c871f5435c86a89c8300ec0bc4e3f89da00d42824e3d8d5238ee37c8de49c73163471bc0631c6538d60058013033938ce27985229037078c0b1803703370d640bb4197832e00340cd404b808e012c6e781df1ba5205e40b8683103538c66f288671bb5186630c8dd29c5f1b342bd8e2d80aa1462715c04b1ba538a603184f30b3a1b5c2924e278d8e1b243668de71bc2167427980630a49389601c84ed0a921abc2814e238cee1a043924e218cf61a243924e1f870e0e346ec87d71c3b0dc40b483509c370e7c0b681ac9c331f340ae816d02ca37646e9827706ba0e2c19c4e17859602241ec83550d460b1a70ac54309fd384e3ee8355074a1f741aa8353072a0d9c1594e1185961c1404885730a6a023c1ec82c69bdf1bc43cb8dee9c1f011c6f980ca9c1b0bc41798e0b858a38260448dd09c0f0d6c1af8dd91ba605a402180329c0b0d5c1ad835f1bb2374c3ee81690d5220841a84e0384ee1f3c3494e0187be02341634dff80a21b6c27985268a3313bc28c4dfd80c6163408b4dfb89da13fa6fcc4bd042e121a6fbc05f027e088c08a4df587960f346ec83a702da0d52057c2cd03ca02ae0558003015d37ce08f8137029237446eb82f301e7085c078c0f1001603ca6f8c1371b9d37be35785410e39) (q (ReplayFast.packedGroup 6 0x1aac3ff86b91bca37b42f985ed0a7e377c276850712fe23ec4e18fdb130223fc495897b11e625ac32986991ba617f4416904306a2404c6ec50439bda1ad481c90491bb611541e081b709d120b635c86b50d5637946f6853f1fb625ac34b882d2092376c8218454a0931ad481c8ddd070e1a5c25f82c7058a0f2c178828509060acc440839b1bd53f6e19287af08aa379c6ed88511a8920b634c83511bb2058434a87c1209219247ed8deb113220b27edc27712a21a5c3e982c707960fac7ed833ca02705840be81ad06b2075c809504982c206b40db81bb047205f42748359208f11546ed5045834a09d2821c3c105660a14162504182be015c10a903f83263ab61c38eaca07b130410a8258a077124402380450be617b437585610d8940e61d483970565351637887950e392f0e2488047008a40d42f94bb98f9e05841ae87f11df60cea5dbc69708520b1a5dac01d13ba1ed64fd88f08e3721442618ba88923009434a801f0a4a378409b8dd10292375c05c80b505c2010c6e98047008a17ac81a871b03c2376c24887b50f4637b46f3857f176a11441e98ddd098235046a388c91a892ed605c85eb0922010c02386b90f6a05246eb8dd3008a009434a801f0a4a378417080b5026e374438d81e11bb640d4375814b0d3200f40118bb508a60f1415984e907020e741aa4bb58292052c0218045007a008c00f8bb4892305246eb80431ba6011402380250d2a007c2928de105c202d405c81371ba21c6c0f08ddb0bd640d4375814b007a008c6f286c50ffe114c22a8bb71769123634b8695091a12443c84bb587922ed25dbc793026e37443d584cb1bce377437886cb0afe0bcc6f98f190ebd2ed615984e9038e0ea45d8c48f03592de60eb82428e3717ac81a8bb50afe379c3d587a31bda379438d8bb10a222f0a5bbc4911bb91c6e5bc88c916ee1c6c5db4b7996f21c6c5dc4bb5977e2eec5da8b7517821c6c4648de50f6a37b281ac6eb0ff21cbc36242e1808e0b8405b80c5003e00846ef80250d2a14946f08de5206a40de2f68de2a06b14ac2a08d650af215ec7a1cde71e863742819c40d0fe140c67398d74a05f16f42d88d6aa05b0e2c686502b904637aa814c6f10f2a214438f5027905237aa812c82f0fdd190631986410c35408e1ac833aa0431b3428c435386a63762716c6cb1c59407e6ec901d8fa61a4a80dc6970d2a221444090039bce400c6f644a189423772716c57f1c5940662468ddca02f0e4c80ac3a30565404e2298dda913737ac44d8ddca023010c6e9815f006a403e0ee8178a01b057c805c053003940261d3882883fb17e40b3861a81a300d401d80d103fa374a800c6cb0f261ed480087628a4313cc33185208d77011c35d850c8e97376c1768dce81130c1c044415782ae0aa40a9420f811a07441634205841e18cc10247478e961a5c3a344c7804600b406444c5898a0a44263410b867e0ec2082c10b020a00ca803c38707123ec4756405f80be0204019434d873e0d32802c69d0dbe0c3418a82c690571a743518822904f209c34f882aa0071eac3c350018af2378a36dc6db1bd53ab61c4838f1d5a37627ffc5330cc619227fec1af036613827fdc6310c5a22ac36a88a89ff31f5c4004ff79fee3fe45c0846716d53fe6234846b16c53fde5d58b7f08fe2d927fac4f10a96161c29e42bb85761aa20e7c1cf03a20b227f9c3a1069d02ce05981cf0419365e0b781d106a5364e6c98d9711ae36426c9c8d511b2364a7f8cfef1b9223146dd4fef91ae22fc6df4c9d842204646e88c9d15e203a45a54c9d81c2037c64d4af3842204646e88c9d169a03a45794c9d81be038464e4fed81a2373a7f5c95113f6257a7f4c05100ae378427986db0a5316342944fe79f1e37443108de11fca16347194f8f80a63e3a7f2c05100c6064c1098dd09fc70b2c20b4fe1860637427efc8b7116a35f27eec211046a08946e88dd700f604840764dcd9b9a370c4668dc89fb70e2c6ee4fd9863a13aa71bce371ba13f5e19184ea9fab05bc0b886489f0b002400380050f9e0d747c24fd38fae1aa27e8c90712b53f3e16587209f9b132c6ee4f319e62379a7e5cf0712f5278647d89e10fe13f264e18fc793de2782490c90712411e9e3d38de69f8b3ecc3f744b792a223cc25b491d91fe24727e1c3e107be19222a9c5531b9d3f066e78dd1010203227dfc21503253ef63c38de69df73bec4a84fbb9e6a27727dcc9c31f3f23ec4f087e882d305a41b88f9e927f1f541bc886310012426484893e9f133e246ec4fb793fa25b236bc6d71bcd07b60f68dce9d930e1c1c7838d1bba3b246ec4fb5822a37427d9c98113a6278a7d8c1691bb13ebe78389be9ddb1f5c77647c58cb215c432188708f7f1f1415587be9e0f23cc4a847dd8fba3c1a110c2211bad3eb636b87a10de61e227d5c9e913f625ea4aac9ef12a93ea60fe8dce9f4f086c2458fa5923a3e8e4e989709e533ca44f44fa18e4e271647f89c49f3f0f8c1a94f9d9da227aa7c9c8530d5a1f3c7c94f9b8a6a14dc1634f8d8fba3e320fac1f51bad3e167018f8506713e666ec83a11d913e5e16580aa8df30f2c04286f905c20b1a1b4c1690fba0da41a848258faa20927cac8531f270d6c3f84f91843637727c7c21303253e360b4836906a60f6c1ee86489f170e8476183e507ce19227c4c4f30102) (ReplayFast.packedGroup 6 0x15dc34b898b11f6246c7ed80b7026e05246e88dd7042635ba7edc98b11f6273c01a80471bbe13b4355897b0a0e14fc4928e9f1ae2378408a85771bce1b2c0218dd302be379437882550042033c7bc875f05e2123c6eb817903c23dfa7bcc7930be92be627685051593146444acf4512f5123e021825500423a7c06782cb1ae237846f386cb1ba6057c6f286f1022a15dc3558035091e0b746ed85f50f261d7c44a89ca956b09dc55a448f80423a7c06780431ba6379c6f286ab0d2e011c6ef84ed006a3de46e882f31bba0b741648ddb07960f8c6ec827706b2403406c80e5091e37a455ac8531771123e3fc87ff160a2ad4564840d091e2be27c8c62d0c5e16aa7bcc021019e095408a8697008e011400f85910b0e044c10f82d305923de42fa86eb0c121b127bcc5f50dd640d43e086c50bfa1924422826911d13dd648389909ea73c1c4924f518d8a1bac2fa4e9f9bce35c46f08697018235b436580c3016a07740218dd302be37943788255022a15dc01a85f50f261d7c74f89ca9ae31a54012801f0a4d35be01080cf1ada047c07843e79bb20f9c6ee4d6d80420bc41624bc39efa249244ac8f3124a26fc0be8179105b104c38f482586a237623c3c05302be084c0ca42559bc609540238ddf0d2a007c012852b0bad17b617883051f2203c212ac695004a007c12a85d78a4e3782181c6c91ed9095602381150b62377c6f28de30a82143c18182551ad10c0e02381150b6200d46ef84ed0d5637946f185410a0e25f447b89990aee1a6434a8043023e02dc2ed8c670f361c543cb8ded1ade379c32a87f90c3618d431e85a30bae040c080889511c6323c6038ddd08ce34b212ac047022a16c46f28ddf1bc6150412a8b310baa35aa12ac047022a16c401a8ddf09da1aac6f28de30a82141c4bd88f3139615dc34c8695008a1bac81a825506061f0c3b985d79ae235b44118d67101237aa2d8c6530a6615aa181c3250f5a23a46f3887d0d963db212ac6eb0d2e00843e4813386420c6c16241158d2a011c6ef8045004a007c2928de10606378c29581151bda04cc12a85b10bae40c418490350f9235e419288d11a5d175e6f18ded0b6237943cd80250d2a007c2928de1004215e42bd85bf1bce374459b81170dd60bec3e445b18bae16f42d885bf16621cc459b45d7966640c42e587311ac909560998115008e377c0128695003e14946f083031bc614ac12a4517872a3762269c5410bad0c2637586b31aea1e6c6f242e18e621f2212acde3004a1a5400f85251bc200846b98b350af617042da8dd11afa35a408b86eb0e620c6c3e44133822a37b40238ddf0d5613b401a80250d2a007c2928de10606378c295850512fa23dc4cc8697008a00f405c82550af215ec6f38dd1026604d46eb866b09a61bac170879106160c246ee82b30982145a2f0c6350c35145e1e48d3085c3011c0128695003e14946f083031bc601141708ddf0a561aac27680350a0a25f447b8999022a02e412a857b1ba21a5c2bc8de70266134c01087750589134e6f68de31bae19ac26942559bc6359428b811f1bda378c3c990350bbe35e44648d76822b011c6ef86ab09da00d40128695003e14946f083031bc614ac282898111fe24ac4bd88f3130e010c6e98045022a02e412a8d650a82379435c8de90bc240d43d08d791bce1b2c28c800d02fa1f9c6bb45e19aca145e6ba85c91ae5095608a80b9016a011c6ef86ab09da00d40128695003e14946f083031bc614ac282897d11ee266434b85790af6379c6e881331bae145c08f87930f4237942a08bad0bc209541268d2d180e239407f87908a2f40bc269cd690b6635f2248c15f00ae18847b14115808e377c0128695003e14946f083031bc614ac34b8115092237ac81885791bce22343c34491822a011c6ef86ab09da00d40128695003e14946f083031bc614ac282897b11e6261c7178dd12062008400f8117004a14946f085791ee90c1e2bc8f52822b011c6ef86ab09da00d40128695003e14946f083031bc614ac282898111fe24ac4bd88f31396261c17080210dd612446f58e2f1ba2045c08a82f10636134c35c83070f85134e3758047008a008436287310f42033c6f39011200237544428f5089231a5434c8829008a011c3758ddf0d5613b401a80250d2a007c2928de10606378c295850512f623cc4e5869909a61cc436284911045134e0238ddf0d5613b401a80250d2a007c2928de10606378c2958505130223fc495897b11e6272c17086990042033c26986b91bca15046b28d671046145c7bc44d38dd6011c022803d0d8a40443db8dd507360ebc1594491911a3de43658de688a7195c32980ce86070b840128695003e14946f086ab0d321a5c0238ddf006a0084248903b0d723794229845512f623cc4e582c505e2134c3c987ab1bce1bc4365875f0eba15fc43e8dd10606377480d902a89a712442f9448d904a37aa22ac4ed0a0e14fc2f64453a0761ae46f287ff0d6a2f0c24882e1004a1a5400f85251bc21aac34b80471bbe13b40218dd3008a00f401a8023004237b42f985ed0f2614fc061854f0a0e25ec4bf88f311f624c44b589c31fb61f044168dd52026376c22a8453091a37748208dd709a60acc01083010589404e35586970046008442887271eba374416382c507960bc41828ddd097e086c7568480905b))) (q (q (ReplayFast.packedGroup 6 0x1b2c6f58de7072a0e9415982e708a70be416243a78c5a17821a8c0431ba604cc35c8de9035a0e1c0238ddf0d5613b401a8695003e00942938de11bc614ac282897b11e625441828dd9130e1acc08a8045007a00841d18393074e0acc6f582e71c5e374409a84530c3618d431e85a105f60694089430584ee05843e7835d06710bb6483892e835b0c1401180431ba61a6409986b91bd21eac02381150aee1aac34a8ddf09da00d4012801f0a4e3784362852b1bc620a46f582ed0d9a1f343d583511bb209dc0b085e71baa06b411a8dd102fa0154492892d13f6240c4a8898713ca0ce428e880d0fdd179e310838d19690c1601180431ba61a6409986b91bd21eac02381150aee1aac34a8ddf006a009400f8ddd0a4e3784362852b1bc623fc176c93106aa04cc2b080430d7204540228021078e0e14176842d085e033c2f383049263010c02283c7070123fe01187ab006a0d446ec827702c21f3c4148deb071623de19c88ed92a223cc411c92502f91eae1ab835d10491b162768505130223fc49584cb15f21b3481344cb801a05f2182c0c50e8d09566ea83a71bb104ce08a82550266162c6f083050d9a37ac34c86970d2a00842654305822a095409986990d2e1a5401083051bd6132e41187730f0a03141624305860a0e1c0238ddf022a0954099858b1bc215dc2c98dd100aa13b40218dd3099637540af86210d8a0662265c305022a095409985931ba201141e1803d034a06dc6eb84cb0dd61eac3b987af1bda40e42748ddd042e22042608c048997011c08a8255026606dc6eb8305034a1a5c021802111da031426587850589031605b80c50be923b6401830504aa045409985931ba2163c34b86951bda23b43c488f71152211477048f7893e3b82476c7851ee2085c4408c2b1852234c61148e7895622a432382428d8b3ce428e4305808e010c34a8699022a0954022813311ce20a46f58ddf0b1637842bb85931ba2015434b84ed1ba600f40118021003e0c142fa86eb0eee1ebc362828f0ffe0acc1a88dd904ee05843e988ed0a3a262447b8953058a0b741648ddb0796408a476c621037706ec6ea4305806a011c34a86990d56045412a8133105237ac6ef858b1bc215dc2c98dd100aa163c34b84ed0046008400f853f018a141c4bd88f3130e14743108dd5036e06b416282c7060a2de2473c047022a095409980350b26374434c86950086008c010801f023e02dc2f381491bae409c6f285770d2e377c47382c50f0a132c6f686ab0d2e1a54276878905e224c447b897d136a141c476870f0e1231e2498c91901e2084410988fb835a3752476c6ab0d32245c6ec83510ffe37a43e6882f155a1a4a473c6970d2a21f43c484cb1bda22047b844cb91ce23b432a87f90c362edc498448f91ce37b2099c48f1baa37946f386f1008a011c12a86ab0d321a546ef84ed0086374c01e8035004a008c010801f0a4e378436584cb11f6272c4e688f311ee24944bd89b50a0e14fc0998dd902c2380c48b8de91bd61ad4414839b075e0acc0bc85f503ba0c840674133926a0e4c1d186970bea1bac09982b2926b1a641a887ff1ea1245e13b901c91f7132c6f38695003e00942938de10d96123c6ea8de50de2095408a85770d321a5c011802111f637442c889170ebe1d943c9879510fa37b44118deb110a377411a8113035a124c4764917803e00942938de11bce00841788113046a08bc6ee82c505ba0b240628917108a22bc80483f0922f1b2c37888231bd622147bc875a91f7132c6f38695003e00942938de10d96123c6ea8de50de2011412a81150aee1aac34c86970086374c01e8023004223ec1788d6d05e603146ee8f7905ba0b4c164875b1bb60f2c1f1887d1bb2208c55a8deb1bd221fc35a87f91bda40e45d888e891f7011c34a801f004a149c6f081150aee379c36580d51f22132c6f286f104aa010c3af87650f261e547bc887d1bda153c47385ab0ff21782265cde70d2a007c01285271bc21b2c2478dd51bca1bc40238255022a15dc35586990d2e010c2f280b70bce04dc6e88f9100aa35b447d88231bd6245c3af87650f2a22146f68ddd11ce23b43fc84cb0c3624c631f8878922f02dc09b8dd11ada02d408f80471bbe13b400f89cd13aa23dc48189b5123e37cc6b780ef1bba084400a8e1b203d23ee34b8de7016e04dc6e88d6d022a1a5400f80250a4e3e440a580b50bca378436585770086011c022803d004621f433187650b56275431e89030c36247c35a8df31ade377410890390359123e6f28de70de2011c12a81150aee1aac34c86970d2a377c27680351ae23784365805711f623cc4bd848f0a0e23d429f88f71312273428e86211bd6208c43e875b0eca3de405b8d6c91f7015c36580431ba6057c37880471bbe13b4010801f122e24c44c389cb0a3a18846f58823105221f41c3875b0eca1e541788ded112237746f982f3032637441088112891f0114023804304aa379c6b88de10d96377c01a86ab022a15dc02b84ed12f6141c29f898b0a3a18846f586971d3e249447d86990d2a3d4435a88290042033c0c6803d0bea0c841e182b3038e0a1424748fb8086374c0af80350046008405b8137029237446eb82131ade05e40be82c7123607841ab88fb1bb624d41e990411bb9262e01a80471bbe13b4355897b0a0e14fc74f8255022a) (ReplayFast.packedGroup 6 0x200c22b832b07650ee60c6845710060cac1dc433f867e376224fc49f1bb90d2e1a58dd8872f37741cb8dd4873f37746ea839f1bb10e766ee839d1bb10e966f583a51bb10eae6f583ab1bb9129e2538ddc893b12746ee44a9895237720d0c1a11ba9124e2498ddc9c5337846f38e291ba104c66e881311b9d08a66ee8dd7045237422cacde10b2a3742185cddd1bce0c2c6e845939bce37442c98de280c301846e8405980b23742031cdd100c63782291c5231bc10ede22b8803031a0eda1d8c18d08ae0cac1d8437b86560fcc0ba837a870305d43f1832b0701071e124818d02ea071a1bfc32b07e61f8c0ba837e809f05d427c8091009d137e6f684df1bad1ef66f687bd1bc51ede6f687b71bc9135e6ed84d71bad0bee6f382fb1ba104f66eb813d1ba10bd617a8ddc8f5f379c3d78de28f7337943dc8de2828f375c0a38dce829f375c0a78de28283378c0a08dd0826b373c09a8dd089b337b426c8dda8297373c0a58de285ef0bdc6e84e0f9bc6373c7078dde91d323a46f64801900237a274ecded1bce3a746f2445188a2376a227c44f1bb511362268dda8e871d0c6f247498e923792396c72d1bc91cde39b8de48e7f1cfc6f247398e723792738c0d50b5a024475340bb8176373a16bc2d71bb50b6e16d8de485ab0b546f242e39bb60b8c6e742d185a2376a175cddb05d63792172cde505ca376a169c2d31b9d0ba66ed82e91b9d0b6616c8dce8e971d2c6f247f78fee37a21b3cdd906ce376a1b6cdd906da374a1b8cdd91ba60dc46f4436b9bb637a41b58dd89cc737a47318dd886870d0c6ec43639ba60d8c6ec4347868e37621bec32b0fc60fcc1be4383865605d41f987e3070506260c48dd2885f10bc6ed4445888a376a223c4471bb510e621c8dda870b0fcc0ba87e3070910b62168dda86f337a46ed83791ba5110e2218dda886f10dc6ed442b8856376a1a0c3411bb10d161a28dd884c309846eb426f84de375a116cddd045a375a110c2211bb907160e28dd683e7375c6e981f31b9d06be6ea8dd3035e375a733cdd71ef6373a131c2631bad09b61368dd683ef376c6e781f71bad07d66ed81f51ba504fe6eb8dd1027e378a6fbcdd71baa37446fb8de29c2737ac6ed8e131bb1393e6e98e4f1bb1186630c8dde8be717cc6f1450d8a1a377a368c6d11bd51b566f386d51bd51b7636e8dea8db71b6c6f046d38da6378236bc6d71bc11b6636c8de69bff37ac6ff8de08fab37a43ea8dea84ab09546f54e659e1e37aa44fcdeb1bba227c6f34e5f9bce37ac7338dd8875b37546ee83ad1bd50f6e6ed83db1bb10d866ed83611bb10e4e6ea83931bb10e866f58ddd074237621e8cddb1bb20f446ee4e5b9e4a374a72bcfb11ba50d261a48dd89c3737746ea8e1b1bb11e2e3c58de69c73375c7388dec8e831d046f247478e8e37923a2c7451bc917be2f78de28e571cac6f245e38bc6378a2f2c5e51bc517a62f48de28acb377c2b28dce8ac7377c2b18de48aaf377c2ab8de28aa7154c6ef45519bbe15446f2454b9bc6152c6ef45599bbe378c2ac8de48e631cc46f24e119bb613e47088dd88ad3373c2b48de48abb37942ae8de28a9b378c2a68de4818f031c6e7473d8e7a3792284c5091bbd1cee39d8de48ae3024438285ad0ae115d627c80910e0a16b42ba40b98172373a2aacde50aaa373a2a7cdcf0a9e378a2b5c70509f216b42b545619bca373c2b08de29c57377c7328de48ab7377c6f1855b1b9d0bbe382809107e60bba456c8b10e9a200c22b88ac8dc3143c3a688030dc1169606a874d0b5a143c2d2406b831a0354287806a9c0338046ed42df9bca0b7c6ed43e39bb20f8c6ee4e039bba376472b8dd087a7376c1e98ddc9beb3f846ee4d719efe373a6b7ceb91bc91bfe37f8de6996b37846e88e391bc52ede7978dde808301046ef450b8a16377a5d8ce2b1bbd012e0258dde8d7f37a435f8dde89e313c46ef460f8c1e374a5bccddf1bc6397c6f24aad9bca37446f58de31cb6379a4dacdeb1bea37524c5c05715f10f664298ef085bb008416e83d90581114e01086ff08a524d60af819312632f0c0bc492f851a0acc36883b6920f057c29388f3978605f209bc885026e374417986cd0afe1d9478c8df28bcf057c7df4525804a007c36985248a4f057c7c743918aee162c6f086cd0c4214721a8c7931ef217ac2bb8df285cf1b24442875c835b0e741c882b282671a8c2fb87490caa186a089c1131ba104560128021003e1a5408a857702661ae43598de9035a149c6f082e70ac20d442c981371bce1b2c2f380cf11e61ee448348f3806a010c6e9838703ba240c6ec80471bbe13b4022803d202e375402b9011124a23cc4c3851d0c4237ac1cac395074a0aca483c5610be9240e0b0835d060a23fe7a9817e8f4727ec49245e78ac21ccc2fa4351808e010c09986b9074e1a5400f80250a4e04541a885ab1f2218f430d435185ce04cc3d18351018a179a414c3bf0709179e09982e70f4615840d6838700861ae46f486b30d56374c3a3884b0bce37643e786c586ba12dc18245e78086011401e85f5029217861e19015038d0d4609982e70ac2052c2fa42e78d2a007c01285271bc206b41c381330d7237a435981150aee1aac34b80471bbe13b40218dd3008a00f401a80211bc614ac282897b11e625441828dd906a2375402b8af90d9a)) (q (ReplayFast.packedGroup 6 0x373a066c0cd1b9d159e6f28ddf0ace373a72ccde91bda379472c8de282e305c46ec416f82de37620cfc19f1ba9386670c8dd482cb37540b28dd282db37540b68dd88897112c6ed42438492035422b8242847b09240c680d508ae08f2103c17501220924103420582ea02441f98249040906960d28dd48367374c0d98dd4834f069c6ea41b79bae06dc6ea41c18382374a0dacdd5036a374a0d1c1a31ba9060e0c18dd2874737541d18dd886030c046f342ff85fe37421d4cddd075237521d7cdeb075e37520e1c1c31bad00f601e8dce837f06fc6e941b9837237520d8cdd30362375202dc05b1ba900fe01f8dd29c8737946f48e431bd51f6e3ed8dea8fb31f646f547df8fbe37623f0c7e11bb11f5e6f487d71bb11db63b68de68f3f379c3cf8de48e531ca46f247358e6a37923e0c8b10e9a1c143e047bf91621c142d6874d0f7d1f2645885ad0e0a1f223d9cde50f66378a3d4cde70f52378a3fdc7fb1bd11cbe3978de48d6b1ad46f446c18d8237a235ccde90d723792399c7331bc91ace3598de48d7b1af46f246c38d86377a35bc6b71bbd38167028dea8197032c6e74ee19ba63ea46ed40bd817a373a2afcde30abe373a703ce071b9d02d605a8dce8187030c6e740c18182373a021cdd30086373a05bc0b71b9d02160428dce808f377c0238dce810337440408dce8d9f1b3c6f347718ee2379a3d6cde70f5a37b23d2cde70f4a379217cc2f91bcd05ae0b58de69d733cc46f645859bce16146f1476b8ed6379a3b4c7691bcd1d9e3b38de69d5f379c79d8de28dbf1b7c6f0406980d2378202ec05d1bc113ce2798de09c4f389c6e842fd85fa377270fceaf1bb10cae6e98e1f1bd105ce0c6832b02ea05ca70bcdd91bb6385c6e84dfd9bc237446fe8de29c6738cc6f047c38e0a1d342d687c290e322c438287e310e121ce45883f30fc61c14439477d8efa379a3bdc77b1bcd1de63bc8de68dfb1bf46f346f78dee379237ac6f51bc91bee37d8de68de7379c3798de489d722c41f9824909d510f621e8dda887f10fc6ed4425884a376a274c8b10492115c274443b8876376a211c4231bb5126e24d8ddc89c722c422b83f309c509961328dd684d309a46eb4495892a3772267cddd099e37b2214c4291bb51386124845707e61382272c8b10492115c1f984e489cf22c422b83f30492139a220c4411bb513266ed8dd70992377226acded09aa376a213c4271bb523964728dec892f125c6ee48e391c637b226ecded09ba375a24cc4991bb909d613a8dd68beb17d46f145eb8bd6378a477c8ef1bd922366f68de7111a37aa434cded10d2376a432cde510ca37b23d3c7a71bd9136e6f68dd709b6376a3ddcded0f76378a3d8cded0f62379242fcded1bca217c6f448619bda21846f448919bba37b44488dea8f4337b46f387a11bc913466f684d11bb93a9e6f68fcd1bb538c67188dec8be3378c6f28dcf0be237b2724cded1c92378a74fcded1e1a379a257c4af1bb9047608e8dd0911f37b44478dea912737b44498de6913b379c44e8dea8473377411c8dd4844f375c1138dd4846f375411b8dd09147379c4518ddc914337744508dea8477377411d8dd0912f377444b8dec8457375c1158dd08b1f379c2c78de28adf13e404885ad0e0a15ba43dc8b10fc60fcc382887a90ef22c438283f310ed21e638283f30fc621e22b9c4f901221c142b9456d89f202442d6856c84e309c46eb40ff81fe374207cc0f91ba103ee07d8dd084d709ac6eb426784ce375a139c2731bad054606a8091049205420acc2490b5a03540ac415b812216b4124815a82af092404885ad01aa055a0a9c0d50b5a0244124815282ab03542d6809102a93a2e06a80910b5a3a2a73ac0910b5a39d20a1cdd70286373a09ccdd7027237420a6cde3029a375a05fc0bf1b9d05266eb8de30292373a6f8cdd11be2378a0a2cdcf028a378a058c0b11b9d03de07b8dd08277378c09d8dd0896712cc6ee44b989723772105c09107e60924105420d82ea02441f9820c84130fcc0ba824904110fc622b83f306560fc23bfc77f1bcd1dce3b98de68edf1dbc6f345979bce165c6e8459f9bce167c6e847858f0a379a088c1111ba11dde3bb8de68f071e0c6f345999bce16646f045a381aa143c2d685a28b57143c3a680d50b55169e06a874d0b5a169a086c10d1ba11686287874d0b5a1682080c1011ba103f607e8dd0820f041c6e8451f8a3e3782081c1031ba1043e0878dd08b1737846f3858b1bc516766f08de70b3a37422c3cdd10b0e378a2c1cde10b06378a2c6cde11bc616346e845899bc216246f1459b9bc2166c6e845919bc616446e84117822e37421aac3551bb10d3e1a78dd8896b12d46ee4e799bda39e46f247898f12379a3c6c78d1bcd1e463c88de68f1f1e3c6f341198232374273bce771bc937ce6f18df31b9d18066f486011bbd1fd63fa8de88ff31fe46f446098c1237a2309cde90c26377a30bcdd30c2e37a23ffc7ff1bd117ee2fd8dde8c0f181c6ef46159ba618546ef46059ba618146f446039ba6180c6ef45ff8bfe374a305c60b1ba5186e0ba87e309f2186a308cdd30c2237a22fec5fd1bd11ff63fe8de88c1b37a43068dde904f209c6f5481f903e37aa1cdcdeb07363752410c8211bd50ed6401818d0656115c1da44ab8956377228bc5171bd506ae0d58dd48767) (ReplayFast.packedGroup 6 0xc6418685808eb330d417987590db616042bf85a518b11d663ac8c5f0fce15fc62c85a51dd11f9e3ac8c5f0d3a0b14042806d18b23ba403b8e8a8eb330d4179869d05860f8c162802d004e1d4463284a5093e31341c688fa8b031a7434a86db0afe316477485e518be1d143ca88911e950a4e0be89d3125501b636d86d7149215dc2be829318ba01b463188e11072229c4528667179e316c29180e91d3630d40c884a918990a4e36b85810afa1b6c34f869d18ca22143ac8c3505262b7c0708bcf0942129c1638c4d005a02141aa8121071a0892149c6db0dae319443f8e49110a1a742f48c5718aa31743258c610dce202c3368c4d135612744fc82c7132a02142a4852c80db193442586d70b0215dc36f86e90d3a1a545248dd715be17a41938c570e921f0462a8c610dce19b44d589f9132a27dc297852d00da0a4c2a4883702921f9c6218523078e37540c44dd781c6038461a8bcf06360c342564dd5838e3a6a6e7c1d1086a1974104492f80c6175a473c3271e4122c62888eca905326944c147e38faa40aa320c0570a3113e62a18bb688af0c8418e88ee82eb1f8c0ba84f90c810b766ed8dd905ba373a229c4531bcd06360c68457125d04de6f181371b9d0e566f583951bb114962928de09007375c8228dd48723379c1c88de286a3378c1a88dce835b37740d68dd882671f8c6f2817509f204ca1f9c3f30fc605d44144115822a373a2f0cdd9202e3752124c2491bb205d42f043a78fc605d427c83a6818b378c0628dce81ab22c4124880301aa239a3a6cf791bc5143e287874d01aa3e422f6c5ed1bcd365e6cb8dd8869b37746ea834d1bb1374e8038dd28217063422b810a9f5337ac6ee8ff31bb13e6645883f304923f5a6f6cfe71bc520ae4158dea9bbf37b48008de49ba3378c6e88ff51bbd3e3645884571ff53e2e3a684571bc2035480245218a4237827c4cdd51fba37727bfcfe51bc13dee458824907e63f6235dcddf1b9e1aec6f240d19bb603446e745ad9baa0fcc22b8ffd1ba50b8645885ad05c137a66f18dd11fd237aa0fec7e309f207f2082c1051ba1017e6ea8dd100be373a294cde31ba214a46f047059bd23fe46ec40b382ea0fcc05944c7898e373a22ac4551bc502266f380891ba116c638285ad09f216c27bbd0031bc53dc66ec8fd31bd1391e6ec8e471bd5059e0b38dd2891b12346f44ec99bb63b246e94f6f9ba637646f58f8b1bb93d7e6e98deb1bb23e346ed4f5d9bb6374c6ee8f991bd50da66e98dd91bd60da46ed4eed9ba6376c6ec8de91dda37727accde71bc237947d68dec9eaf378c7bb8de68237046c6f248679bda376c4338de482d337646e98ddd02d237a27aacddd1ba23dbc6ec47c59ba2374c6e78f891bc1024604885ad0e0a1f8c45887c49ea33f546ec47dd9bd637743ee8dd88df3373c37c8de49e9f3f0c6ed493f9bb637a46f58dd3127e37b27a3cf5f1bcd3cde6e78de71e6e374275dcebb1bc93cb66ef8f2d1bc13c8612480d51e410e666f58ddd0732375a76cced91bd53c8e6ef8f231b9d3c166ef8f051b9d3b0e6e98dd91d8637aa75bceb71bd53bd66ef8ef51b9d23ae6f68ddb1bca23ac6eb4e4d9ba639346ec4f159e2a377a79dcf551bcd3b5e6f18dd71bbe3b5c6e74f339bae374c6e78f471ba13cc67998dce9e5f37ac6f08f4f1bbd3bfe77f8dde9e4b37447ae8de69d7b37746f58ebd1bcd3c3e7ac8de69d9b3b346ef4f0d9bba37ac7ab8dd89dcf37746ec8de71dce373a780cf011bcd39566ed8dcf1caa3772779cef31bbd3c2e7858dda9dab375c6e98ddd1bb23b546ed4eef9bb6374c7778ddc9d8b37746f28dd11d8a3762760cdd91bba3b046f240679baa37840338dde844b375c6ee82251ba908d66ea8ddd046a37420d4c1a91ba9088e6eb8dd504463742454c8b11006115c45442418492063422b8240848f063422b80d5048d08fe124818d01aa08fa122c249031a115c06a8244914f22c43a684571006229a457c74d08ae200c45748ab91621d3422b88aa914b22c43a68803114912962528ddc845f37541178dd0846337741188dd4846737741198dd0843f375c10f8dd0911737b44458ddc910f37ac4438dec911337b44448de69133379c44c8dea8107020c6e7408b81163742043c0871b9d0f766ed83dd1bb10fbe1f78dd887db0fb46ec43df87be376a1f2cddd07ca37621f5c3eb1bb90fa61f48ddc87ab37741ea8dda87af37741eb8dda87c30f846ed47758eea379a3c0c7811bcd12b62568ddc8947128c6ee410982123742258c4b11bb938766ec8dd31c3a37a21bacdd306ea37a21b9cddb06e637a21b2cde906ca37621bbcde906ee376a1b7cdd906de37a2024c0491ba501160228dce809b01346ef47c791621d342d687c6861b1d3406a8457061907a66eb81e91b9d07b60f68dd283df374c0f78dda83ff374c0ff8dce83d7376c0f58dd6886310c46ed41fb9bb607ec6eb41f99bae07e46e742039bb6080c6e742019ba608046ed41f19bb607c46e74185830a374a470c8e11bd9215e6ed88571bd921d645887e307e621d242dcddb10b637a242acded10aa37a242ccde910b23792435cde510d637a221ac4351bb5218e6ed8ded10c637a2437cddb10de3792224c4491bb521b66ed8de510da37a242ecddb10ba3792219c4331bb5034e0698dce819f033c6e740c98192)))) (q (q (q (ReplayFast.packedGroup 6 0x317c37181c918b501b662a815318ba034c62c866118c6193433689ab13f226544778e491d3e3184373852d00da2b7c03786270a5d01b60a985e900da315a296cc610dce054c62e80d318b21984631864d0cda26ac4fc89950a5a189e2888c5a80db034c62c81530a9237c42bf806d1161087610e8c6518c2202462d4625827e04622c0ce091bed111e4fd89b30d25087662a80d318b2316c45885110db507f662a80d318b2316c45885110dad068e34a86971f7904ae3bf87790d51034e62e81a30256317c4698c60819f033c01080d283930eec4068834834731740958a4903fa3d2c4778663039222344488447036a1954312821705e62f3c61a81a30486160410e85d68c4b31742238625179e093c1268adf16de03dc0818dcf058118960958153034a0404088822f0bea30d441d90270d3a3832223c215179e0914120810103962b7c1298b6e8393072462d421d8c8a16aa0e4c15302563d2c47788390cc631840fe8c5d0cbe2034626844715be179462b864b0cda269c50089410c4a06d40d28bcf049a2dbc6e781c9042e22bc2c941c9834a2f3c62981c9034e198c75c84a9043a1d642d587030585189633181530c4216342c58213115e12ac5e7444784a6093c5b78bcf0396069412084aa83fb06f40db8c5502a604ac62f8a47148a3d2c477866303fa315c2fa813f0292099c136807b006e2f3c5b7900d0436079448288911d72218c71889770d921f343848713062726f434941fd82a6317410c812b18be17942998adf00de07f210cc6750c4e19ca0fec3130dca26ac4d689f913b6265449189d90a5e04b42d5879c8257054c62e8c6102563f0c74f412b82a6315463086e718ba178c62b864b1dd22b7c10c8c5b0cbe04ac0db81b504a6093c5b78bcf0cae072c0d2819f041231341dd880d026623246318dcf088e3a141ae8c428267375c336412b8c4a054c62e865f18aa1b9c2f18c570c963ba456f806f0c4204cc724866d135626b44fc89db132a27dc4918531106a13f42a48291077a0eec095812f1886241c0c441338c4a18840a98c5d0cbe315437385e318ae192c7748adf00de292445e88c918ca318c33188390caa22ac43a88710e521cbc0fe866f037a26ac4fc89950a62186c099863d0d5216ac4108229189a06445e741fd8e5e195441c866302a631747748adf0bc62924129824f16de2f3c0e58187088e12ac11f82071886161c35d835d03fa04cc412462582a6317432f8c550dce178c62b864b1dd22b7c037852f0b1a16244c98995140227e44cf89ab0cda19bc4178253049e18945b78bcf039608fa3f3c0570a3908660a98c5d18aa31842f18c570c963ba456f806f18b6184410c8253049e2dbc5e786650fce22f44648c6518c620e43fe87f51b9e22944558c4318a63ea4255832d18991f9e32f86e702a619b44d589f9132a27dc297883710620eec31081a51899086632f86e702a619bc0db89ab13f226544fb852f0c4220c441988c9077a318c3fe8c4282a731740a98c570b8631520a9cc5d04323f843f38153127a2dbc1268bcf02021fda49ec65b017a0734103818282a708647f0807702a6056405e832716de317c12685bd179e31640e98665047e067a3f3cc61043200a462d8fe104ce06dc0de8bcf032231343fb8533127a086c3f38c5b1492175c3ac86db0952202463247e78c42168c3f383a08eb329242eb87590dad24f63fb8fad1fc2086401680291492399c0818de30bae1a7416247f798b216dc62a47e78c6a18ec0b9421984323172398c25f121a19c64fe89448bef14cc2b645098cb215c210ccc5b1fc201dc5248c550b9e16dc3298c5f18b20c9c2998fd31fca0564745826704da06dc0de80b1179e06440198c4d051601ac28f82190ad61cc439a872b0fce1aa42fb861b0fed08665248fe118aa16dc62c85331fa63f9403b85cf18be0c9c0ac8267179e06dc10c826d16de3a2c3298c5b0cbe3184715860d0a1219c445e87bf1f6119c632786710f4e26a42d389ff0c72198c49e88e910f2079a284cfe118aa173c62f83270b6e31646308ddd0f8614243b988e89fcb03f407b80329fa7194c05c856d0a1514262998fe1064e194c6308c5b14921cd447085710ad61f0c63280b101721424307860d0ed220240198fd306ba397a3f3cc630fce2dba7f0cadf18ba174462a4de398c214cc62e8fe10b421dcc6328de3117a15c432c88e89fc331842998c5d0c5a198c2b88c650e6a22f44744fdd80863cc27edc04700bd3f6600f802701913f5e33185a69fab0e1c4814fd398c2317462d8a4514921dbc3b487730d5231943e58809117a209c72387a111d20e1c0b083390d5a212c25b4fcd810a3fb23f3c7e718853f0e45e8fb18ee631927d6cc5d18be173c62a4f9193061c9c7bcc9a5138d3c8642f87429bd702c429b856c85c31bac17048b198aa316452488b118b520ee2f1883b0a6617dc324483b98be317441d884118c623347a64de786ae05fa6f2c18100c20eda6f1c7350f4222dc6314de182ca010c02f4ddd8f921cd44648c629bb723d400e4dd99d3e17ca3c7c78f0039375e41a89ab1bab27e44fb480b8dce22f42978673132a27e44d5478f9cda23d23c6c78f0d3a1e323f3c413208d16062c086db0afe31642d28289061a0c6c3f386630b5614cc2fa47e798ca220c7a545818db615fc62c85a50512) (ReplayFast.packedGroup 6 0x258a4a9ce6d12a5260e3578e250a920b344c18f790e4944c610f827498e307c4065498798e236440508b528f471e8c4c349ff8102010c4ff4f3380863cca897cd6f21bd44b60219091019544ae1118274a25300ec75a512784ee19ec19d91259c7638246fa8ea0a24709dc1e68389066944861bd827904fe406a88fc1e10335447635c885f0e821d1c47786110d46200413c83c506f610da7bac3ad104d256e4ad8f750a31245e43f86f10d5e1e5448b90bfa17e1d6a88dcdbf1b9223246e550d582c2435288cc223023e044a88bc9cb137d4456156837aa22714e441586630b4144462d086431155443e71d87491ade0b7c870c03721c1443643e88e8a21719ac0db510990be123a883c2f10ebd44166b88e6b058e1a8c1a951039cd63a12880c16d073e43fe1f18354a1fb1afc7b850fb89e63f7287cc62d0b4d43de1f182c0a1eb261448a80a8a1e727bc4f68814a1e3382471d82f705aa0b12877c2351c3543b64458848a1d70d5c38249e993f627a27d1cfa313a143a66b880c8a1cf38ec872c2df058523d609184ed0a8600e471d88f4a1c7382463048f784ee23da870c35903ca05da845c7932115437e6fa8e3b1c1525ae4fd896aa1bb37d471d8ea0a1b7399c86cc2292069435e040823303e20f540ed50d584ee0d640f088ff0671434e43f875aa1a307141595009905e4022867c845115d433626484b4a19700b408950c9806e3942863c1e51fed431605281e505bd430e1ab817ca18313447a543b99c760ee285fc9cf136f27bc4db50bd92aa25ba85dc85f0c9942e60ab8b3c923f269448f80f0a16f3f1c4e750b58fa61b24442838b102a3e7418250b385be0b12858c1cf03b542be03d80a6921b27f448650ad862e3d2a291ceb90a4542ae123816f03ae0d52854c1d70485429e042816104ee0ce419e83590796417a852c1e104ad38763eb8e1ca14707cc0f6823ea14306dc079c12501e5427e092909d842603b284dc29d055e0eca84cc86d0c990ee66b79098876b0ed414c83b8a1331ae443585690e913f9e436880091fb21b43a148f580f61f4c13b816300a60e347f388f511e223f44fe89fb13a62464485895701de02a419e82f10596425e1e582c2a12b0d5c225509387963fe2848c1ed03fe1922847c53f03ba029a846c3570fe13b9e7b98ee6a1171344477508986ae0d7c1e88e84a10f0db414150859d7212d2841cf7305853fce3058ff287cf0f9c3ef8354a1030bc404282c4a0ff077c0db507d9cd60b0a83dc1df014d41e61ae8c5aa0ef218c83ac4db11dd41ce0e883f0a0e30b2c8148d70a0df39ac160506d8ca615c2835c7d510fa40aa834c97b139727ec4e541e98102399c0f480caa0cf194c2b550659ae20b12831c60920c317f4324505f9ae20b1a82ec31b0f8d416e3ea88912055416635f90578dfe1aa282ac7d520a7223481550518de6390a81dc04320750ba617482e30729413e18a830c9f6f0bcc75883cd097a085c4a98fb709013f9e13b81631fcd3ac63e7827706b63ac2826c217209704840785049808619b27c0c0531f0141165db8e3b1c8d410e703817ca077395c7985039806e05f281acdf50225408e37f8788a03f0a5c15383b08ce319c4493501d8632056280dc0810199405e7188e9ca02700dc8095015823e048c0fb84c6a02707944815011808e3cc219bc6ad0f9e09dc1e68853096e0cda806c8911e99402e42188aaa0131f3c13b835b109e1be43f58efb066d3fa60218fe8a00f38ec6b78e0ca00b38ec7065003909a35123b1c2f30f32220c3b0c7610d021d8a800c0431c993ff61e183b09d4b3a944a9492d810a0b14169892c9ff7084c0de4ff99ee63c027fac12503793fce2ff86489fd33b843a58fec9fcf01ec8054c619c7631827f0c21503793f4e25e81bc9f8b014c10d89f69f8739ac1a94fb1846a23ea7d6c35d1cca1eaa71ec7cf06ba1fba70ac35d1899375e2968dd7204d378e735834e9bbb1d2c3a34dd787123992632cfbb0fdd31861e583cd18bb0b7c16348319062279262dc4ed00761ac47e2850492ff27bc4bf4c578c26192262ace2b18a735bc7f64ab58d5a2ad2626c4ed00761ac40be850518871c244954b6f800205f2524c665020e07541214a478bb22916522897c8eb3199429d8758948b27f44cc49ff9dc2032a3dac01d0f6a25ea4fbc9bd00f6048c4be8ea501d927666b782c4937b13b470a49b38fd6236c4ef89fd140926a635c8e3c92a30e240da494185fa0aca49ec0f101ea047c092812300f23aec0f980c8925b0b6415949058f261d7a470c1d707e122c67b9878890771a6475448379c1200ca41ac7d5204d20c60be87f7934a24b23facd6f0e911e7647e801c8eb3169c08347299c621d02389c6b109da00ec1828fcb0a091c264e989808dcb07dc06746e38e961d2233ac02d019519ce0c488248cdb0214065466185be1d1a327c7cf04ee1ac427687ef13ba278c4fd89d312a2260419c80050a09193635c87408c4f38ec721452d9122209a291c4d11cf507f637986f5115507260698c591492316c62a85111d36148a036c0d302a6087403688e118aa17cc62f8c5903fa1d4c61a83190c4e26ac4fc89f70392313414284a9061a14b2313c0d302a6087403688e118aa17cc03b85eb18b2317433082190cda193c5b780bd02a214b671b8c5a839308740368c6111c2)) (q (ReplayFast.packedGroup 6 0x1b3473291f113de1bfc03d91dc93df1ac4282897b1e8a14643668e650d8e27ba8eec07923b9385635880390a0a2614176816106ba05fc0ef8e15036d19ce12a8672a443396c7e1521f843606da8e8c07b0242474284ec07b0242427290dce3b07c64874161874505ea1af490d521d9c760b5416d921b9cae0f8c90cc1ad1d0a0d541b1869f05660bf41649217804e0a3a77ec6cb00ae188428c8ec5131a0e3c4428efca42b0484121821715a1260e4298982a4271b5415991b3075e0194147521180f603bc09081bca41f22343c4520d8f9e0d6c8f3520b85960b12904ce3b1c1248128e3c6cb137a25ec7a291c6a40f38943788829120148166fa82c8a407058c1c683389f2b1f3c7ca520190a61fc28ffc9dd239e1d1a8fecd6f203547ee3788764a3f305841ae833b1d260f2c03c8ebb058d47de73582c6a3eb058474a51f382be403a8f8c6b10076141438489e306be1fc442790529c2b057c70a51ef87de3b0a8f5ce571cca07748f581f2a3db0bc44ec51eba28a276c25e83a0a3d3075c1204ddb9bb614628f3c84f0fd5479636586f11e55478e4b489849e5713bc7958518a3c31b543ec88992055477e349895692b7058c02b895b067547760b591db9cd60b228ecc3ef06a9475e44291caa3ab380c1f181ad23a71a8c1aa51d1842e03b2755c0550c423aaa8e7c84b0fe1473684f81b4a3970e3c40e51c9810a35bc06651c78a32471602b81b49bb726244be8dfa94031d143a082cb1096107a4feced113f70e2c75849f98c4226243f349ef89de3d1428c868711e2409c0af825493bf21444ef914493db18648de816c93bf276c25f839e934b02944d280a693b7107421083cb13a70d5c1a949d18d2220724d2c2cb0a7e1d124bbce6b089d25d64bb897492d325dc4b4494d92ee253200ec9a50039252e4d2894a931f26944c7469393a61a4a3cec9d30f3926ee4e989d091f327bc47c492993de24a24dcc9ef13d926c64fe8dda935f27f44ef497d93fa25f24b0c9fd12c1249e4fe892691e327ec478462b936218aa4d1c9b1135d248e4ed8922932b27e44ca499f9402267a349c9b90d2524064dd86928c57268c315401d9202007247cc8f9003923c6478801c93b3021471d89d8a38721443cb87bf10ee36aa8e0ce9b0bad46fe36d85d6934328044d0862aa21f05848874e0f8ab6383a47bc16111ed46f60af81789f173e2c36b5197a32e23ba8b6d16d0469394e01b8e529baf0e1c6eb45ed8bda05aa70bc2cd1c2d38461668e1081ab199c06a51a38f2e1d326efcddf0f413ade75b889e9eff3dfc74d4bb984ee2ee2818d0310be5455602b91a28dc71ae437151518d9245528a3c2cd22a131c636691468107020c63851bb82c6448a844c35d21111d8e2be8762a0071ab4801506b910a41aa80ac125202931560238c54869b05b41a64ed583ea3b5276bc0471dad1f9e27787e6955b1bcc55640d1807203427f7c6211c65042e1df810a8a5313cc29448d591aa3fba817c5b7205d13fe27684fe9e0b011c7824ef5808e3bd2787c2f31e1d38fe71f80468a0b13b4282450189da1402281c4ed0a050cee13b833a8a0f13b4283451d89de147228dc4ef0a350cd613b8334867309dc19c433d84ee0cf28c5ce652315463637f918c87cb05bc1f250fd89e243f282ac6d520a9404627890108f8b010c3e24dd18116374235dc4f10d75387e1c48e1e8a1b13c42864f2d9d363cb22ebc4f30bad24be279892e9bd3014c6f44c5981a6316229ec4f50a793c4e2798f129d9713cc7654b79976e2de28dcc36b0fae200430485fd10b619247a883db06a5462e36a83a1231546de16583cb083146d61a9882507960e1c24151b386020be415951b18a821abc01d8502a35f19ac261825ea35b1b5482b51ab9ae23fb28d4c5330b46469e3168570a34b1e4c24751a382c60e348d0c6210331414636a9050a1771e8485d46e390da1b8a8cfc7a1221142ee37990baa33b18448cdc16106b2460e3e9827723060ce28ccc08d0591465e6ad8d5511a6357a8cac4bf090529b637986d50faa26a48c684bf09c629ac53688d314c9464e0ee80cea3231b548c7c387204d463636a889f1161462e44f8ea8a313198c81551879ee6395284cc6f32131461643e88c31fe1424e1e69092a3070cec1c59092a303130c210517f824202928bec085058d45ee792917990a21c9a82cc4f120b145de41f8876a2eb227c1858788a2e7196443b51718daa00c48284fdb89e23f6a8b7c8811029216642c886b0c911e3e277805702be1e3c28c516d82be3c5a8b2c6ff22c945ae704816b216545a64ab891193a624428b3c127015545960b582c8a2c71bfc8b0c16b20c9457e36c828ea2bb05ac162515b830208d41858112a2b3130c0db51578fa609dc3668163071a015c4ad833c9d57086c75551558de21e54869515391223dd28a8c2cb229f0214066514d8d72452288fc161223d452e3ca875aa29338ec6b78744a28f1f4c310838d10394516412835506ae0f2c20f514387da19228a0c64907da0d4a89fce67019544f60c08836a2770e1c1ab8824a2730e1c2f35137874214b2877c18121dd44d64028809217f42fc3494e939d2600726dcc8d7084127064fe89c087cb0e841f283549b6b36d44698db8936f273c4c0c9b70d250a4e1498980a26735c40674f79925605f2736c92913de) (ReplayFast.packedGroup 6 0x17fe72b8dda89d73a6c7ee40f9837a395c6ed85ff01f213ac54892430afe4a2c30786b11e46214c305887b0986351c272928e8c17490c2bf928b0c16052c89b82f3042e12f42708a61190a2fe481d830d048a0192305c6f1248615fc36590370be614fc3c9871d226e26fc17989cb0ebd17fe72b8ddb09d603e48f68a91248615fc94585ff0c16183c02192690ac2494442784c3206e3e646a388750c72190c41c8f6f11063522936c9bb141149a602a927524fa084c10b915289d713ac0de5249829240da275ca9123164a2c07c860f1cae06d427582451bb6085c36a8ecb1e4649244468e9f1bb23d2c0a584e0a493214c25e887b09ca300a122c2450c7608f2275ca91036a1b54765928b0c1e010c72b84eb1bb54416043853c952306f472b8a911bb7396c6804db78a7e141a680c08522092a4672b860f09da1ac430580f91bb636dc9248a910d921f34279903b00d2017442986f11542052c680524b86c60db41594d019cae06240e08ecb0d3a1a7c369892d104a0d4c186849c954313b42f990370f2614fc38e89bf1386111c4bf80070a0d2a4642986f10d9201542bf8a91154204dc17992869543214c3e6839f07ce21e45508a9f1a02278c76d87e91312203428e52499b6e376c3e680f90c1e1ac42b08d6f24a220bc43f92491dc23fa4067802f24e1492642784c30fd226bc50288db24771e4c2f54db7837a37ec6db91cd9cd6417e37f903f810a417a6dbcddb1b6e052c81f8853036a070431091cd0bd63a7c43d9248a39b02c405f86ff1dce0b141c784bd09c20c041db8ce2a38b26044e14db7a07e214c6ed8dd9105e21ec0da86211b6d40fe93b8ddb9bb606f280ec6b30f3e1bb26edc0f90c1e1ac40218e571bb613cc935903f010a3cc402e91c51dc235c473580c9203a0b028e2c6c90f9a1ac4934885324d940fe30786b101f2376c6fdc6d71d95376e30780550d9a14ac2bd8e2f15f226440018921239903e607c81bc85d31b2c2bc852b1bb503e691d81b50f8a471417480810c1e1ac402180f91be2492c30786b105d248ec3e291c5036a03e46f8928b1bf6214c378903f098621ec9478215110613946018d630cce090432388aaa51f0e841f18ec2a3fb25a44e4503fa38a183c72b85f3206e1e4c29f871d137e270c7be897f08aa001489b8215031240fa6fdc60f0d620ba491d87c5238a06d407c8df1008615848fe40f99cca1f1436580810c1e010c72b85790a56498c28c9001131225f46fd853f0a8235bc80d8fed01f2062c6048825042a0e8291dd23b03794a3618e84e2a47748ec0da52878de217cc81b87930a7e1c7488b82e6a4771f343e282e90102183c35880431dfa37c491d924b9dc243a291dc60f0d621f1417487cd1dfa37c4040925323cb158481b4efd80ae15e42958a7f23ca3bf2174c1b505d206f27bdc4e31a693d7638489e312fe270c4298e210fe10ba691d808100863d746f88f7b1dc20da406481bf05d21ea42f94f7ba4763d746f88dd925161f14040860f0086395c42784eb10f6130c94586d51cca17fc30580431cae061c0c491e12056032c0648353231622742a78f7b042a19240eb8c029ebb48ec94586d51cca1f1430780431cae14ac943866b2496396c7ae8353042a40ac1ed8c0b113a0902925c84f09d621ec925528b9cca395c1b192898a2e2092943d23b250b1b547329052a47748ec0de5283912a146a91dc1b51c4e1f343e280810c1e1ac431092831be23764417923b13ba1fa4426884f0ac23fa291dc9e924754a0e02b86210f9a0204358852b0a3626244c8897d135e24ec6fd85050a7e15040028fe92502491c417884f0fd14a061c78215033949fe3238246a4fb15fc295893d24f73c7c716524b8986492c69a4f238a5615ec791527986161e32275d273109e13ac93a92779d5e15842f55275898614ac2bd81251a5e3e6459944eb89d614ac6f88eaf22eb15842f744eba4e6130c37986d522ea1e942758a5b1a6a1cbc7235175a4e6130c37986d522ea1e2c272821514b604145fa52738de61b543d0888d1f7949c672b814b13b235bc7ee8287061a3b02937c3e3058d49b6378805309da15f46f789bf1e6a111c00a909ea4d73a6c71952698426014c8f680431cae15f449e891d010a35bc71d8fdd058e3b044b883cb110a0e3c25e8484a4cf0b2c29f8724a4cb1a5c3c852638af249862958a80a4bf02047da525d931a147292dcd4524b314fc8a352579cfa146a548c7cd0d9a188428e898915223b6a929c8530f9a1b343109253105e1e5443f84c31026495646d89b9140d494e3788e57206e17cc29f87930f761ef438e89bf13d2475c70183e31bea1a8c1a98355022e0db402c81aca4a339242f5524f86160462926c6ff22f9492e2728ee6a493130c41787af09d6357a43dc87b0c6221ca923c30b248b3ae473c4f238a8235944298d790cb215ac32188788aa7154c79186970a19490e36d8ecaa4830c64186523f87860eda550ca9f15421a4a91ec4d511d148ee40c838f1dcd48e623e8c08a46f0be4162513b8f9a206489d87eaa46b061c06552338f261e6c44681a28d7738ac35d5231872a2092917c7cf06b648b6849833aa4571be419d51758daa45d283dc12720f548a672881b689973eb426552279c12489673582df244738ec16351f18d6200e4282897b1e8a146436386830d96))) (q (q (ReplayFast.packedGroup 6 0x1f3441792da86c7001496e86d30dbe1a7c34a80f924d632d403d92d71c764b3c3e692cd1cae4b647f7805d25aa0d8c92583b705aa1ee41aa8e770e861d141f783190cb221d47b452d59cae4b5441252dd800a3b2a96dc84f10fe1fac94c8812a5b3014c364838f04360bcc8eb89f113ea24744ba80eb1c8a047c7b452d7800a37ea92ac7930f4220bc4278881097e495440b52d583820eda969c7e10d514b462a18506a59f001492152cd800a395c72d8e6b05be38ec1a982c70d3e009c78948a3842604840754005800a395c72d88a30fae3f0a963c3871d094afe356884d0f2a1c7a451c60f258e1b3495f86ad000a396c07c8e571cd60d4c35188a30a5626f4564897b1c12272c16482f1060e05aa451c1b51cae001472d80f9257e4b1c3668e6b06a61a8c2a480390d5a18849668e03114615fc3f3898912fa141a451ce571cb639ac1a987df0d461a7c7b9929d0f22023404788a31fe54b36963862100ae395c0028e5b01f24afc36687cd1cd60d4c351869f1d0a0e1c2a480390d5a4b3c96892cd23ad4b467bb8dd91d3e21f408f878b103a0bc40b589f100f6086c48e80eaa59f1f344178819259b27c4965c7090a0d4b2617882c8a58f0014962ce5b1cae4b1295fc0051cb6395c95f92c59cca3f0a0cbc1bd042a065a961cfbd0f1621f4178848aa57f183c35887cd0d9a001472d80f91cae39ac16f8e3b06a60b1c34c8e0915924af441792bf03694b0649089f4a57f001472b8e5b1cd60d4c34c80f90d9a38ec16f82c71c122b2495e82c305e23a141c38621103227c44fa898d12ea1f9c2bf8f73037a220495d52bd9c92219a95dc215098212224c1c21509821212002c0050c2119ce35c885f0e09001672b80051cca260c33952ad8daa4ab295ac57b0af21b54946c6ff111a38960b5879097f7195443c49838c1e03e474689830a560014947928b01f2395c5fd8511037a1ac410a92b51c4a214c2a4928ca56b12f442784e51a8e2e7c95a8bf89c4b49447b4853f0aba38925fdc6b1000a4a3c07c8e5717f6214c2a481bd251b0b3473284bd13b6259448889c501561c9439381210dde1bc43c986d524a52fee4c1852b0d620014947928b01f24a345fd81bca57338ec047853d8a9a14f295bc4e3064a0c8c2f94bfba51e12fc427928b01f208542728bfb17424ad46a652b38a7e02b2946c05724e649447b486cb0a7e157408f8e25027e01ec10d857f2525389608f8e3b007212f410a8c6b0156029c165807900f60b1416390f101fe0fb4270820b16c931ae952890e93070014947928b1cca03e47128853059a260c37886d520a621ec25f8c6b251a34d2712c0f91d1a03e4002928f25164acc0de8e3b097a085495b82cb1c4a12f442784e51a6a2e6c32e820f0415389601c8e251ed2261408f894d04ad4ade0c38b70a56b19740e5820aa5671ac4002928f01f226f44c2894d256606f2705c16b1c154ace25e8215024e095a958c11f01d54abe10d80eaa55b1bcc7234e5d8072150c72e89bca5571b5444f86f306161e42954c181044644f4704811d1bee498c0b54b71897a2dc45cd831d09c100160028610a54f1a8c7014005800a06f2952c97f0a0d43d687a8506a5470bcc3b044138d6200e428389850e1224544f187ef0fd2104420980ac959301542bd852b15924a8629589bca53f20bc43e8e78a53b0f8c94dc6ff1ee60b2294cc9af13d53ece35885071f661fc294bc96913cd4a5648a89e6a50f0b2c05249f780aa15ec29589f6a4e310744898966a2bb00e40f181270a8614ac4de897b130a3d1448a80a70156002c03c82cb059a146471d857922b9001600281b49ed339242f94efd9c1a0b1c1e584829dcb2edc2ac850c9803047c05240058c42015c36680f924e2001403d812104264a4c2bd857f18020e3c94a4c0181f2183c090807b0f9a395c01c86b11ee649d4417884f09863004166854901520f8c4878e851f8e0d5c3f54c019cae3002002d2710c421f343668e571dfa0e3c25e8215000a475c44289f512ea12242428e0905e20f2c7728354800b183c07c8efd071e001493886210d9a14ac9438e9f1bb204ec0a08f690dfe494e0b5878a9ed3395c34f86cf0db2492c4124efd9d8a1f3430786b101f24a4477e8f550a923da4704811f24a54a4637f8e02980349d441786f31d5e1e2c3c6869f06aa2ddc2528c00a4e303e41c3927125224a5630786cd00ae188403d812104264a4c2bf857b03c61f3401c92871d3e17ac29f80a7121627a479a881d01d621f4178878ca527147478f80eca5231b3407c81e30c420e1c938807b0242084c02b8197126e3df44c6891d1286147407582570af615fc17884c324e94a1e10a87cd105e20644f98ec7032d001631080570f9a1b3428d8989132226344be893b13e24a0440e80051102183c712c6b11c4a26f4281853f24a149c61c3862100ae03e40f187cd0d9a49c425e8215032e24dc7be8ec7131a250c4f9851b0a3a096412b881d23ae16dc08f927791023762938c38701f249c430786b10a5649dc7048ec524a63d542a4811f1ed149de18586210f9a1b34358852b24ea20bc4278f29103149d675c8e9f0f1949c631080570d9a03e428d89890c1e25f47128ec4a4d30a340348f12a0771b6c78940f981f218427b7cf39032d376e6f880ca952320a44e34a6184aa3aa2305c53f206d) (ReplayFast.packedGroup 6 0x15e42958f2aa69f4cd427780f90d5a1bc400287cf04ee1b2c223897b0c1e4d362a4934b8072141a905c6f10f2e0c1c39082f124154d2625884b5070e4d1e108819ca68b0f4c75384b2a66b490c30784ed000a4cd42758163010a03e437886ad0f9e09dc364838d0d26255c901833d06b60f2c6b89343858e4d0634e8ecaa66b03e437886ad000a1f3c30784ed0a9200e49808277088e4c6e3638ecaa0133df40ca47558d2e0b1a07dc9e3138a1c7a048c5450f2e21343df8dab0122363a07cc0051c7603ec3aa931b266a0d6c07c804313b235bc04286bb05f23dcc163900924e61b549a085611d5e3fb43a38fbd107241ca9a0c4bf0a5615ec6978cc3267f0f1427150098d761ac44fd838b12ae40244c6933b267b1584928533b8a5638ba997c1631d5503e6002875501f64c6c03d860f0d624cec07c932f03694cee00287cf01f61d5499a835b0c1e00e498d807b00aa13bc99281b4a6733dcc93a532584ee058c9925337935e1fb299ac1b51c7603ec16f90830eaa001498d80550f9e058c1c4821b265e010c0428fe9210231842b0833d0af63a9449e532f800a03ec3aa931b0436058c02a84ef04ee01ec30786b100724c0c4fb89b112363abc49992691d5603ac36a8f0ea1070f4c841531b9c7638240b589d9058a0b2416582df07964a7c98f932b03021ac408e822311c221143c8878d0d8e4574757529f86b61f3c0b1833b1e0e3b444af89eb26361b34310838d18e24a7c40c531ba4e6398475e475581f637ea3a7c21b263503ee71d80050f9e1d3c02189d91ade021435d82f1058e0f2c3aa86cb01f60d6c997857f036a058c4ad833b0a56255c2b0891d019a4cce08f8149042603c2997c00501f60d6c3aa8e3b0e9e35bc04282c70796276417886bb00861f3c6fa932f02ca44f49318561266337c480d532f8d960e248dd8ed112da4cc42bc852b12b503ee3aa8e3b0e9e35bc04282c70d761ac44ec80431dc23fa41e980c90a7e15842bc852b24c603ec02a82e881f7010c07d8e6701fe20dc604821502c91d5671d874f1ade021416383cb0d761ac427689d905e200143e7827709d6058c997835b0676255c768896d24861b241c68693262a1d54442821b09151d56250849d094606f41098bf10eaa2fa2997c0050e9e13ac0b18e3b1ade021416383cb13b20bc43e783d30712490c19e88851da225b4245821b262913ae279816509d54cb610d838903394c9e0ae816507120cf23a7c74f03694aee07a91c79f4a121a3a7c60f00724c9c277800504ee058c02b874f00f615fc4d889190eaf42740de474f800a1f3c95d835b264e183c358932d02c61b2c2778e3b04ee471c9978389079a46ec4ab8f071da21a4c4af896d266238343ab874f05963984724818919994cc68ca8f69027e085425e8480a32b220c8ca532f9c120d6c71d87cf21be37d416582c907960cec783895f1d1a107c20b884b109e12ec44888e8a65b1b2c27782770c42480c4ab8ed1131a1a4c4f587e70eaa31c2995c1811c1237d4994c23502394c9e00292bb06b61f3c13b931500f6183c276803924d6490c0b18053264b480c991c01d12b14c86478890aa61f4b2c4ab52bb9c76001416f930f25764c640da857f00aa01ec13b81630c1e4c0c48d9210a5774aec0da51c78af214ac8e352bb85be38ec70482c505fe437c706800518c243c498787cf02c60e2419e89571da21c244b6860f0d624a8495d8e49257a38c47b486b30d7a04ec26a52bb91064aec0de44d585661354477531f82ca13c45d8913ca63b0e2c36581630c42475c7ce833ca61f4c3c921531b833a3b4c19e530fa62a0b7c71d80050f9e4c3c971926b007213b4364931900f609dc0b18053071a4c0c3ce891b12ae27c4451833d03ea0f2c84a82c70992009c7f791d6a61f4c54002930f24d54c6617882f3262f0f4c161531580c638ca1ebc85707ad425619e833907964252989c9bf1f9d4c46836850ca61f15f447a860ea61b111c98041db8442076a985c55b0a194c2616590ed829203221ebc3d721d94c1e2a48039260b3a4c4c28506a60713b401c88f8a60325ec28352658d2a499297fceb90f194bf63c985f2a5f70f2c19d52f99d4e23a297bc7930e3d3f066f88fc0a5eb047c0a4821301d527fe6f889fea5e727747ca52f1909a1fc2977c181022d4bb60ee80aaa5d7047c08c52e7a4d24b9a974c82f24194b9e054853f0bd54b9610b80eaa5c72ec477252e192f64b760008502a59f263428d42018f2649a20f7c1ef04021922934c11f0be545be417916e81f31b54379889f25563af47de805505e23abc950857b024625ec79a80ee800b001493580f90fae05a496780051c3a49a491f4fb98d5a143429f8fb90e494b5e2798063106d0d8e0a787bd0be503e607c836325ba0b3442992d70de21ab430780390a921c9496fd2a513854b7600292dd2443395c91052dd8d3e3b2a1b1c3630c214b6635c84f30dae1bcc7b852cd89e61b6c4d4436386c6183a90ec39f06a90d8e71d92cf01f200e4966800524d64b5c1b18543243a0f8c762807b00a6048c2be92d9004e3b0416482cb05e202a407792db9e6a242a90ec0f90a8600149358039110a0e3c96c805100c601ec091857d04360bcc0778919123a24344b880a709120fe42454363800a4b74369836325b2017490e8ec0a5b3001471952d58d92)) (q (ReplayFast.packedGroup 6 0x5006a00932aa8232edc28686530aa2192290ec3d124395006a008229279237d49fc8119027e481434b87032621503e478890b0151503609f8f68a8171b2c2bc87e70c42183489b852d070e0c12a04c35d0c19501e1e883d502e5501601b93d9014d5006002803723aa077c9d88df52802500c9fc5401800a057c01b8df523aa500408f81192807084402b815f02f224d449283871efa45b4310852ca80337d4704920507a60b0434b82cb27b54ffe0ef80371dca4f649e853fd925205e29eec6490aae14328ead3e5276200148ea8229279237d408c811f027e15143cd93dd0a564fdc4be89990bb615e49fdce09269d4f768ea822927624f246fa93f9023204f409f93fb27ba143432985710dfa48129fdc579012218329fcc01f004204728ead1d527c93f3e06580c90a7e3f3a9fbc4ef0a5646c29facc430a0d4f3e1d083d1279d4fce3e7817d27e30bb418953ef87a20d529f3c04727cd4fb635786cb0196032429f82cb0e4226fc4e189cb12fe1d7c2888502a7d721f43ae53e987424f3a9f3c55b0bde143435b87c0a7cb37d472a53e387a20dac9f0c7d706a54f7e356871ca7bb1a5434b86b725d71f243c5528389de14ac94191b0a3ab4cac8ea800503be00dc9e4815f1bea4bac11d82331c12481475e83d305821c0c38082cb0de2057c0bc892b138a4afc83152eb9bea4bac00293c91c1248146fa8ebd07a60b0408e86970dde1e54165801f27b63d9e35785491ece1c829edc0370a1a14fc05593d982f24f36494890ea3ab4cac6fa800503be00dc9d8815f00ae18848ea811922da24cc4938e09240a0f4c0bb934f022e1a8c1ab887f00524ee41a951d5a7621884002805702be389c0ef803727924f3408f8e09269e21fc9dc8df507a60b0416b93d90276050408e802923aa0abc0e353d983be15149eb80890156242c7be915525214f5e3cd862110fe1bc42bc875b1df21f9a9eac01f00423ed29e9c3d11cca48729e8c03709f241ea9e7ce6506a94f360bc8bc322d94f2e1e88e65069d4f2616f90dea78f0f441cf84ae89f313e49e2c53f0a8614329e1c52b0c19204e41787cd10254f0629f80a6a77f0e1c1ab8338a77b1f4c6388f9d24054eee99593b998e224e48aa53b7925605e29dac4ef02be015c3ce4c5b8a56316a9d9c03703be05da9d8c0f90d3a48129d7c6af0c194eb609c82b2a43b05b490e53ab8102399c7da53a98f261d0a927c229249d139627282a709cd4e9e52d9050a4b7214492d9028a74b1b2c4e5875b0ebe21f4178882b1dbd4e8e1e084e0a7431a74368892d05ea0aca9cfc6f10d5e15043cb8def082a1c829cec2cb0a7e406a9cdcdf1273337d408c539790fe20529cac7d3263a4c529c9c3cb1bea3b7a3a7c16300a61d3a712c6ff1c494e4637987a11f794e3e35c85611c9245229c6ce9b27171b5c7895389890a03a42414231811a08c41f490b0a6df21649b78648a70f147473e8812a50326943c988de9cff39fc28e527787161f4c714816300ae188419e89591da23b1c4f5928118e204fc93b4e6f80ae1b2c01c852b0a8615e428c89891da225f47378502a70b0b344289029138e272448989690156107408f84c3270708a408c53818de20b3448589bf01564dfe1008720a6fb45a4055537b8d5e4a829bccf9d1039190629585790c814dde25e8486a6eb1b543ea8e091d7a1bfc0b582c9058a1e2c3c883211132238408e802b1352415c36082ee86eb0dd44004f238d9a1f4c1e6838b1e454dce42588eea6e31edc3a1536f8aba19329b6c7d300a64c928bfc07b03c645fa002c0050c214dae78c80f4a6d310cc16252059c120f4c90252cfa59e24da9b3c7950eb94d964258d4510c54d7e13b816300a63a4a9aec27702c6014c9824f23910a20744f889eb131a3b4479153558db6390a99ac7090a024c1e29f92f385be1d227d8c181075a3ec2791c33d001a146a77bc6db01f3018c7894005800a03e499a935f0c1e3bdc79181b4a5d3214c1ad86ff1c1205ac99581811e4a0b241e6811d0446238425e884508321e444af86d51e0e27ea791c35b0d5a4bcc79192e91d7a0e2419b52e980ae0d6c3e7862124064d54783933913ba4ba2979c16306b61bfc35687cf1c1205ac16483cb06763c1c9794ef7800a03e499a935f0c1e3bdc0da4fa18006141a77bc6ff0d5a1f3c0b18ef70daa3af41c48fa104364c1c02180851ae23b8484082c701923fb41e5811f067a255c768891d12da03c4961857b0bd14c1e02b816309de09dc03d93069f431b5437f86ad0f9e38240b582c505921e443c582cb1ae20f2c44687930a920cf44268fa112ad3bde02b816309de09dc310838d1dee4d7403c930701094d8e32c8870a5cb01ec09092e4a46f1bfc1689236a6c322243244ef782c61bfc704816b269e0b241c483cb1dee0cf29afd3351bf54d7627681630dfe09dc9a7932d126e24cc768833d07960b1c6b8807b00721e729aad1bb1da64cb29a7c3d325353af637f8f731d794cb60b1932ca66b03e40029335269e183c0da935189de1bc43e782770d5a1b2c34989571302273c48d8447137e058c02b935126aa0d6c8dd920306720cec1c383cb26ae0bc46fa857f26b71d949acc87d104d4d5e0428edf05821a7435182cb1d5240a44485355810a010c6b88ee10192047c7e081490afe084c6f980f126a70bc472a53518d96) (ReplayFast.packedGroup 6 0x4c5404893ff0d76049c0ef81610f9e0d74a209273098219aca22821104b6250c78390e3067551160c094439c1205ac08e54418d76077c01b942ea7ff1aec379815f00ae04dc8ee93ff1da7008491241378712179c7698304812302440db81370c1950863ea8255284150d6443888f0c91508e12b825f823e40da09bc25f026e024498a8f83000a50d4a1186f10d9613bc00281df006e1ab470c941b84ee506aa0cc7cf06ba5062a1bc2ed02ed50d65048e1984aa399470bc16d287d28262bc86ad0de21b2c27782770f9e0c4c4c08fd1139e0c147b6847b060d097e30680050d76077c01b8bb7026e02440c08f8304be3b940118021257a240c12a8e6511f60d5411b83dd1156209a481c1610f9e0d7463083db920605fa12fc0050d76077c5db813701224c547c1857904be38c41ed82551cca05b48138355104a1a7436886dd08560d841b381b90e861edc15943db8d7600dc1ed49039ea60cea1edce310bf6240c1c38827111e386212fc127098219ac80289d51296097a10fc579110a4014a1b4137812206dc98a8f83043e0f6c3788a09026e3742504c60d000a0f6c378821f1f06024498a86cb09de1ab43e69435141240dc2f5813b02821eec70b8277071650ee34989570609385e704818109e205b4735913d009a17841aa88fb0d4603fc1644a098f9a1bc44428795098220bc42690b511b605b45018a0913d2271440a92bf070e385aa1ac1df006e13c4285913d02da50be1c589029f871f5c7e143db843e3e0c0028ee50ab20084928860d105e42d4912421f9f06221404893150d9613c42bc821f1eda273c4aa942f008e0f6c306542f8af222143658f6d13aa244c4e686f109de001401b854520f6005446fcedd0c19087e98a8f83012200142bc821f1c622edc35d860d11be3f3e16f8e3b0e91237e0ef803709e214fc28588df1216249483d801302fe44f41ae816c9c332edca1748df9e0e0f6e70c913c843f22143cc84c10cd640144e58a0311be20bc3064091a62a001402b943501223f3c37883db027e40dc2f9853f0ab6155c2a58793006e087c26d85fb0c1a1ab4a26815f104e23a41c3884b0e3a26fc4e18f7d1252064c9f3c1790422077413a421f81224c541ed813f0be61e4c81b854b0aae14fca1a8fcf0de21b2c7c188832886382408c822b043e17eca1e43db81224c54a1a8f83000a4f9c30383db284737c46e8c55b206d0f6e10a8057006e077c1ed8935070e0e246eb88270d3a221c4478dd11ea14f9e7c18215286a02447e780050982508c04080471be24f9c2ad82e30199508e30681df0de250ec80192bf0142095ca118946a877270ca11c9291ca53f3e98a8f83000a1aec7728559004650ec1edc03700ae08540ef94411269024698a9435000a057c3658f830af20f6ca1186f10f2e024426d860d0d5a51147b689cf139a24a44e0944b0102011c0fb8e671f9d512e01b854502fa05e41ab81dd1e1551163cb86f110fa209c474838710964e744df871d0e3e14fc2a282cb008e399c80d539d80ae272c7be830708fe064a048c0051f064c5436594350af20f6ca1186f111063db44e689c10c1a024480192bf008e399c9ce5423976e1834a118e3109b623a444785fb285f38eca175423a00a273c70482df1c762554a2582c687b74c542bc943500ae1b2c7c1800528460f6c34a86970d321afc46ec8dd1bae40ac2f3887d126e26ec7b648dd8f2e220c260866b288a213450488dc87b700147c193150d96015ca1a85792846057ca15944f28aa3db44e78f031252179c1c38389104e3994443888f28ae011c2a985fb0c0e19247a883db06a9515e01b81df1cd605dc1ab834ea8ab015c0af887d104e20ac1c385e7126e24cc4dd89c51da20c1c17884751c12482c164867b067a39aaa27c7970f7e19ac6d05423842a1aec01b81df024e513ca2883891bae1a74a1154539d26275aa28c2151269513e80284c113aa252c12b5429a8521d72a26c887111e1924898c1eb2261512e7358389060951260e182b2a88f0b2c163530b808e4c2aa22c79511061bc44dd89c50eba509c95f544385e21d744e689c120061832a20c38707123994a1fce6b06a950f63248f4f0e020b22a1dc13f206d2f0e01b81df237a2f0c7b154398af22edc8028e3109b64434a1bc2df1c76219c7068dde9ec7057c7b1500591061e643b082df200950d698a8f830c42015c002815f0d9650d476389f323ae1f343065435871e0662a19c38f1f6a045c10882f1033a0b9c4dd8936a8631b2c2bc87e71df23db2a17ce0905be1d2416385630aa23d3aa16c38707165082a15c53f0a8a011c28654298e42509e1658e0ca84b03e434e8ef71c523e0c70482df058e0f2c9ca8e6aa847382416f91f69f870dac7e1542182da0dac412541fa7ee41a418354038d9615e428c540180ae057c0ca81930c420e1c29653b19e0e0c12941c69f0d3a0f5a7e4c4510896212c43183570d5a1f343f88fc90e393e0e7c193e4a3ab158472487469f074754753800528023e0c11493c927624cac6fa83d327f6015c08c84b50d9604fc448862125053e0ea008005006e475475381df279215249d88e09265637d41e982c102be0b2ca018057023212bc25a811f070e224405586211f06242aa0ecc6b0159506e1ae87cf02c250669f8817ea82f1f4c22354158a8641eaa09c2cb0159))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414002803b1f061e54441945d1be23e8c0fb8d711f82033c00f853f022e0bc43ae9415a54a273a7d1c8830d9602043ea84c10a6a35c47d183cb1a360bc470681170d3a01440c0918f13063cfc2f34fa3858e0b0434e82f1231e1d747d184889a3750542434535842208540c08fb4812f03fc9038ef7020a00140b08091012e346c82a86d50a6a04fc704816b246e1bfc3c582c5022e1ea416b805900c2434229ac0890daa152435787d527ee1e6c4bf89c30e4e38240b5923722ca1bfc425878b058a1f2421586b51001025e07f80910a921abc08292070faa3bdc002816104ee00ec7c186cb0de2516c704853510c6136ca2f8df720ee23a402b879310fa025c34b92a51386273ca1440978a921abc01d84ed10020d5c283897b130a25fc47882ed138605fc04b8720a8bf1bc436580050a564fdca0f85790f2e25ec69789cb08d21d6a29ac091240e3bdc07f945b1c120414a2e813f0be640dc29a86970d6a517a29ace090faa194c2b984f50a6a1aa4368945f8f820bdc16882c4a8bb1e5429585790f7e35d2a2dc0ff012200140b08d1aa8ab383477e94159f461d7299acc4302f141a6378879511061c8488b875c9a371524357803b27ea3942676c5490d5e00ec96f936481ff481c77b810501223e0c35c886d20d202043a580ff0de649cc37187430ac21e942958ced03ee399c064802520a133b643686b90faa13049d384e904970dcc40040ffa0d21d2c040810510da1ae490387d51dee02447c180ff03ee399ca2280c9019e0e2400f8561022e318429585791a3633b4142810b100103fe7c19069200e0204082886d0d72481c3ea8ef71c76318437185611002024429585791a3632442168423175e34bc128824b166603fc6045069820a21b435c92071dee00140b0809100763e0c7048e3b05be318416287490e860bc40b5853f0f261b2ca0a8e5120d2255c4dd87090a0e4cd433c852b0eba220ca065069800a024401d8161020a481c35c886d1dee38ec7048f8318c20b7c3a4853f282a3944162816b0e861e4c17887d528aa41a46fb8389284a0cd2834c6890cf61b2c2bc92a120d21d7aa2ac00502c2041490386b910da38247c18c610faa0ceca12c3571001505643686b90faa058401d892512563c1c384880106ae0cec33d8506a5df00bc828527786ae0cd2903c105000a02442768f831c4e481c04094150d5e35c493b816b0dfe0b1293bc1611ae20e2c3e982770de21a4c76d8957139a405c19c90a707960d5c34b86a30582200417888630f2a0b9a903d3151f061f4c713800502c209dc04894151c124bbc90391dd202e255c38493f724ee37da903c6af09da481c378852b0d2637dc4f8862123ad4bbe0b08e090a92077ca1291dd011205ac80b895712b2244476380ab0922047c97754258d5e1f4c13b803b09da1bc49865415a62a041400281611f061ae4a0a8e091c760b7c63082c5202e05ac4ab93951376087c6fb541590da1ae41c581611c1238ec16f8c61058a1d0c80b82f102d6255c7688885137625b477e84c11bbd3cde01d9414820b00147c180910d621f3c1ae8105284a3bdca2a816104ee00ec2768d71289a0cec79b86cb14121bc42238df112f61152a2cc6671155515604081610e965134630833aa89b00ec4ab89590e121fdc282850702fe14ac29f81dd1be2033aa12c00506ba1f3c04886b104ee00ec2768f831c4e0e2c182871312ae3c1c76887090d2627744f585070fe245bc29f870b24a214aca12926a820b00140488f83020a3bdca1781df289a06daa27cf0706755136358827700760e2418289570e124ed404c8506a85f0d743588161007605fc49587090a0e15247048902820b1f3c04880050d6200ec7c18e27071650bc18281df12ae3b4438489eb0a0e45bc2a485432819024604881052765512e2fd8648886313c45db92ac820b04142188081008e07dc73390e8a88b060411193aa886318347c18091000a041498a843118fb06041119442886700dc0bf44318f9e47740b0835d067625647638957138a00dc13b93b51c1205ac37f9165058a10ac16582df086210cc3568c7d0daa38943c5888d0f2621343938099172531f61c480570c420ed49de819d08fe31f2082c091020a4eca9ffc93b06254f460b68fdaa76739ac8b24105820a1832946c3c909d1405e3e9838b067904167c18091000a4c549408181020a405c0408f439be23d0a80bc00506ba1f3c0b0809123ba0cec4ac87f727650416002809123ba041480b86d5251a1ab44268bb8a6c31f6c815528180ae04da8b3c1df011215148b351dd879645967049164a02f1f3c08286ad04ee024498a84ef1f060014713838b060a255c4ac89110d263b1c37784911c1205ac0c08117058a047c1658d7103be39e62a280aa820b02443798bb7020a156475782df0e892b061b58704820b041430647318f42219a175d0bd0679041635d8127000a077c5db80910de64c542788f8327fe511495691dd02da1cc471887a1202e1d0417582e50ac61544940822f046e081c082804102b62af456085b91571041627881050bf64d8473c528182da060400288fb03720924505c6cf20391cc635d8127000a077c01b8bb7098219ac41788810e62084412d89491296244450592808e631aec093800503be512c39893d0a89701049ea93f90632056aa22c0051f06) (ReplayFast.packedGroup 6 0x13c4048903d0fe6025c0c0800503c20d7c35d8205024e43542bc916102da3824878816b106e045c020815aa2c31fcc048800506be078481e86bb040a049c86a8579012e0604a2086d522ca3894a2190dd908a238286ac4bd17162e7c55e8323078a138281ec09726551fce04b8259830238ca04bc091000a07841af815f262a096401d86b1189a05dc295892b124e1c244a285070a7e025c25e82152845025e3f9809725211fce002825900761ac4048835f02be07840bb892b0e12141c29f87f713ca24a44b18927128a24947be89cb262a3134295805728ce494486a84bf1106213c81e8f630bce106c3f988d31c6e11b43b050d5812e3b1212cc097000a02440f0835f21aa214c12c8f25252212f4210936712c53a863c9879b25fd0966002809106be4c5404b90d50d5a214c0f086f11d4212f410a82591d463d6e4958927138a251412b811f1dd5096602b8ea3124a249c7a28945280609642e882569d430014048835f012e4354356885322c23a8401b90dd26153a86002809106be4c5404b90d510a61ab47ad91610742399402b84ef02be07840bb89251256249c7be89c5128a3a8410894012006130c29f94229d4324a44b189250122214c750869111e201e49cd8df5059a04740149144a2c31bc40f0879722c2270c9b3c9291d45458638e942b21bb1a5c70150d5800a057c04881e10d763b1401b84bd042a05dc493894504ae047c0938f838ab240da7add3150d96025c002809103c20d7c3e6862128ca3b147518ea18d5a0244429800506be2f0e3fb89e50fe1025e98a84ef000a057c04881e106be1f3c94080971d7a1b2c5e1803b0d6205dca0d89250dde3c1c7048df51d420cea676c41f1fd60cea5e1c005262a4a043e7827709de02440f0835f0d962f0c67686ad0de21a4c4958ea299db057c35d8ee5103600844928f0721ba0cea5e1d3150d96001494087cf04ee015c277809103c215e45e182050d76214c35686f128363b6c3038f851312082428e8647046606445fd8c1c97870d7c5c58175878e0dfa04bc62102be480c1c6895921aa3b1c7ad4091812e4ecc04b817522c2517c98a80911f061b2c3788bc3027e50a4676920710c6136c83b88e90f264faa903c6f111064d9a676c9cf12fe1abca354bc3a62a2f0c04b81752842015c1b58f83000a33b443187050d2a51bc4bd8f7d2273375c2f34ceda2c21bc498a86cb1786025c0ba942100ae0daca2f8e6501223e0c00288830f2a130467680811be2481c10a8d1b0eba0f2c4e7834f1e0644e2676c6cb06d633b407f86970e0905d604b8bc31cca05d4837c16d04aa50fa0bac09702ea4eca775c5f3206e1e4c775417581224584357945f262a025c36586f102ea04fca35897b12fe272c4e1947109b617cc81b87930a7e1c8438e82cb109644343ae82f11c1241baa38c60b200505d698a8057000a057c048945f00763e0c0ba83a7048251bc4bd89851efa0bb42f391bd02fa077c1ab80811be2387c7da546f81224584357945f28cd51b6165906ea8d7001422ac03b08a9353e26088831a9e0e9c4555469a3e6033aa2fc09717864c5400280911f063eac9d9543382be015c4784f6380ae3d8a7d5c52b0d9615e4265836b2842015ca0189891e3a25f44e793f7200a19ca265c03b0d622be42828057130a05b412a82ed09952f0e04b93b3262a025c7d5862102da3f0c7c18091262a45845e1888528be3eac04b862102da3e8c37886af1c4e001401d84ed0f9a51a47048e6b12f62614223891505da006400a817d06ae0d4c68086a30a92077ca0982c69f573e0c048931522c22f0c442945f0de2389c04b946b027e17cc3c98fab2866273c4bf94689f5751ac7c18091262a45845e1888528be389c3e681b728d23eac8eb546b9f06024498a916117862214a2f809728d651747c19315000a124449b870928d151ae7c18091262a45845e1888528be1bc43578e27012e001401d84ed0f9a51940b68e091cd651a44bd898513d2111c176881d00320e1c742835506ae1a8c0bf82c703be35c2a34c09122c21abca33c0050076115428385491be15196248893923ad517e29585790f2e517c45388e51ae92f0e04b8bc32765518e09d81410bc1458e49c819c9787001404880971c4e45847c1888122c64c545e1862128bb05b47e14bc381224c548b0945d0f2a1bc47c18005012e389c44091630d5e00ec5e1813f286640dca30c9cf0a7e4a92a19c75d28533824903cfc305e200a408b4bc38f2a1bc47e1816d02be015c5e180811be250cc0148fc2a2c71abc01d87cd109a20bc3f489dd13c6272c4f4870910264ecc2828e3722a1458604b92269f4718840db48ad8f9a45bc1c781b68a7b1bdc045853c914f14ac2bc8d7a87bf22b431c88a681ff1abc2a48e091cd60b1c16482cb05e241a204bc09701fe0dce0409162820b0204377916081ff025c7c18091020a481c77b80ff1f4650a46f888630faa40dc2a7855f06e60f7c1f085fd20c650d4334902b104e48f411b86dd07610dce7d18f83012204149038ef701fe50a404b8df1000a1abc04088631ae217cc3dd87bd0faa00ec16382c10d2e0bfc400837706e60acc22a803d130a03240dc82ed23e5516e02b83890bce3cfc24054298a5615e43cb945f1aea136447287c31af61b448354fa381fe1bc49038ef70d96025c04080910d5e)) (q (ReplayFast.packedGroup 6 0x4ba2919c0970aca04fc6e8809108ca214c37886ad0aca50fc04b813f25fa1c7c048800503ca270c494835f02f51596002809726fa399c048846510a6011ca3991dd1e4a0d7c919841f03ba020406585650aa62ad40b5916502320fbc1f6822b289548ce048846526fa011ca398f250d5a214c002835f12c625947e389c50fe21ab434487cd1c421c7c919942aa8e7024404b846510a61ab49be9255000a0d7c378879728e61c7c4df89c9139625a498a86cb0af20c1c7b6846908ea1062a3ac41f08b61082a39c4650f2e1bc4048809710a61ab49be92551cce0b2c8a3853f0e3a26fc4e593150d9615e41838f6d1c1a21f4442882aa4ab399c92a547193821c7a9bec4650122214c04b800506be00dc0f282cd26fa477420f8c7d12c651be0af9399925205fa9bec0050122025c23288530d5a4df4166854503ca0d7c37887970e4a26fc4e489cb12d2107c210845b060e0b9c77b537d859a1514114937d1226271c3938df50f2e3a829bec0af023e4e62232c09708ca04fc9be91e4a8cf0bb44f3537d812e119474c8091281a00140f2803b109e04fc1af9255097e382471d937d1bee0b2c0af84211cdb39b40bf525584524e6274cc13f1f05119604b800501220d7c232803b0d62495471486f30a5614144c2891505da3a64a22944982be05f294fce271f46146a74cc03b0a8607947058e98a4ab001423286b10076025c048835f2892399ca228d6f02be49540bf81dd019e14fc94f9314a8930014358803b01220d7c2a181e50a0e2614176817f001a057c1748258a85f077404b94451cce0014358803b01220d7c1658415019e14fc7d987cd1dee4a7e02b82e8a4ab0014358803b12561c2498a903d8a561412232d03d012e024400286bb006e07942328e290de64774705816b18fa4a7c2188e271f461f341af815f071e05fc92a89250f1a27a443e881c9c170b2c7054465812e11940db53f9806e258c4b28929122205fc5c6c01301491196002903d1c12024435d81e5006e240c8788e3b08ca2edc278809706be057c0bf892512521fdc7a289cb12c627945c6884b109e50bc1e584170976512416d93150d9615e43f386211c8e1b749fc54499c7638343a19315221a377aa17d0f11c7638245db84f1012e0b2416382ff262a0b6c36585790fce188472393f98da24e6e0e29448971b0014048835f083e108422d845f097612fc5c693150fe21b2c2bc86890ec92e2e107820c970f0f141c2446581221aec70482cb1c760b1c00281e5006e2edc278903d06be240c1f6846510961d242b1820d170e142c89e8b8b02be4d9e492817e88cb001481e80910d7638240f2803712060b2c71d8e0d012e0d7c9be939b044605ec49287f71396279412c86cb0af211943b2867926cd1196442846508d609545f4539b812240f4002835f012e1aec1658e3b1c12079401b890326fa12fc25d82c505fe38348788bb709e2057c0bf89250fee272c4f28b8b008201345c687f10d121a0c3e587cd0d523bdc95a86d10ebe1d94159879310fa38e25c6c6770cf24c542bc875f0eca1e4c43e8f4a971700140af82cb01221aec71d8e09058e0fb416281e5006e2edc278835f0a1a158c1068b8725ae20dc2bc80571cea2af404984ef144a23c25c3c34517162e1c2db8b8ca6fb382416383cb03ca45869f5841aa07b025c002822922c200ec358903d1cce4eac927805100c61b2c2bc91758a562be28b0c6bb207b02443f9800503ca025c114835f265637d4762920902be04649fc87cf0796047c27c937d06753e5e9cd890e9a9f258c4948091000a10ce0f284328fe70b2c86f4097800a02441af81e1012e40f425e91610d62353c42987f31f2e50a48ee8ab528bd3e5e3f980911a9e214c0029161007640f425e809703c20d7c1668df10c161ac47d985070f961f344c289b512d2106a6a7c7f31a9e3abc7cb8df122e93e5e048903d1a9e477437987f3000a4584358803b097a025c0f0835f285e517c42792511ed214fc08f8507130a38240b589151f2e0b12a2fc6b10836258c7e387f10f961f34a20c6d504aa409a6a7c7f31a9e506e6f891e4a6cf1a243f84d4f8fe600148b086b10076024481e8097030207841af942f1c1238ec878816d26ce353ca0d884b109e39243a0853f0a0e261448a82ed1d31353e0028091012e060481e916103c23824878942f02da4d9c71d87f30596353c425884f1c921d0a9b3c205097a07841af869b0d7a00cc02782ad070a13845c24d4f800a40f404881e122c250bc1af84bd1c1238ec16582c707de0f2c10287f30d6200ec20d896312fe141c282853f0142494486a84e51c6e353a3f9c00522c200ec04881e106be1ac43f9852b0a0a4bfe4c282ed02f54586048903d097a025c00281e106be458497f88530d5a50fc210942912be3c1c9b392e989e20604704816b0dfe4ba408b82c502da0504177804d006550fe16680471be2156c8a354298de200140f0842112ca2714392871f0a7e48ea97fd161207a02445db85591dca0084002835f1c764bfc165941b1096213ca11ce490e81506e00284bd03c210849f5c963273724a40bd52ff9c761d241638745107e195443a8e48a2c3024481e84bd0fe6025c00281e106be458442992ff1e4a10844af89651e0e24448b39367a7a2058491752ff83c20d7c2bc8a0927a2081409390d4a2c3) (ReplayFast.packedGroup 6 0x45943c6887d155a0f2c7148b83027e17ca5c1c38f097a08547a08490817302e4995437b816a0244002837b03ba07946f88561144d0dee05a837b2835289e6b780ce86f70dec05a80970d7202440028e3b21e22e0c724885f1cb2193416582db0a7e156451385f294573a5c0bc4a279c1237dc102932b097a047c09d804f0156242c4888f0712d6259451387d5136a3b8c4004a27a65612f44428b9b0fae05b489e8a2b1446289c3a984e1078a46d25cdc161079a405a5c1c091000a02d41bd8e091bee081499584bd21e2139c5cd8b9f1c6e2e821bdc0b5283602d41bd813f1706353e81b87390be52e0e0028091016a02e41bd940d11063a6409f80371c7652147069037000a057c29f85f30f2605e4492892b13961c243ae86718cf2141a312c359071246ec205d0bd23290dee0028091016a02e401b90f11c76382425e8215040a40c412b811f206e17cc72487391106139c1638bab16ca199c8f440b9806e32d476292091bea1fcc1e580b90452189205cc359223e24944948f7d12c6455420b841f0976130c4258e49201902d60488005081602d40f281e1288902d62058181017202d437980970122001470490f102d631f416288b92886045c25e82db0ce208140ad917102da06a4156835907160dec5c1440b816a102c45cc16b13b1229e29f85008a3700ac828440b816a38a4232852b000a015c0af80b90de6025c04881e51c16150c704816b081602ac08f8117023200ac10890511c4e0e3c31092cf0339102e00280b51c52119401d85430a56243c4bf85008457057c9ed40b9a65602d49558e270616491c7148091000a015c31080b90a56146c4c48991121a24ec4a6916d0232047c1158e670a8607943f980aa845707848d740b9816a38a4002815f2556491c04886bb03ca1fcc762920901720d641e593bd1172353c20f40b981221aec3f9800503ca057c762920906b20f2c6a78416816b08ac0c0840b010202d47da822f288a024400281e108ca09642bc852b175e02de32b8208816b11944538091000a102c115944503c251fc04b86b9023e04d4098924f0fae05b402f80b9008a02dc05a91e310be1d1c3a487b10d3a178407c88250af20d5c86a51e3812212f400281e123c5493ea3f8091081608aca2284bd000a0784040809702c20d6471d83b91ade493c77b857921aa083c10448a7a4c613ca115c00508ca00ec11588a7124a4c567a286412629229e048800502be229c202817c914f46f4002422b88ca51fc9ca840b0102025c35c8091000a52040ee81e11cce38ec6b782c701920fbc022803d27aa08ac453885f0ce60d94a39548188ca51fc9ca840b0102001404b8091255238ec1dc8d6f058e0fb4a40801f00c603242bc852b041209bc697548188ca51fc9ca840b010238ec6b782c707da0fbc04b83b90d724aa47da94810456229c42f86730e920d941b783450aaa51cc324803d09ee3cc2453c8831156229c98a54858d8e1b2c07c5481812e1194a3f840b01024e5404880051c760ee46b782c707da082471985790a562eba9cac091000a0d641e6939523763bdc4ab898d0c814aa6002803b023e399c91cc2152467095c818c565128d102ea3f800508ca025c35c809124663824205816d247240c425e84bf0272217c382836f009e4aa496b52398302024400281e51f6a088c1028127157a15e49355031a466102c0b6818101220014232947f21e219c4818926a8ce30794102815b055a01cc2708a23106d102e048800508ca00eca3f854303ca382491986712472102c8de892512563d144b5891128fa045c7da82f1042252043208ef7110a0e3c24546418d961902a40c00503ca150c01d83f7015a002ca3d8e328817025c04884bf10be00140f290f11c76382435c811f027252048de892b122202ac165840b058e1d0c3a483ed0f62521416282ff1cc552160f28b932907194c1065481812e024425f83570ce548e6338809108ca4c54818ce3b000a07942a185790a5635945d78d2f0cb609c45c58739206119c6002809128fe07948789233012e081425e867106ae19cc8f1c4e523c548ce048800508ca51fca4081811c1248cc111811d05e2520c04883cd000a0d640b089cb1e0e405c19d83351dee1a2434185790a5648e43b2548386b205840f2803b26cd48cea408181012200141ac81e5040a48caa40c091079a39bc9ca8ef6a8ff4cac2328091000a437c76292091bea0b2c6b783cb0a860794a3b890b124a02ac40d811f270551f6028806328f714aca015479807646f2a3bc091000a0d640af8f451e0e0cec34187d30c823bda8f1c79923c62e9262bc60118ad51ce8788e3b1c120b143a182ff0f620acaa35c16d104950be2b2890ea6fb0584927c2c70796221480b838b1da225b477e5233824e43542bc8e32a3c702443e382af0dd2138c07c8579173d19c60af81e5006e049c25e821504ae19c40bb4565925246f2232c60d012f0244002835f012e11943568565246604fc9be8f25249e47746ec946b23c639829bec097012211942b29233027e214c37886ad28d625fc4e18eeaa5d31ab42a482cd1eba141a919c0050aca00ec23286ad012e02441af854126fa141ca2289851eba057c1768f25285e05fa2b2c0970aca04fc6e88091012e159409f9233249e4774232943f000a0d7c6ec8e6112c624a401b81e51d02))) (q (q (ReplayFast.packedGroup 6 0x2f41858091016a3c9471480b9012e00146f88e671ca23a84306803b0d5e4fdc4c2897f05da270c88f8f550e4102f605c80bd1be2182c13e80b90102060405e8df11f6a045c17880b5012e28ac3578005007651144e994850de202448d782f705fe17cc3c987bb1d3237dc022803d03760aca05ec0b904fa511404889d3097a060404080b5000a02f408b8fb505e2402402393d11bee0d649f58ee2817b025c05a8e51017209f430682590af214ac5d780bd1ac9402605a8005283e49aa4e9d32b04fb02e44e98df10c1602e44e98df1016a40c497e8081012e28ac357800500761bc4891827d022e40248d0c2cb1d31402600f8df10102468213ec091016a09f404b80b913a628ac3578df120624bf40028081196a448c10890370be6015c01d815f290a1bc4178831b05fe46bc3dd91e323420b2c063872127da40244df51e3808a00f486851af90a2481c88bd1171a89468613080c8a24740c405a80970172274c51586af1be209f4a42809127564f5408c805900c20bc417b90410be61eec891903705b2031c15984dd04e9448e04880b5290a09f405c89d31be2025c51586af27aa04641789041206217cc3dd93ab00c201640148cb5000a057c8918359289a3a5a891c7d71cc620941e182b30d820a0a834c15f06b223fc74b5041a4b6445c90350318172274c6f8860b04fa001404880b90102274c6f88cb5016a025c51586af00761bc48919031022e007c0148df72082270c97e8720a083057c78189291bce4102818c0050122025c05a80b90102521413e89d31be228ac3578cb5224600ec37882f1206237dc2f987930e4226fc4e189cb1efa25fc3af8f631c6e140a818d0310fae085425e802323420d948208ead20d1468601e81c6a247085425e81191f6a0bc401480592062071c3eb83652082387c834c3531e060f2c4b78480a063085425e83cd28b5274e13e80b9010202d404b800513a603e43068ba1a7ee225432040f9812e02d47288797290a1bc40488ef701f2018c442838f0d3a045c7da82f104222e8417382cb13ae51544ba900d87ee122a728c5410d7e50aa6fbc2cb228e032432d81cb04112dcea0f860c93a709f405c80911cce119425e92a884fb09f429f89d3017237c481b49d384fa02d42a0846484fb00140af80b9010202d404b809104fa37c4515803b0d5e2dcc6fa8cb5022e04640148211045231f488f81770fae0f8c4e94c7d924a24ac7be89c5205250025b9cdf101020b2c6fa81170582046400f83e904523f048a3865b041128ae35f930a84fb02d437880b9010200143cb84650d5e09f439089c313db24a4a3c427d816a00141658df5058a0b0434e83cb07c603e4a3b897b27ed02e605a80970122001405c89ed04fa2ae40c080371c1205ac63e8117023e2dcc05786af18d509f605a827d0a92119213ec091017227b48ee827d016a0b3400284650d5e28ac6ec8851097e10744b289c525fa45ea515c037023e04fc25e923893db4cac04880b504fa02e4185927510a20b340028535a2ca4a4475e83cb06b2107c7f58b82817302d404b8ab913da02e40c0948504fa024405a82cd000a025c7048df7097a28ac357900d022e14d417882f720d240c44b58e510fae05b486a888504aa20941aa8365056a138403650d58912121c1c390bd87960d52728ce09017209f47288df6a06302d451586af000a00dc980500d8d5e00dc08f8c6b015d3d061e484e0945727b4048827d017200147048df7097a0604a4280b5059a025c2788b73022e0bc417b8a2b1396481c72887d702da44f402682ef00da13841e083c5104939464f68091097a02d41668005006e0584771896312523942515c2cd006e242c4928a2a96e713c410284bd059a047c057891112ca3b8c0b6913d009a382c2858b729dc70d641e6841693db4cac05cc0b5012e2ae413e80050122025c05a80b913da1bc4166803725fa11943578e99a5be1c8274bc15f06b2448a72fc057071e46824f6c15f059a00dc08f813f097a085412b8943128e25247be89291222206c0bb80ab196a0d5c2a489ed208102e605a80970c1a15240028df501720464114827d196a02d40af80971c12045c048860d0d5e08440148057059a4e047be9401032a214426193850c4250a41e587d506ae0d641a940b9816a025c05c8ab98a92183205cc11f017109f604880b504fa060455c8e0902d61bfc63e8117058a0c7c17782a302b52ae613e8181000a02447048e5f1f6a088c102812715722af42db8abe9cbf024405a87970de20b3404b811f1ece1832705c31f05dd0dee0b08359079a0cea13ec37b016a024400280971c1638a402b8e0902d61bfc162827d022e18349fb852b12f626147a28f07122a459c74b929f0daa397c3c586c106420bba74bcb9b26e909f62a282cd023e0c7c05782ef121e09f413d897f27ee08aa705c0b50a8a024416686f10f2e11943578721262a26fa5d0c6f1110a0b9c1c789cd13ae27044ba872309120fec2454b838fa6480a1bdcdf502764cac05a8545017104ee08f8127270502e6002815f012202d401b93d9015d02d60488005016a079405c40b5816a506a05cc0b506f63abc37980970122001470490f102d645943c682c50f16211416d869f0db21b3c05c8b830302510c08b88e10276518c0b68e6310492e0e0028091016a02e41bd8eaf02d6) (ReplayFast.packedGroup 6 0x14fc048857d19c233fe7658ccd8d3a33fc17a82c4977b40c4204804701721e5c048857d000a40ec05f80bb063e143435f86b70d860d7c42987c31b562ef4666887b17f607841c2888b1c7140ee81884090172001481d82f1010a448e16083cb07c62ad43064eb586b209dc0af8eb5124a3c1c478868f067540ee08f90310812011c05c80910afa014c002903b01de03c403c8213028e43a429f8ce119fe3b2a874c50d0d561a5c35f82c710a60f2c5dc83e2a1cf0e1c1aa4cff8f2e1a7436d86d3058a0b1c3e183e3093a0e3467f5031812215f40299031000610249a9903b213e1324077811f03ee03d41088274a07702e43cb86f1012215f475f89d5060e4c6c3af503188124d4c02380b9000a286403c83d31ae20b1c34e869728563b2c670c30716e6273c4e68f1d12aa2704801940a94331e5c37880910afa014c002815f01ae047c0928a1783ee274e04290e8881302e43cb86f1012215f4029800502be00dc03d81230a8a035c604840913a60b2c50c8a17281d302601b82cd015e242c48989c70e422e5e33e867f11e1274e048800502be014c2be80b90de21e5c01b807b0246035c2a28409059639c416880a90562242c3e18a99152e23c2204c0b52632008404786972621035e07784091d7e1a1406b48f5812202d498c80270d3a3c4a204c0ef1e863afc34380d793aa1d7a05cc0910afa001405c88f50812274c6b78091000a15f405c88f50812274c8f68f55172e338403c80d71c76276416383e3094212746048be90a5640ea670c005012215f405c88f50812274c7aa803b09da014c0af88f1124a021471d82c722520f8a5cbc005007613b4048805302be2ccc5768f430a5601e49218e3b058e0f8c24e838d1621274e01d84ed00a6057c03d81230a86079450b9321014d102647a8005017202442be89d31ade0244002857d017223d44e991ed023e00ec276805302be3d547a180791c76276417a82c707c6406424e835920622e5c29586411a5e31a44c48409189f249c0bb4b9784da2e5c921838d19c210246274b97972e40ee1c69242a06301dc0ac4f5584ee37ae0428e3b24dd274e08f803b09da014c0af807b0a860794053890b1e6a23c40778277144a2a1c1788e3b07c6196c6f582c891eb001405c803b09da02442be805302be274c47a91ed0e963d5409281f71fb238cc3c7900980f23a823c7c005007602442be86cb0a5629fc3c74f55942e3d1e75080791e873d0c07748f593a6001405c803b09da02442be805302be01ec0918543142e23e44878f370152132416588f493a7274c3a580851d413d0e47c891a9d430f4c91149d3823e02440ab84c905be23d605c8543012201ec002803b09da15f4029815f13a6009c0168ea11216277405381dd11ea4f3c9af89910c8240ea47ac57d11ea0f449f184510c161ac43e691ce9d433cd4077822b9c764c6205cc0910afa014c002815f0d7600dc03d8123017207941158a19142e23e4487891b014e029407784f9059638ec6b6422b8d7600140f28037176e0244115942f04b108ae00281e50122048c1658e71008208aa74cc35f02fd096635d812300f62edc053853f09f2010471d8e8b0e8902e604886bb024601ec00280370afa014c0af80b91432285c47c891b01de0f4c17890e68173024435d812300f6001401b857d00a6057c16f80b909de1b2c4e9802d1bee246c12c80ee9bef13bc78e88f90fce09dc31093ce93a702d4077891b11f209dc91240b981221aec0ab84c90172077416f89d31acb009c71949d393a621b44f6c3d308a1274e048812300f6001401b857d00a602d4077891b12525124305c35706ba0f4422540b981221aec002803700a6057c16f80b9017a096617883d31c760b0a05ec6cb09de048c03d857d01de246c48c8ebf1e3a23e448689d51c5a1a3405385c50ebd02e604886bb000a00dc09182df00f615f405c802700423c4c27c869d014e242c79a931901dd02e604886bb024601ec0028037176e15f405a80ef12322434053853f09f2007c0208f131d161a743a240b585e20f4c1604091800a024404b80b5017207940f08e67017a3c9412c8a2b1bb200ec3578851206e17cc29f84658f264b7c3934259812202f400280b903ca078473394451c52015c05a808103ba025c728860d0d5e4fdc295897b12fe3d144e1816b022e4a7c00f86d5019603e44468f4720cd03e63cd917a817b001404880b903ca078473380b50de2119401d86af01f24bf481b853f1d32024405a80bd000a02e40f281e11cce03e423286af290a02042f986f103ba0b2c20a80c91dd6007c4df811713960bc417b82ff240e1eec8f140f988ca02f40488005017207940f08e67288a020405a939f01f22a449fb40bd8122001405c81e503c2495205cc0b9010202f412c81811e86119405c8259288a024404080bd04fa12f40c080b51c5200149fb8985129a05ac08b811d023e084412b427d83020c2c9944259812202d405e8f251c5202e404b800504b2477413e860b1456376442884bf083a27b44b1460b800a02d405e8e2908ca4fdc4c282ed28f114d636a905284fb047c6f88e670c1a12f410a93f704ae25344c24259800a024405a80bd1e4a025c185825902320844306827d24ea214429a427d816a1abc1858e29012e02440028e511d424fdc4bd897f1efa270c8bd940084b3)) (q (ReplayFast.packedGroup 6 0x2e4002809104be03ec300854919a2014c03d83d309921abc378803b09da057c1658e1111e225e413b8a5f152639947d49137088a234454f41fba38607ec7cd48f581720014048825f01f618042a48cd100a601ec35786f1007613b40af924312f2384416588f51bee1022708c9bf1216024403d937f015125e626489cb11e245444bc4df7800a024402980fb00f6097c300854901720f4c66884c924861b2401d84ed02be470c89188f503ba07ec10080ad136209dc708460184be024403d800501f600ec05c805302be180426483d31c760b7c16382c32632009c01682f505fa38cc3658df71236273c07a80ef0422047c9348275206e1e4c3d98735038a070c0ee8761089a0acc43e837706ce3f54259460184be024403d800501f600ec029815f213a0b7c48d8ea12606009c01686871bee38ca12fc09100f6001407d803b017215fc921825f09923d9c37886af0a920f4c7e4923b206e047c3008c7d8a9201ec01d84ed2246029c0ee84510896212c1ab936d18fa0daa7e4c0910afe490c7b383d301f6152435786f10172097c26486c900f6001401d805302be3f240ee91c30596448c054811f01c2038c97e8721137e272c7be875d032a20440c951c388a219647cdcf9b0ae53f2607d8f670a921abc048807b000a00ec7e482cb28393f26048857f24863d9c1e980fb0a92097c264807b000a00ec05c9123014e047c93492fd1f923c4c01382c70e0615cc32d865908a13f261e985490de21a7436982c70586023c17a85730f82196c7e451238d5e00ec6354f67812215fc1e98e3b05be35966b282c698fb1f347d9425f812215fc07d800503be048412f86f10a9233fc3a988f505963d9a12fc091000a15fc921807b01f6014c0af82df11ea228c48d8f0326061e1c13b8ec11fdd07ae090940481f702e4891855b249203ec05c825f2246156c0f58a2b0d5a011c002835f012207841098ea318fa0214874c2cb21d103ee05c825f2246156c37881eb1456214c356923b008e4c2c34a800506be3c4c921802721d21f3416580fb0fe146be1f193e8a24707ac00281e504be0b34048807b006e02e4891853f206e047ca1780a4a24702440f5800503ca097c166807b006e50bc0564eb583ca00dc8de49a387c62a620f5c0b907a607ac9858755810a35c43aa41eb87a6097c37880b90122014c002815f006e01ec75a81eb0d96268c91d9123099240dc204811f05e246846fb8023005a143434b82c8a343246c4e780ed0eb6084443e84b4a2f71a5434e850d00420b22891c091000a00dc02981df213a159448d49a38a7e45ec05c800501223ad466884c90aae07ac36584ef00f600dc12f805302be18344d1912313122734380851d0c42468489b8dd706ba1f3c47b51a18de221343ca88711b4a351c462875aa2f700140488eb519a207ac03d803704be1a7430691238d9613bc1e986f101720244029800502be1ab44d189890a3a188410082f1059200b49e7827721a31f3c00e8900840324644e686f1040202424d1c4c9138226c4801897994be2a4c262c4c50432268c4bc41eb9d6a024403d8005006e0f4c12f86f10172014c0af81eb21a23c4c00f80270a1a1a5c89141eb9d6a0244002853f03d6334603d803700a6077c0908cd12139448e16482f108113ad6048857f1d6a3b2c868c6950a1a40c600f8e329d6b02442bf924300f6001401b805302be14fc75a81df04260484053890b121e3df4494819503263b341c3838d0d3e515a75ac0910afe07ae76586d30dbe1a741e98e33004e017416482c705ea0b5c86841db83d6076a67fc07b006e014c0ef81211146334696d80a6840303bc100875e84bf02e40488053000a1aec2ac8ee5006e01ec0108cd103ca46f44928f351c7633fc12f82f105920f2c75a83e284bf024403d805304be03ba67fc0910d7633440028037017207948de89251efa3b94011801f00a6057c78a857f0d3e1b6c7f7819919c30e1c1c690fe99a302e4666cee50042302671d878f87a63172204c091206e17ac08f879301ad02e600280b90de21e5c204803b0d5e15048d08005017210245d080910de21e5c2a0878f143202142be8cfe977b09dc36487d323be2e0a54bc005283e02442a086af00761e5c378857d24861b24a0a875e9433014c0af807b024630223c7c78f1ae202e4002840900761e3c0489353010a507c35784ed0f2e1bc42be8ccd1e26007c0148a19002a490c364875f139e27344c08edd0fa64f8a3c7c0b908121504357800500761e5c37880910afa014c0af807b02461e3c06b88f50c030b2c0548f650e41102605c80910afa10248188bbd19c22a5c17886011dbe1c04306885317f636946bc85d1169d180616c80910afa00141f183e907d60d64300885317f60e0c6684601808e154c048857d000a1afc309850d2386031c300903b0c9213441168274a07707840928abc952f3384165903101721e5c37880910afa00145b98a97002a005c30692430d923b744e6875e96e71e5c378830716e6273442986ad28e12a5e05c8ce1059640c43cb86f1152e0024003860d2486214c35686c90f9a471438f4a9986ae0d7c9f04a978122014c05c8ce108120b4c2be800502be3b2c3cb86f10d8e1b4c3af87c3139e2a6454b88f899c340c420480b9000a021467082f1224533862048047010a001405c903121d2) (ReplayFast.packedGroup 6 0x9dc76d4a5f824a06da482c0910c024d4c50683e50de209642bf80550d9602e454980ef092e3afc2ad89d5120a17ba300c0910c02048405c81b6941b0f94378809104b215fc02a86cb09de02e408f8a0d26a62a4c077849714be246c98580070d561a5434b869913023bcc90e4a93a6a61bc436584ef002a01e41e98d71058e1a5c351930b243a0c1c4e7860d0d5a2a1e3e7898094bf02445069353023e0f9412c857f00aa02e400280ef092e246c9858a2b12521a648fa921c941b047c300c0b9036e024403d8005006e0f9437882590afe015436584ef0172077c2d482f107a61b9413b81610c0223e41d6891b139e14b47c4879509721c6643e875a8dcb0f4c03d86f1243a05b41cf93e31d0a1a8c3e586ad26320b2c22180a5144a111c4854601806e09dc0b087d311f23a4c189890f014a1c6405345a980f61bc42bf80550d9603bc48c8ebf121a275405280a70e2e1d7a24bc57f00aa0c1c78c80ee87cb0f9424b8f82894309dc0b089b0892f0f9400286bb012209642bf80b9036e048c0ef82df157a38ec7008657040d0f9666680910d7602e412fc157036d096605c926a845b1bc43649101044309dca0b419b9ade45f207dc1610335039635d812300f64a1c12c40d98e961b9205cc091000a057c02980b901f613b401d825f07ca1bc435784a10d9615fc24b814925fa40dc52f854f1e8a272c28e875f0eb61884178887d0b5209dc478844701ca03643e78ad3045a08849d283eb20c516a61f186010fb9125e00284a101f60f9435786cb092e1bc401d84ed0172283400a85a90122084c00281e102be3df42238a9328021f2c42884c31eb6447c0bb83e306ae3ea2506c0910426001425080fb07ca1b2c2bf84970de2097c01d84ed00a616a47a28f7d28661474a0082770c421e541f193a48b53078401d815f0b51128607d83e50d5e1bc412f84ed0172490c3648a0d002a12840a492fd0be6297c4e584470fa60f8c54344a18122283400a92430d92125c07d83e50d5e1bc4002803b09da1284549cf7d088e1e1c4078526894300140af84a0941b490c24b80fb07ca1bc412f8005007613b405c809111ea0f8c506814925fa17cc52f89cb150f4d0404286c9058e3b7c16c82d305e20bf43ae887f0f764e6a52fd0370a7e1abc002803b26012836921800502be02440f08a5f1efa1e1c2938fef070e3b2c0148a0c94bf16a400246018d3a3b7a250c00503c216a224bc0fb07ca1bc412f80b9012200149a98d71092e1b2c2bf84a103ee052497e80cf0ebe14fc4e58a5e8943024424b857f01f6097c1f28d7126a60014109860101e2047c2508925000a00ec52f853f28d1297e4bd86af144f00ec28344a18d961bc44e58f7d0941180636586f112363afc78189d5094350043ca875e892f097c24b80791ae20f4c9a144978122097c9a980fb07ca1bc405c8005094209dc1e980851caa35c416386a30c02125c26481f70292131c13a84a706a9125e2bf868700a6084c07a8a3d12363afc24b84ad1e06275452f8aa32802230c3af460187a602146b882c70d461a74002803b0122490c789801f00520d4c6708357120e07dc87644a18122097c9a980fb07ca1abc3788005007613b405c805302be1e744d8801d126e0f4c25092430d9224043e587cd0fa64f8c1b5834f00520e1c7f781988943024402986cb0afe08021f2c25f000a03ec05c815f012247b42b083e512f2180403c8ebb1c76276416384a1094612741e583e306b2289c543892522512a1e4e58f0706761a2434187cf0ebe1ae4514c7932291289e048857f01ce4944921838d10fe2fc24bccd6f1ea918062b0809123da001401d84ed00a6057c47888f9124a246c97a947903ba289a1f2c25f0e96402412f874b1eaa02e42b0809123da001407d803b09da014c0af88f111f2249448d92f528d1097e00280fb0076024403d825f03ca0f94204c6af0a920b34a0e43e5812200140af805301f600ec12f81e500f602e471d860107ca25e43468277144a10241f182f105860b2432b80b292f301ec01d84ed00a6057c3a9c8f10b510f9607d80910c02001412f815f00a6079405c855d12f209dc51283e3041a1d4c73283e492f3157429f8005012201ec71d81e50076014c0af9303121e029c056811f24d20b2c7b4873517162eec5e088c9177d1d4e04880050076079403d853f0ea625fc4bc93028ea738ec048807b121e273c05380ad023e49a41658f690f260b0c43f82f10ec11806048800502be014c07d84ed0076097c71d81e500f602e42bf85e924861b2447a83e30ea6494481b85eb10fe047c0a6814f0f261ecc30082cb05b602940d6890b139623c4346875d05e20b24013802d1e26283634f83548c03001404884ed007623d41f18e3b00a6057c76082c3058e3c4c7f782fd005a1a7c54c8ce106a6180473189dd0d621f348124753812200140af805301f613b401d825f00f615fc92188f507c6079429f8753059602b4485890f11e225fc4bcc67f0a0d23d61ac936c8ea702442bf8e3b1ac918064f489d111e117a6048800503ca00ec2768205042604842f49251098648ca2f4c12100f6014c0af853f19fe029c3a9890b11e228342f48a2884bf024403d800501f600ec05c805302be097c30086f10a9233441e984c911ea1b2c4bc81fb150e48ec81b84092606047c17891a092f3)))) (q (q (q (ReplayFast.packedGroup 6 0x122c4b889bb1ce61d82506c005016e0244179821b0c4a490c442838f099a014c4d1891d12e2122c1e5808513b23e2c76549a3806e01ec0f2812301ea246448e890d12e2029480684888c4b024405b821b00a600140af84cd05e6189449b85e9123a03d403d89790ac20e244d14625812202dc10d8053000a13341799243071e149c71980270c4a03d4078807b1d76047c0fb8fd88c4b221448e89710916318491245e98436014c1798937126626ec48e8ed10ec603d40798e3109b601e403d8ebb12f207dc8238c61071249da266d31b24d6189400280910afa02dc179815f00a6086c921838f099a3da4722896f1e0606747f785f31a9e01a43dc830d1ced133605b862524862214048821b0afa13342b0814924a2091425e84e507be3012266c11f0c4a490c04880b70436014c002815f099a00ec276857d05e601ec2f481e5141a03ac0a78fef123601a4981830d145e098c5104625a4d6024405b821b00a600140af862512f2133401d84ed248628347f78027244928361c7819d126e3b1c3ce89f30d22475a4bcc0792449189693580b7141a0f34048857d05e600144bc862526792836935800502c202442be80b7071225e42b08f81134724cc76883051c761b8a4bcc0b707120244029800502c2133401d84ed00f612844998f80899b02442be90311dc9094615985e106c22092100c16118c20e2c3e99379202d02de04880050172096427786cb0afe03941008251016e1bc4357890512f2133488087cb0fae214c55044cd82da1abc378814903c2021488083e30d461f2c3eb8a99058e214c05d87f1144a13324bcc0050122096407280b70afe094405c81b706b209dc36586af0de200ec27781e112f227344d191530fa64fc40bd49a38de21e5448b875b075a4d624bcc927223d241629593f7112a38b205bc201016e125e6b78dea85471f5c88040b7817206dc05c8259012215fc0728251040247b437c80b7054604948f242a396662bb458e852b20323da48ac8b24816f00140b089790076024402a84ef023e3d0c03c8ebb13b238ec17a82c707d240640db800503c20a8c2b09251098602dc5cf42a3800a0d64048852b02b2330c151911484a30804072809104b202e40028497141a297c36580550afe1abc9a9803b09de2a4c03c83d31ae20b1c48281b704a2094c54f891713452a7e7538d409527058413b86f10d9613bc250801d139a24043af87d30f2a454a506c2010172297c04882010e9640244bc8a0d000a039401d82590afe015436584ef02c212844788989124a14642958561201e033a24bc20101ca024412c857f00aa1b2c27780b9092e0012506c0910402039412c857f00aa1b2c27780b9000a047c24bc497141a297e90e83d10d4640fa506c6af0de24d4c01d827702c23d0c03c83d31ae20b1c48281dd141a268c48b8ea710c61142506c16104ee00ec1ae93f2920b24144d1c6a30d3a0eb481349058de21abc372816104ee00ec3e9891706263a9c43182ed1bce1132372c16104ee00eca0c4497a6a600ec2bf805509de1d2c4bc8f47002605740b093e30d6227bc2958496840302e410081b68b53195c106425f9c760b7c98c420181ca024412c857f000a077c090825f157a2ccc102852b0401097e12c80910afe039400281df00f6015427780b902ae0804102825f144a16a488087d70fc2186c2ae865524a2213c5e045a9807605841ac822b91e24d9a100c091024200140ef807b01ca00ec12c857f00aa1b2c27780b9040215242d480a70dca242c13b816111e1080605c8201045605b49f1422b8122048400280e500760b7c12c857f00f60154277827702c208ac7a142018122048400280e500760b7c12c857f00f6015436584ef01721ac424b827702c208047a186ef2631125e2bf8055243a05b41cf93d30d461a643e5908926324af4077882f18c90396072825907ca125c05c81b70d7602442bf86070c1a37444298091000a049481d8b4f0412191c5fd4497817206dc07286bb0de20f9412c86cb09de02e430686ad092e4c2c34c910104ee1f3c7ca84cd8d26278a24bc0e50d76183435683e510a600141af81e1023e1bc404882590afe015436584ef017202144d182770f9e24144c089010626125c10089c3139e263c7e882f1099a3e147b6851d07960e1c40893569347021435d885302da0e7c1f3910107c62fec35182c701762f02482c01500261e5c35686f10d9613bc3e789810626270c4e78fd10e3e0c1c19d82cb05e20f2c160420184ee058486840e587ca039405c8091059a001412c89a3024208940f2857f141a0e7c10082f101be0f8c5b3826f095d080604882cd000a09644d1812300f615fc02a86cb0402249c4824a0d80f600dc02a84ef04ee058447889251209268e00281e5012201ec01b80a5121e24a4482c1e5006e05e40bd815d02c2268a12fc2cd03ca08145ba831f1c160a8c0a840e58122039412f81231f05097e07283e5000a079404882590afe02e455e8005040a06da072c3e5012201ec12c857f00aa13bc05c811f1c76039448c80ef04be3b940208d6d05aa18060a881b684bf097c04840e59c76047c00281e5012201ec01b890d0942039405283e31dca0b2c01082c687cb024412c857f0d9613bc05c83e50de228343009353120a297c9858a2b0ab61aac34c85ef243a1e4c3e7875f139a) (ReplayFast.packedGroup 6 0x1b1c3649056999313242594cc58d9a39fa65cc1f7227d31a60ee81e1227d23763e788dc98cb0f2c1e6905e98a70cec622c9590fee05ea5f2c6d5204d2e1e13c8b8696e719142d1470b8fa60e2c1bd870a923f0c143e7835d08de0cea46eceb10e170d1419e417385e603c2072cc1f1826170c6064097808e143435f86970d2a1aac35d80b902ba183c07286f1012e05b479682771de60d7427786cb06263f441bd83450675025e35d80e50de2011c307850d0d7e1a5405c802d00521c2c79786cb00ae05cc04b8ef504360bcc46e923b0ebe273c4ea89291d7e383c07a81dd000646f246ec0470a1a1afc04b86bb0f2e133c1838d751b1e27542e3891e82e700a405c86bb008e143434a86bf0c1e03943858f2f00ae1b2c37886990d2e1aac01684f10aee05cc3cb85a511ba399c06580cd03ba07dc16588531c0e2dcc38f91fd28e905ce2bb802901721aec023850d0d2a1afc30780e50e163cbc36586f10c0e1adc3618699005a05cc940816f17ca31146b880cc988b37cc6f8814b028a2484179839513ae1d9443e8ea897cb13c4703820903c2383c7518bbb9252246a0b9c02901721aec023850d0d2a1afc30780e50e161adc3618699005a3b5c0a48173019a070c1698bba8e170e3c36488850f9a175c02b862128ca50c473f81490aee40da216c3510eb503960148b6f008e183c28686bf0d2e1a5435586bb005a057427780e502da09dc779835d039a0d1419d8bb91fa221345df86cd06261c343858d71207e31142168fec977f1a6434a9052868b0f2c81f40e5808e17e428686bf0d321a5405c80e502de0d141c3838f0c0e1aec02390531d52213444c889d10e219242a985970b0a1dcc10d82470f36309a1a2c0e5177e00b402380cd019605bc30786070a1a1adc36186bf0d321aec05c802909e235c44298e0704120d145fd883f1e02070c0e291b2868b05bc1a29165043631941a08b05198a2f9466485c718a6091a632c21b162e33dc5f78cf10b8e42ac629c665206d0d161a2834919712efe02380e50a1a1afc34b86bb005a00a42788bbf01760b1c1a2834907de39ac5fd88531c0e32e25dfc11f008e183c07280570a1a1adc36186bf0d321a5c34a80b9005a3fb45df82150bce3df44a18d71178312f48524bbf863e047c35d802d005213c47338ed7028615ec6b888531c0e2efc48d85ed1dbe0d141a483ef17f632e25dfc15d1e063aac5ddc395204d0396023850d0d7e1aec016815d02e607348d540b981ca02e4023850d0d7e00b40ae934f253a07363568f951df648ba072c0e5005a011c24b8c5302e717e40e68173030502e605c86ba944b38c43eecea7089909261c687d3103104d66f88fb48173289402381350c1e143434c86950d56039405c85770c1a1bc4016802909e2175c27786cb0fba188412487e7019a468c4c482cb13821c7c4298d708fbb3aa43ee838704ee1f3ca1d4a25808e04d42fd860f0a1a1a5407280b90aee183430386f1005213c443e85d70d962eec51282490fce468c7a44a258a1a1a5401485d70d9613bc43e86ab017215dc37886211122226c3ca884d10e229fc55489cf13021f3c1d08a249777015c36585770de200b43c98ee90eb6032c06689cf139a07341658f1d138205cc95f851d0c4244da124c02d02ba00a408f81491be2014c3c38213126e24cc48e892701e203b49a98003208504d605b860f005a133c0728029008e143430386950d321b0c35b85fb0bae16945dd8135019604c40808103038e0f0c1e48a251cf6188443e9430826b16945dd802d039a08240b99407177e033409881350202040c0e38249079212ba5dfc6cb087a110c2248fa927ae23ba5ddc02d0052436a267c047099e1adc2864baf84c2099c06544cf8f860c8419380cc872f0e5c2678e7a96eb0d649154b6f8dae175a5b3c2f10ec92cce0fb8ed695470d649164a9f89de1b3422340e582ca05b4023850d0d7e0d7434a86971de61aac35d827702ba00a454f85d709de1b3455180e50de215dc4808aa10d261fdc4c789dd12ae1fbc19c880d16de1472551c16502da0d7435d802d02ba2a8c4ee8f95269d2a8e7839182954313bc3658446953f0eb40238a249527249c0bd4a2994521d8253fc6f12295289628686950d32409a4a7c6db125d242613b81631d2519466c98d388bd315fc7168ef90ec10c463ea92cc859f1bcc7de41e7812201ec00280370afe015427780b705e609dc0b084a11e8627343129268817b02441fb857f00aa13bc05b82f3000a17a405e86bb0e9600ec2958fab18d238b453f81611312264478e89b11242273c03e80f30ec6136c0fb8e311a5e2ebc6bc83110ca20b3c0f38909129d02f62bf805509de0bcc01b807b14be24642508e6520de01ec277803700aa0bcc2bf8a5f123212847d58ebf13aa057ca1c81df017917a604883f70afe02dc17980050bd228948504a5f80f639a2512c91b1d7e3c744ea933b176e087a2f4c57f02be17a475543f787ee49aa510c65d1715283673590e4934726ec312c7930ec10fde2668091016e014c10d86251346490c442838f07ee158492884bf07be352468183c1256d0fde04880b705e6001401b807b01ea246448e890d12e23914244848b1c920fdc97349a38c4a024405b821b00a613341798005248622141c789a3141a03d407880851d76047c71d82c70796)) (q (ReplayFast.packedGroup 6 0x4f62a4fc03900aa15ec295854314be246c4bf8f1d0a0619dc28c549d8dfe0b0c1778f00a937016441b5499807e07cc0428d6f02860322a4bc05d237d0af60b5830105f239949458e57236652349258049057a2094019806b04a9525615a82828f531b543d486eca927086c1238c06a923195443a520f8daa1e8490752e980724ba2a47c6d5111a1eb43c4548d9cca3b0c1d28f48a91739941a954898072186230ac2cd2101180e30186150c913bfe2788eff1c8d521e2c58004a90b395c3eb837106a5520637f91b30f2151fe1658e76a8ef010c10d8d6f210224f2a39c679241951c6276803b0f3951a6031925e899b15dc26651fb8d92221417991faa8cb00b41f182c90e061c047a8546390fe1e648f68760a8b71b74a2bc6d1056551560b0944ca1b3382486c544d98c2405aa22c4ef00ae4f52a20c7450e8e21d435c505d8f3236b482e8ca0a853057c931541d893a0b1aa0dc3d3207d50668de879d1255505e02880550bad066e71d819aa81f0154077540d87a60fac43a519987d24662924c217110613041798c0517c2492418b82990619402e805882aa8173d3c81f51eb83ba010c37888510d5e496c4df89c912d210848f5841d04ee0cc45505407859a40a2a02c43b08520d4aa00c84511554f2e1ab835f06ba4f2a484c9090625432e01490caa7e70c140da53f18f9e3ac41bd8950923f058448f53ed9096213c33053e980ae18849c353e18d72192442c86f50e814f6e9eb8e7d18e14f660b58e09022d49e643e888124f14f5e31086cd26ce1f9a9eac03702be26c29e9c6b1254145ae379916aa77b382485953ab83ca06f29d4c35b23ba46ec7f58e60a70b1e6c04493849cdb00dc0af835f03ca39b4730539b8a862e74511856f20a14e5636686210fce39f412453858a8a1ab44268726a7070a8415782ad054e39941ca8be4a7033994815537f8dfe05ac49653799cc24dd61af81bca6d314ac26553678aee02429acc35b1cc14d5e42693438d5a1fc2353c6a700654d061c588812297452c80b4ddd9bba1ab45dc4fab86ba3eaa99ed24d239a0fb48bb81e109ca082438d50838dfe420a882c54f0b0a1bf4882532da54a25ba994c4c103c213945b252c981ea1bfc96453218ab6025a5f9c7d7288107c632481cb03e20744428887717e54c6e13b84ef0d9a1f4c480531597720f2c92653118f9639943f88a9f13b94bee3f0861a9547058455152e78f9a45ba934c2551cca2f92522c03b24d1134e9fb8a4509a54b862618217048613945664f75913e3dd21f3c39f07cd4b4628c867725414b3e0b1838d0339479e1ab91e71cb54b361c88004a087410c30852b783ae091a955c6d70b163b2a27cc54509f123d627688f4a5530e3419e529f8796405c73552778912121417883cb1e0149be7be8f80a4d31ac4282526389da00ec00e4f698f363da292cc079269d0da61c3838906d1495e72b90d49bbb212c426884f1d5e15846ee525584ee058c981524f926626bc3f85249862e13a2923cc65177148ee35e839487ab3dcc4ec41db87aa076a91cc277007613b435887cf0a0a25ec4c28f0723f148ce1c48712a45f03b4078807b1d764202916c6b10fe148ae99d86baa4073ce43f34ced82c20d749fd916503c23c9442983cb19d947d648d89551ee63b9c8cd8e54a3c71a548f151e98d5a4eba8f2c03b22f9478e34b8788a3bf15dc2bd8dfaa15f077c01b90aea26f1f343e79136a3b7058c5c183390db6375a8e2c6410369470e10981b4931714ac4c551ab8a861d2a5bac16116e946864928f0727923b14904835f0f9e058497d518382be47cc305817ca2fb1abc2a08506a2a71f5c0b4514b9da225b424245d98a821abc09282170bb2265c4cd8f3512fe140c000800301d944fe80388850ec238ec6b793a896e307841048b70a2530d7c20b43dd8df6222442b87df07ba2122891c4250e85445672b80810086296c800805f021a08545fa503d8d6200ec81e50ed8f9a1ac401d87f10a0e212c29f85430fe943ae17891daa1b71d6c23d875ea1a3150430750a580861ab438e872110a60b2c77080c8a14300ec0be506f842e078c8e8825b123a2522832c05500a6417e36b91c0a0a7014c99650438c1e1ac401c92d0a07739ac81f425d842e049412e8943128e3cd449491d101da40c4009800303c23a62818c125042e3d1c07850258c7a186a807c5a30b4e1b5c796500d824e15c43228533040e02440ab8abc9fab459437f816b26d13cae3668a9f25c23caa7e4c7cf1f370d747cd4fbd8a7e150404b84f1008e3f9480d4fb589de1b3476e4fab8f9e31947cdc16106753e2e0b081b49f0b1f3c0b18338948f1aac5db852b0a86291c9504f838b4a0c1c05e4f698a8217727b3c6950d3240aa7adcbb70e813d5670482c69e93395c92583529c5f085c092857b00aa38bc4c8892101e247447a3c2f1010a1bfc8324f2f8d9a015c310838f24ae2072673c4bd03c23b8a671c82719d6339c4048ce29deb00ec2824ec182f205ec0b090ea9d43136c13a4575806e079409180a68adf15d4317856e9ce718b431b856a9cd3136c0fa8274851f0bfc1474e3390ae0f844244e118e3e496438e472d8e5a1ccc3544e0f80f6382e01b84a09bef0e247584d939ee6364a6f5c20d1761374632e88709b270f8c2584d65976e1aa26a7cf31006633de29b857099e3) (ReplayFast.packedGroup 6 0x1f9600d86f123d226b43cb81310e420b2c704809104ee267c162920b0206043c3f289ce933f006c0489113012209dc00d84ef135a1e5c37891e902621c744ca857726361f4c414898f13024f5c4e781b51eda4fdc442860d10a64f9200dc6f123d226b43cb81310e420b2c704801b14de0b1200dc94f14121f4c13b89ad0f2e1bc48f481310e3a1c844ca82f11bea267c4e789551302006c49790170d3a10041a24a09812216542cd89ad0f2e1bc48f481310e3a1c841658e0914120b1c537c69d125d28261f68e6b07de214c83141699c1237d487b41398f2e1bc43af8f6d05e2221487b4131935a47a44ca80910aee1e5c37889bf13863d144e58f0712fe1d7c7b682f110fa04e430684ed0c9651f44a79151110a04c41e186a30442289c0b443c39c120b2470183cb0fa60e5e0b192a88263382411a91c1072e044c34e86df0da604c44964139932a1e5c04885770de226fc4e5875f05e23db44e18fc71e8a26b48f48e09078628243259011012e14cc2d08665022602fc162860f22264f5c3e6888502724f42504d1e91c1213cc4a787cd110a4f944298e070fe10f0e4ca80910aee272c7b6887d0f2e1bc43af82f11e0e3d14704818100b20184031947d27ae444c413860f058a0e1c1e1815f05b24e7418293a1270126b670480910f2e1bc429f85411f7a50ac7288977008e0b2c6b8860f0d2e03f4087862310a631a41af82c913920f2ca5049aba47a071a3f2c9291e3a25fc8f48977132a1e5c37884ef13021f949fb91c48fcb47a439082cb0e3a183402390a50f9e1f9406493d103ba3a8a4cac6cb1329267e04885770f2e1bc43af8307132b389c4a74993808e406a4bbc53f0a8a1504023809709e200ca325c52b0c95248e356860c90670bcc9a9480b8de21c8416581f71fb23c2c8df835706d62ef40db46e795221c8232fc65b1a9d192e4df89c31e8a25fc314d2dd2805188e35688531c2105ce10d81728a63212c9ef88628a5f3a9c47743bb85960eea1dec57900ae176c744940287770b341e98e0905810c3e0238097006509b62be94a884b30964504838b060a255c4c6891127ae459c0db4259806e151435687cd0d9a13bc12c86f10af222140c18f6d1f46273c4ea89811226005483d425981124ecc05781e506be214c488896523ba107a0c1c6ad0f9a1b3427786f10af222147b689cf1e3a2604007851c827309dc356813907962ad41e941399c1237d48b282c10de21e5c5509312826704cc4e68e67037a06dc0c1827304da099c0e28139027a04fc7328259061e13c45db84310122040c88986a90da21b74159804d0a1a15442d08663104e0e848639438861f057c2958c4d05230d7c91342599cce06f40db81831cca057c01b813f033e07940bc892b0e1208da126c3cb288d08de30685430a5614020cfc6b906d63f9a099ce67037a06dc0af8037124e3824099922503ca05e2099ce67036e06f471d8e09124e3b440af90e121664f241c4830502d604cc3064195806e48940c2c1e52379060e0af93d7132224ec72f91551d8904ce048813f0a56399c2a18103025e323c0808c07037a09b40db8273175a2e8469681e508ce4f22097c5f70a6618b42d0412d8a861abc3cb86f1059a1c8202fc6110312017a086d197012b3ba4002406f8aee3abc2bf83f680bf34d48cb8d55197e017c0de835d06be025459685d100dd0256136897680bf353469a9197012a017c5968077021a239c1098d47295e300c28886d7048a096202fcd5504a62ea402f8186812b3554048812d165a0254129805f175104b604891971aaa32fc03b8327025a04bc774835d06be056c0b68d00825b3554097812d1a9904be0c38ba9049a52cc601412d80ee071c1e18ce9012206440808c028253017c596807703ba04340af821300a6071c60182570786072c4a18d5f19d208fc7be8667032a2034413410d825a01dc473919680bf35541278c030396017c0868d4701c6322c094812d9a9a351c69a851124d504a611f823d0cce129c6a68d6319d22044413405f80be35541278c030396195c04882070412199408882411ca9017e6aa824f1806069402f8ce91a9a197c6af91971a6a02441dd880d0ba2178c0998d3c821b35541278c030cca072c11f8121048635340d28ce90396195c6af8209101a209c9a984ad191502566aa8a73036a06f4129824f1752300c0c181850396199411f8107021a00ca037cd551a6a01bc5378a71036e06f40af8d5f0dce353432f819f00ae14443108d470bc634f4325866f135626b44ca8dd5124614c401d812f1066025445e8132812b351c2f18d3d0f2629bc6b187730cc60864094812d012a4c0c18789cf0ec108662d5850f204904be0af8291077a04b4097817d00f650cc492419f9aaa353432f8d350dce4aac297880b132626546b1899f135619bc10c86290c96188c69e83df0183178c05b405f844608dca598b2d033e35541298ba90cd606d46a681a519d208d41178a730cae357c048880d0222164c1038c8b2016017c0608e0ca967040404854b1a38e03aaa57cd471a9a34d42888eca96ab2d545938b29119a2cb25aacb5511b223445ad4b5596a6233c5aa54ad96ae23645ae54ab918222dc5ad54a985e603c478c87608267192c2e186e70265529e2e78b30a94b085c10a805ea9471b3c3599056a94325a420f53d9827e))) (q (q (ReplayFast.packedGroup 6 0x35c10d824701ca133c2a281231d162b4206bc01b025a003c8df80270022060c74d860f02be01443cb86f10afa08b4a0d807b006e035a008c2f105e60f4c164400f825a006c18180b707a6003c1788011099212542d384b58a7214ec16444958cc6199425a44118a66469c2d340118036060c18180b7025a003c9a9860f0a8a0bc41e985a50afa33440ef91c122f614cc87c900c801f006c0c186c90afa1e5c378875f139a1044007801111bd10463648797003615f4378875f13aa3afc4e7812d030608b407791e90c1a005400b87cd130108b6092822c860f13240fb82748607060c096801b0afa0bcc8fd824d93aa3afc079824d036d08b608f812304590936179857d01e6014c0b98a5f023e08b60238a168307006c0c18005016e2414921822d24d5060e096801b0b4a060c12691c10d3e0c0c90e856509290c0e00d85a5049a3a6c8df86c9030600ec2a086af09da1bc41109300849b060c00d85a50a821abc276812d0afa1e5c3788053049a1b24116830323ca1f344bd897d12fe111c4e58f351332270c00a875f22a20c1c3908531213e4d4c165812308210c0e00d85a5049a08b4096857d0c52272c8a883031d4e218c88646298306125601d85410d5e4c02208c41107a631f2208c1f713d90c1e75384c9024a19ac7b4422d8036014c2a086af09da04b42be879705e6159410d91fb110a0e3c4df822d13ae52a44ba811f0246049424484bb101509360c1803b0a821abc12685652601093600d85a5237e00a436d8183007604b49e7824d20b644dc6eb835d11ed0936096801b0b4a46fc01493cf0db6060c2a087970f7e08fc3f187d5204e16c424a8650847f00ec1ae87cf109a3eca0c1c01b0b4a15040da818300360c1c0da85a5047e175c36485410d5e13b4096801b0afa1e5c378869f049a3bbc03c82770fa62ef448b822106260d5c75389bf26be3c2c01c8ee0847f006c0da85a50a8208fa126c12d1d921b242a086af09da1e5c378869d0d3e3bbc13b87d302c6088418989bf1fa21c84126833c860f06d400d85a50a8215f4029821b0c2208b40c1d497030508b617986af09da1bc436491fb0f9a27544e68edb1d7e04c600a80f4825b006c3cb86f1026215944bd89bf060e273c4aa822d1bde1abc2a0812d0e420214208864b0b4a13cc513804309d618a48dd8e4c8c9708b4098801b05e62a5a116c1310aca26fc3cb86f1045a47a430688530e3908b62a2822c860f04c42b289bf00360bcc2be87970de20c1c173875f0ec246fc36d867710fa007c013906b105604e22b2c01b05e615f43cb86f113963df479a830705ce1d8c07986db036e06f40af8dd71f0108b63068853008e006c04291e902620bcc2be87970de250ac4bb90d10d2e0d7c09c89bf1386272c7e3875f0d061fc209cc8530de21c7c31182cb058a0a1c92041318f2e1bc409891e9010a192c09c860d008e214c116871d0e3e14fc874422d8c9602dc09c860d06be214c00d91e90b4a270c7e38ef10c1a47a48df80291f2a46ba09cc64b016e47a400d85a50a8200ec09c86db045a4b7c6f7422d90a6214482d41398c9600ec2a084ed003602dc098808523d216942be85650272470434f8507045a25ea2b2c03b0a824b7a09cc6c90076150427687970de21c8438e939f059610445de81390aca273a325c01b016e04c404291e90b4a13cc3cb86f109d6434430784ed0c5240048df82770fa60e340b186c9062608847e889bf067a1c84200871c8c5304c4868801b0b4a13ac11fc05d030706f400d8797024a470c31485a70c8a14cc11f81828c53006c09287970cca39cc0c1cad111ce0392098c01b0f2e1bc42a28123059a47a439089c3138e25fc48980af2085006e0988a6f030604c44a7801b0a8a382404885770f2e1bc47018885060627344e091e90e420b2c16691f6830704c44a7801b132a18a44918995003604c44a7864b03051f0e0f2931e8c97265400d8131129e18a404885950a8a1e5c49786d30c0e15c45468a7b15161f0c2e88327142518a627686af030504c600d85451c12265404891e9026218a44cf89ad0c1a4a844bd89cb0c9526b6314899f04ee265400d809123d204c427785451c121bc43e78981139e192e889920a8c53006c31482cd0596265404891e9026238247359113058d18a64ca801b012247a42a28e090aee1e5c3788721137e272432589cb12d21d7c7b682f1133e183431485390c1e0b2470190eb079611a40f291288c53024400d899523d204c42a286f10f2e1c84325899f0aee26fc31489cb1eda21f43af82f10b4219943078f0d02be436c9ce499f803615148f4864b137e265427786f104ee111c3f2c7cf0c1918a6378801b23d215143cb8721138e244c325931f036e049c0ef80aa826313bc2a280910aee1e5c378818302620b2c39089bf1e8a272c9eb8f6d110a43ba098c4ef030605a409888850c4250c20c1c545012215dc3cb86f104ee1f4c1108981137e273c390875f1eda0bc444283ba8263151470480910aee1e5c3788169027205b44e789cd12fe27049508721263e0b347e1818304b2049c7d1401b9c12265404885770f2e1bc48f489ad02621c84165801b0fca267c09c89cf12fe3c749eb93d10a5618a24cfc6f123d226b43cb81310e420b2c3f2816900361c74048899f10a6444c81d499f8c1a444c706941f0c21) (ReplayFast.packedGroup 6 0x185457441538f3612fc152800f02a61bfc5948af1063a1854571415385560aa41538295001e0c8c18f8153061f0b3437f892c854b12fc428879b001e0c3c1be86fb091a184c3e486eb0dd20a9415784e314e61aa4423949c891b003c41f8839091a1f24152949c891b1bec32186390f1a1e242d186d686fb0df432a887686fb123400788510f36184c3e4877306f9184e25f8cab1ab6138c27383c104d6342423c8c26891b003c24686d50f36184c1d5864b0f92408a325c6d5097e214415282af09c6356c5398c8b0dd611fc37f949d180623847234613891a12fc43d88770cb2192c3e482af0c2639442718d37117a34ea325c00f0daa408a246c79b110212341d5887b10ee196430987c91ca23662309c3ab0cb221ec25f82af09c6184c2a08d3e875712fc428879b1ac60eac6e5448d90a21e6c454862d0cce198c43b848d06fa1f22246cc271b5603a4655437d897e214400782af0d9e138ca57430f801e123437f830f11020df4291c83910ee0ea631688a886fb12fc3cd8b2f07562d72187c00f0daa123443d830f030615ec1be88770cb21e5c1d48b390a8243f2246c4bf10a21e6c5ad8b2d07571f2415784e287530f342bd86330f2e0fc458e437d8daa18e432188990b461e42187c4bf10a20a5410d830f07120f341be8acb162e2c2441f88e086fb1e6c1d882af07821f24594430f801e1b5425f88510f360c3c28b84e3165a2844594887b1c8e1ad43e4430f9cca086c00786d506fa2b2c563830f08f6226456d437da15619943338790861f003c36a88510f36283c56b8ad91c8e1f2443986b4852b003c14b829b05320c3c8af802700ca0ea4092821302b20a541228acb158e0e3c1c4847b08c21bfc1648adb159a39ac271888c852b0a5c14d83a902b2003c187915f00ca084c09280690af6014401386d905320a541d5889f0dfe192c164929d269e1e5c1f5848d10a60df41ad887916090eae291929c8753003c187915f004e0eac1d4934e8a4718843669203259d0ea61d4800f061e457c03480650ff61bfc29147fb8cca168c32282468a47003c187915f00d215ec03286d9053a0a5c3fd43ab801e0c3c8af80690af6019436c829d052e0eac29186ff0ff71e443c587c9111a18841c78cfa8a47192c1d5c3a9001e0c3c8af8069004e007c14a82970cca168c37e8533058a0bbc5d743a9801e0c3c8af806900ca009c14e829707521bfc164879707564a749a7852307d61e6c3e4885110ee46341c68d088757003c187915f00d20ea43cb80270dfe0b241628065005600a436c8299052a086c1d588df0b4618e431d866307e21fec482885321fa39cc405490597de2f7c23d8c2c91bf009c00786ff059200ac01486430c8a14cc1f887fb1016214c5f78e1f070a06f2405ce5121fa14ac60347fb90f23dc43eb87fb10491e5e316862f0b450eae10d8d71085615148d48ead17cd0ea6007830f22be01a42bd80650db20a6414a829d05360a5c37f864b29021e2c10d87c911ca2f5c5fc846117d10c3e18781b70f2e15ec18783a905360a5c0928159042e0eac0d28ad287570c3c3cb8125052e0a6c0ac83a9042e003c37f83a3075e0a641ce83ab1c5e12f43dfc4e115990eae56a8ac7001e14ac2e18ad10a6646a48078f0107563d1a1ceca490cca42a4164430f873a086c3cb857b05360a5c00786ff061e3b7c164854502460554046880b15a246a4569430f8f7e003c37f839d0f2e0c3c1c386d9053a0a5c1e58e6b076a237c44e888d0b464baa46fc163001e1bfc10d80530db20a7414b87890f9241543e7833d1d9e2562405c6d905320a5414e829b10151efe1ce8797061e003c36c8299052a0a7414d8297293a1efc0eb880b848e199433394808f7f003c405821b053a0a5c46f87bf0f361f2425f8bfe91bf086c2bd8387074a1b343108f6f0fcd202e2bd8299052e138c27087bf074a1b3431087e7132224ec755815f03791efe36c8299052a0a7414d83b5111a52042d183ab8c7218ec1f8439d8f2e15ec0298387073a0eac0b186cd0c423cf43f347978516003c5b7464b801e1bfc36c8299052a0a7414d829729021e2c3e48eb88c530b2c166907c861f0a2c0078b6f001e1bf432286370db20a7414b857b061e1e2c3c887c91d72223410d82470c42305a187c4f5051614cc29d85c70a7614cc32284f50c6e0a2c14d82970c520c3c0918155167618841d5821b048e2b42314c5330c8a18dc2958d670c42524c1d545c78a8a1504187456583ee3a82298c3ef058d133e2a2808112ed10463ea86a887cb0dac7d4430385e615dc3b08cad13aa198c06b8ebf0b4e060c0b986450a66086c2e382471825093633282470c8a169a0c1ce9b237d035e33188af0c86169a00dc0690dbe3c4a007c01b0afa04b40c1800f01ae0f9492182f3049a3e0a06bc00f0306006c2d291bf003e133c181850d0d2e035a181c01b082204b400784cf0606169c331882b2835133e007801b0b4a1b6c18185a70cc61f8c8df8e9b292e060c09687970de215944df84cf0a7e400c29888e909b626ac30744cf8c52006c2d2800f237e3a6c10d83030b4e199401381830f2e133c07246298036169400791bf1d36086c17983030b4e199402881830afa151403d81230c1e104401b8a3b1472057c7a143038036169400791bf1d36009ca4b81830f2e18dc32285330a72)) (q (ReplayFast.packedGroup 6 0x198c3bf85e51152391c97090510e761234427821b048e2b624cfc2f905862114203878b0daa22a4333899f0f5b0a9c14b87ac933f06d40db8b8b042e4ca24ccc92305aa38ec10782f9058618d442282c5011e43c42038e770f4a26642b68bb70e8621d430649998c5a3e34454878b0f2e46fa491c2d51c76083c17c82c30c6a2114162808d097e023c73b84070f4a43c43a3874528821a54316865d0f1622a43df88478b4646fa3dfc5f50646053c0f1821704862d923dcc20f080e1e94878811f024617d416a8e3b041e0be420390f102421e9408f832909ae048c153829f0aba06f40f28b8b0f721d0c35c884f070a0d7c5c947b9841e101c87881230aba048416a82f90f4a047c19484d71c760b0c31a8845058a02341f8802f0e7621d47b8877f0be51eb67f783b7071e086c5f5463585aa38ec10782f9058a023404782c3080e1e943c691e30e8a1d0c31a820f1c761e9417c87890daa220416a82a7052e23f4506882f076640b231ac83f0cb221d431a856d0c1918d62c79060841f43c415582f311061efc08f88470f72083c2f9857d20b9083e3df87b9108e220c87882f30f5a19949248635133e083c26b8d5d120b234c6ab4635908e43c43d68665249218d431687bf0f72047c16a8e3b097612fc13a81f703ea048c2fa85590c3623f635c88fc8f5b1efc3dc8847023e220c87882f305aa38ec49187ad0bea26643a1890510da12fc4cf820f8f7e1ee4423888321e20bcc1078317194e234c656420f897e1efc3dc88471106083c4698d5c933f358418b8cb0920b20bc48249998d721cec4178dcc8f5b047c71d81230b4e066c2aa86430c5e51043d647b99c7643c415582a9054e0a5c3dc831b024624b2491c7bf023e43c42a684f30db6248a2a6c5a50b5615342fa4923a1e2220c4238e3b05aa248c1538297030646fc10d80271cee0b1c18b89770d323aa41d88e6b07da12fc1238c0492ef38ec3a287430d5214cc32c883f10ea1f6c7a749238d721d1429985ab09e64d52482cdc91b8632c446c83171ac1211e16a8e3b21e20f7c42386631156190c42285ab058e237e01391be908f211c18d83170f7e047c8788e870afa17ca439cbf91832236460d48478f7e047c87882d51c760aac15482a7052e24b41618123108a1ee4455880b8cc617ca3dfc88321e20bcc16a8e3b0f7e0f7c4058e77058621144558663237e15fc64c8e8315d9202e17988830f7e0f7c18c831706362d5441c88ab0cce198c40584c1097e09d421a82c7004e46fc2bf8ad308ba2c72405cacd164a086c2bf81828f7f1efc18c8317063652b459747bf994e2bdc1938323195a236464647ad8e8e10d406746d99882027c5c046158cce19943c6448d854e0a7c0de90511cca09541c28824841f0b5471d90f1097e18545fe820f03aa075c163420f897e43c471d82d50c2a2ff424687a5041e101a30ac2ab05520a9c14f821b0c2a46cc18c8883164e355c07083df1a82060c33188ab0cbf190c2d546158436085c64382c3058a03a423f80df011e35046ab8b270cc621140a785a30bb322a40c1420fa1e2083c24682f904ce0ca2246c4bf1106355c1ef86671156091c4228841136a3442107c4bf09ca078c5d190f11c76085c1078bfd048618b410544078dfe0a5c15382a909190df63cd84e3055e0f043e48d0485730734308405b8086021400786ff0daa4a740de91cd1cae016c295837d1fba391c15c913d0af617643358bbe86fb003c8e6805b0a564a2c0de8085253a1bfc1be8407052e123615582f91259101e29584bd25160af21bec4bd05520af62708a5a8573003c8e6805b0a56021494e81bd097a4a2c15c82a900b201c4270812516410ae600791cd00b614ac15c806b06020a5215cd1cd010a4a740de84bd251601849bf82ab09c24454002405b9cae4a2c00781bd010a4a7402186ff0daa13c480890fd1c8e529436186b700b60a9478082c507de0b4c15c8eff052a018215cc85300b201c4092824517f62b62152c4bd02d646cc17c8125048a01c43df405b8dfe1b542788e470d6e395c808928b00ca016c15e892c835715eca07415380a64aba036c153052a003c0d58323063e0a94187806d097a0ae40a3857b0a8a30e48d48c36861f0aac15482a7061d0ae615281ab063e054c00782a7052a12f40a38545059a30dc2b782b90306099c5e6846308d611746188c4118660ecc19f8889185e10142038b6d187e196c0e88879041a186215cc21b179a098c7478b6c854b06ac18f832302a6003c3d682ab05520a9c14a86130dfe24b4162948f059a009c62c846716de055c03d80550d9a3e8c94941ab82a6003c3d682a7052a0df419482a5059612f4246846708c211a422d82d30dfe1514a4786130c2a2ce458d8b45161e2b4450a82b9108a23843bf834b076e0cfc1a481d70d5206ac57d86ab00662dbc20289f70f2e37ac55d4615801e184c03d85450c2a015436691a9252603b458886211232200c48692ec8c2b003c37f86d70f123c3c44985330ae218cc32d8275048e4702309c5770af61b5c787448d82a6003c3d6837d054a12f419482d30dfe151457581bd03ca2acc0e7948286fb054c14a84df063a0aac15482a7001e1bfc4968453058a151416681e3004e00b40178ae10cbe2ac2152cb291642173c5934153801e12fc1528153064e0c8419286ff15be) (ReplayFast.packedGroup 6 0xc540a082f101a607c41078027049e211c19484d710a20b346378ae501c6046413293ab16f5211e013814105e207c404987670589093e049820f0cb221dc91b41418126101c107809303e2034c0a08847130e26ac4658851059a093c61f49ab841e024c0f880d30282211c4c382970f3615bc27889ab061e022426b822d0dfe114c1628027005a353c7c686590f160c9c57a8ae911a22bba4d5cc39187a30ec19385bf15b9261e4cc879b130d26663d7814f0bdd261e20386ff058a38240918545192a0c9c57548cb8f5e2662423c09305f1210e41c93628f7f49fc45445099cca43520a0c09305560aa4153829f236605020a3c217039209145e74141898207c4049820f052e051c61a830f04061ebc1948141042e1bfc7008bd50c2a090a101c66b190d051e0698323064a083c28485f281ef157c10180ce81a7024c20381f101261e143b980d3065212ec07b87790cc6083c421814709ae21441668c3f187a20e443b879b0c66196432e87be908702242c9879b1879051e10b8121073a2b1a069c0f701261de433187850ee607c443e820f023e051c069808900f60b0c16283cb108a009c04788a9108e162c0a780550982085ca5840d38646083c61e80d30f3613040a741478296051c284c79b0cd6328a07bc093080e083c0f885090646210c04987790cc61e143b982c3058a211401380f7011e02344548e6b1196261c423814f0bca085c1218bf70e2e2ffa423c663108d261e33180930f0a07c43bc82c5011e142407b8027098226ac0a748cb8646083c06984c108c2053c3cd85a318a2407c0c14843897e0b34069450981261de43bf86630f0a1dcc0f8820f054e0a7c19485090b26101c16182c500f621140468843130e266442882cd07e2232c0de854921fa21ec1af83851895261e10b8121242a090c40587171589210e049840700f60ca4107853f1086232c4cc8429042e04841218ac50e2a2b62465c3cb0126101c25d820f10a20b3427281bd006e079493880ac9087083c405899922e61c72405c2170242090c56b471d90a20b3463b450981261dcc0f8820f0f361424203854518da2cfc09180888a13083c299906d062b024c20341f1812607c4203424f907245ca0f8c1f105a107ee2c985970a8a1e6c2848d3883e3283c18e8321063e083c0f8883910ee19642fa85450f3634e20f8c20f10a2283c18e8321232d038672b8e5b06a5027633386630231024e0498a0f01260c7419081f1041e1e5416888511ab620e443b862d1155024e0f8820f001e1e54049809d03f6199c33180e105e6050408c40e181c20c8c1928c9d17b503866448bd5190a0c9c08c80e115d107ee04981fb03e1027604981f1041e003c260814f013a07eea0088ab10860b0a04ec6670cc60464179809d11ae2bcc5ee409d82322bbc5ec80e11931024e04984bf0982083c0f88319062e0c6c12783df0f2a0274a0088ab0c86210c420883905ee0b1c017871d11a20c540fd89868e3b36f446b8dc6862b1e5442688cb0d7e1aa436d85ab0afe36a204ec31b0632003c4054093841e07c418c83170636093c178879518be2ca404f8093013a0b3405082f7174a34e4090865b03ea0c5445586670cc62ffc0708d42862b1e5462f82cd14d629a453383df0c86210c4228841107215cc1638d5b005a21347e186bf02c21aa436386db240e0154a29424f8f2a1c74594831507fe07dc12794011156344c4218344849f199c5ff824f1aa10ffe4288d5b1072197443b43158e3a317c5d28fd91422500418a83ff1a252846333866317fe09d410b925e8e3b130425f8a39062a199c13a4315a80222ac41c845083e3220c10787950e3a07c418c8317062a0c6c6cc8b5d18f235740508a39019d283e25f82d0843b08740508b2e83e3083c3ca800f11061c74507832706420c945088a3b14de02840678a39191a0bcc0f8899294df087463a88d718f528ee5ab8b2f11ae2d820f8c20f001e1c743ca8883141e0c9c1908325142240dc2c3859105560aa415382970a92033c040901b003e044c1088a391ac224b41608701079607c46ab88c91ac507c632e8dd10bfa07c251cc4c1097e07da508cd9d1b2a235c69f4a0f995a0bcc0a085f48e3b083c0078a0f05e605041788e091bfa1b2c29f88830f2a1bc404885770bc61d6c4e689c11c12446c7f8884b1aba1c8c38e831d0d5e0b04a1f8428941f220c1078795141e32b41928c8d194e235c6584a0f9106083c3ca831b062e28267f88d5c935b1ac42834977919a358a462cd510ba634c23dcc5610be91e963d288c111862c9a3d2cb53118a2ca231ad1850c6a35644608d528c6b22f445d8d50891b15645db8744841f43c471d82d5041e1e9417c8e77058a023c31a848d12ee1ee426b89ad0f161b5c2bd8e86935b198c4d5c5a316dd267e02989228f7325dc24687b905aa38ec10782f90586101c3d290f1042e19ac0ab832908521d0c34a878b073a2b524bbc20f05f238ec2468a0d05aa1e9447e87b90c6a0b140168e77080e43c41538297133225dc3338663113a1eb41d988fa92ef38ec1618845058a00bc03d88a90daa1e2c2bb858b12ee13bc02a8bb70072248c8e88919094206d24ccc14f09ae0ca2491c07b0436495448d922e891b1ee416a8e3b041e0be41618635108a0b14046802f005a39dc3d290f107e2248c4cc855d133e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c43e81d3001e1e642be82f30ec60f7c64d89d5061a3afc14391bf0bd201542958a5f0d75074e04981d30f361bcc10786d511323c3c3c5828b061e0c5468f8a951c863a1c6d188c71b4a196443a873b08761aa47238ccb103e0cb467e43158f3621f433588d3119a175446c85cf20ca487c19380f1123624744bf8f1d1f8e25c4244831506531f548c84315870e0c541c48431148a3b0a18ac18304ca14643e7832d0cee1faa187c09303a6083c36a8f0f0f361bcc3c5828b113a21f418781f10796024c0e9820f0daa3c3c3cd86f30f160a2c43e8327152a0c52193c5d511b20c7e8e380f0862b074c3cd86f3041e1b540498f0f0f160a2c43e889d061e390c18a8183113230640eb88e104860ad418f84291d0d0c7e3e7879b0e8636945db88c70a5641e40d743158f36391c73282550e7651ac8858da5119e213c2118d40861f0f2c10d92b7147e390c60c82eb119a391c39d8c1c851722743cd857b0b7a17042dc818304360a2c95b8c0a85d70e240b187cf05d6122a145c183043622741458ad5163e091c319864503aa0bec0cd428b861246fa107c1d30126083c145830f0af6417a187c3151152191c41c830f04860c7c46685d511b22d3c1358d46863f369446782691a810c3e82f879b0de60c3a18ac79b0de6199c82f830f83e2015460c85d50b9e48bc78f90208517086c1c7830f062a199c4398be9182e0f0431083b705162dba18ac21b1152191c41c8247183a233460c430f84361e6c379857b0b7a17042dc86d70f160c3c4548647048e302a187c21b0cce2b545b783099cea066a107c1d3012621144548667041e086c1c791df00da30644398be9119a0f0427184291839083e82f857b221630640f8c217036d074e0f88da10cd6083c0e981b70c42367a0e9c1f11b4219ac0e981b684cb399412a816d06a9074e04981f10daa3c3c64d877b113a083c54d8da100da086c60d82470c6619140eb81d503a63484132803305f63194022803d008e391c7328355072a14ac18442fb8ae215b4630843084cb0a1c0358071169617446ba420f83e2024c82f821b041e306a0f8c57b0126417c0f8820f8cce091c32388a9248507c62bd905f0436307c2db8c0c81a7399440f838917d9024e0698141012607c20fdc38f20bd07c66d08dad117a36a2049c57b012505063cd82cf0daa1b5c440857b1b4e234c6d8413d91061e646df40d391061e642be8dac81271b5c79d406d8126101c107813d0f36034c049806d05f61bfc70482c5246e0c8418e84bf10a21e340fd8d5a80db04f4091820f0a8a034c04982f90dfe01b416882c31cd607c436a8789064a0c9c132814115d611a459141418126034c37f82f9027a048c107806d05a20b0c73581f10daa1e24193829f05560aa41539481246e023c0a0856f0ae206f430c8659042e0e744268ad884cb024c06986ff05f204f4091820f00da0b441618e6b03e21b543c48327064a0504597824f898206f20f8c20f027a1e6c06982a7052e22041d9838b16320c9c6854141827a034c04982ab05520a9c14f81f1028215dc2bd86d7290107c60499064828300dc03d813d0246083c3cd80d301260be437f806d05a20b0c73581610282474407680ef09ae119c23f8b2f064e35720a0c09305f21bfc16882c31cd609dc91b80271236255447c929f09de46fa09ec0d30126083c3d7813d03e209940a0858f061e0c5420382d105f21bfc700824f073a0b0c194880b042e077c0908ac50852109c38a8b68862b024c203809301a604f40f88265037a13043d783150daa048418f831720450c7e3d28b2e862b1844440830f03e2024c0698265027a20bc5b08121049d0c3e04980d3027a05042c5805503e215dc29f87af041e0a5c25f885105f2101c37f830f00f61e2434f86d5062a114c4c88921063d114e2c584ef072206d218fd1d103790c562c584ef006e0794056890b12223d14783896507222e6c0b689da84cb1ebc18c85e50f1907c604980d3027a1ebc107826506460c6418f814b029e1e348f182170dfe114c1ce850d0a9207c2132c0930f5e17d2127c2d105f2232a0f8cc151826230c5fb414785c6033a0a0c09301a61ebc15582a9054e0a7c8d9878c827b1ebc17d85930f19034e09e831502820bc406981f10126083c37f82c51c12051c12787af0bd5093e090866b0a8a42e20a3c1f101261bfc0a082f1058a382409e831501a6083c4cc879b0a8a051c19386131b1d051e0a082f103e2024c37f82c301a604f44cc820f058a382418a812300da39ac26b8545004e0a9c14b8b23167211842bd8b0f076646fa09ec31502820bc40f88093041e04f432985710dfa14dc162413d81261ebc127813d09820c540a082f101a607c410782a7052e1bfc16182c51c121e2c013802d0daa22a433387ad11f60ecc735862909ca051a127c14105e207c40498264827b050417881f1012604f412782658df62114161413d862a050417880d303e2024c1078327029e04f478786ff058a023c7c68570849f0c540a082f103e2024c10782650cb221dc1278cf711950996132831502820bc40f88093041e0a9c14f871d06521ebc3b687670ade13c422982c3058a00b47048d4f024618b432d806d1152411c73581bd07021afc208471d862a050406981f10126083c19284d710a20b3438e8c6f15ca1e6c07193d884cb) (ReplayFast.packedGroup 6 0x198c1ef81fd0512390a133d05f0436304c13586508287024c072860d027a35ac7288543229903960698093205e04f433582671b1e050c07281b6828704f40698093205e099c6c7814320be060c44180d71b31050e049813d04ce034c6b585d1167e19ac0a1426788c2099a072c21b0ff60392230c13d01a6024c81785c31aea172c44185a504da362410d83df0305099e09e80d3012640bc2e18d750b962cdc3358267097e213c6998d8704d6195407288750436050482f426781a6170c09e866b0126118c32a846104ce150c0fb44639b0e2134379874723563d6a230c0930caa099c2a085430de61d2c3a281151f99099e06985cb027a170c59b809300da099c03986ba84cf04f40698093205e170c6ba942b10e21a5431c864702823cb4123821b01c9050e10d82671825050631c86430b4504f604980d30b9223642e78d2d0126034c2e485cf0baa19aca53826b243e301a069c06d0126034c09e8141010a35c40a18461019a3fb40ac81f688c3021400f802505161e6c2e38d908517010c0428e3b2292066c37192250d560f2c9f68bb8828701b4156803d019a3fb40388143147213a41078d40827b048c09e815500e2083c6c68da10b8a35ca107c57d0af64e2a0a0c0d3012601b425f820f0282055415684e31a8234c42d78d368283034c049828b0f361e640a091491ade066c35c8747108a5242145c09301a6083c25f806d1aa2139c139420f827a048c193879b1b4216d46c8413d96a62d242d98b3c81a7024c069879b027a083c1458327a29235bc0cd86b90e8e033c41f865d10e90a2e107813d01a61e6c049874b01b21d1c06784c1024a1104593420f827a034c3cd8093041e2edc8a4420f827a034c3cc879b041e17141458d830f0a2762145c8bb1afd083e09e80d30f361e6437980931ad214ac2cc905f043630446b78247048a098c3a281d503a704547f6413d81a61e643cd809300da048c09e8b3d02aa0a6c1568d6900e614ac82f9497071e0edc67a4073976e01ca09ec12301a61e6c03680930b8a150c5db80731669034e049806d1b22034c2a2854302462edc5a9807382aa01cc28640d3827a22046df80d70f0a034a09ec20f001e04f433181fd03a5083e069877d03a7024c0e9914903362edc1be81830a5635f20e9c0851b2215047288047109a36f443d8d71207e10d47f640d3812636446518f4713b22144728887b1b79024e049853303a6034c107828b0f0a198c3bc85a3064e3b7c422837d0bb10c9e10780d300da048c18a8b528517083c06981d3012615dc29f8dbf11021b5481182f10516048c03d85dd132e3cd42f681ab03050a2e107809301a614cc440828b1a0a074c3be832706fa060c12a85a30c7218ec33283f1183e11ac6a884291b7a22cc6dd437d8436307c33292b6864f01b40cd903f097e0df46a8428b88fa11c460f8d230cca4adc2d18182841f034c0e98093041e0a2c3c28881064e19946118453842e487a193c78511021e6c29985a31b06174c193819b20be086c95b8c22864f1e144408b5700da0c52145c20f1102074c3cd806d0126034c29989d9064e198c14585a309e50c9e0918b57062b01dc0aa428b8cc622a431888410bee2edc095420f83a6034c04985330daa083c2d186630cca0c9c18a828b09e214ac54143159cca2982145c09301a61e6c0e986f30daa083c29985a30c72198c332828b0c760c541c3847d08de118c7548d271aae1a641f8832d8852448a18ac0930a66083c2d1866301a60c5419688b5118e370a196cdc51176370218ac09301a61e6c0e986f30daa083c3cb85330b4618e4331866520a20a2c02a83270f120bc443a832d1a0e370c46a8d57062a10a40cd432d918622ec23b8d5308523492193c21b0517308c45d8c20841f074c36a879b0de6034c049857709e616640c1821b00a6083c14585d3245e246c78182fb0712058c0c942fb8daa4e02145c21b1b06302c7ef92b7048e360468e81d50e763184723420f8aee16643c2879b09e6060c029905104361bcc8df8027041e174c917891912c2009c4ec82c91cee42cc1e582cb097e41bc9bc420f84360bec60540d383a6024c29985770cd6419410787850cc61de42d184f320be086c069879b119a17542e7922f1232258414588a920a246fc01382c91cee42cc1e582cb26f10a2e10d86471072091c60740d383a6024c299820f0cc6168c82f821b0ef21e1403680d3051622a43188647107215ac1238c27109a1832145d05f0436525c8df802705f630342e882c515ae055405f40d383a6024c299820f0cc6168c82f84f30ef21e1414588a9237e009c06982fba56e0b22069c21b0f0a034c095873d1ced0a2e3bc8785108a2104095873d0585083e33581d3012614cc2bb820f05e21bfc3c486c70daa1b5c44085a30cca0a2c832866b0f3617542e785191322248490f922e841f083c2e788d31182362a107c20f195a22f4654420f83a6024c2998783041e220419386650b46417c8df92b7048e009c034863327023ff41c48cdd05f63192193c20f117a19ac0db821b18490c561c381830f2e15dc2fb8a5f061f246c4aa83050c1d083e049866b0a66083c2d186650517487c614420f83a619ac82f8d89043617446148b5d04d628220e9c0930a6601b4441879905e616942d386630cca32b4614830d04360a248e0409380da)) (q (ReplayFast.packedGroup 6 0x9dc0b084a103b23d0c48c847901d9099e2958e1523e107562bd86bb0a5635ec3ba89d8828701b404980bf0f8e04f4058857b11021b3441787cd27d2075205fc0b1028614ac04986eb056204f4069857b00da09ac13381550d76181c023800f109a17ec2a9850d017e09cc6d28daf117a36cc3b387752102327a139c87110f618e437d940a84d702c40a1852b027a034c2bd81230ba21aec4268da510f608b2133cb49169a22f42e188c916a22ce45a788430e69050e0698005055e04f4058857b00da35dc4178d730cd6232446b8d791a5e138c214843f0876330c1ae8e6504ca501410d826904e64054567413d81a602c42bd809300da04f4135800f04ce0a543ba876b05c22a040a18d7a85c34f0c05842958af64f0c648426b827a034c058857b012601b413587c7017a0a7415784bf09c60c34642426b8d7204f406980b100aa15ec04986f304ce09ac43e8775149a41447b886cd07161f4c73f862122163262135c093016215ec069813d04ce01b43c8826b01ca4984278426b81a602c42bd8881154a3dc41c58d03050a0ed40dd83b284cf1b543b8876d1102328209ec26705e201b4049813d0f920c544ec426785e201b4049813d0f92276409186b905e61bfc06980b100aa15ec50d905111021b345a8876d1ee20e2c3e98e7f0c42442c5a4413d85e61bfc06980b10af6024c03682b10d9e1bac09e812302aa286c0728f710716426c588413d855e0bcc06980b10af601b49e18f47097e138c69740d38162024c03685a50f2e050406982af0f3e04f4133826b27863d1c25f885110ee3dea135c0b10b4a024c069879f04ce394415887690ee61dbc0368123235205545a28a150285099e09e80b10b4a024c069879f05621ddc3b981410f2e1e4c036884d10e2099c7a383ab1102192a133c1230a8a46a40aa8b42827b02c42d2809301a61e7c3bb877302821e5c09e884d10e232bc65988bd194904f605885a501261ddc3b9806d027a22049e18c92827b1ddc3b4876f2786099a069c093016216943bb876f00da1f2409e80d30faa046e977811a84cf292c072411b8d7227644d4811b004a13c49e2852b14f9097631d8b7281a701b404987c901a602c42d281d4849b0f2c1e690e483b309dc35d860f00f600dc18281612645075605880550af606dc0da84c10cd6097209ec0b1012601b43e480d3110216943b981f1027a442c611413d8cca168c3228243036d034e04980b10b4a1dcc3b780550af6086c3fd80d311021b34310838f148639fc3e587cd1351034e05880550af61fec10d80930b4a1ddc3b4806d027a034c21886b113ee276209ec7690ede0394278852b146d034e0b1838904361f3c4ec8123245e246c4aa8eb1067a0b7c84b40b1812601b427980d305c202c436d8183027a15dc29981d50f921f1c39c872b255a16643bb86a904ce1f643ed856305860b140ec864883ab024c09e80d30a66075405881830db601b417084f3053a0abc126876906050936049813d01a614cc0ea80b10306086c036888305e609341868be083ab3f5c3b9413da48602c6049806d01a60b84279813d0dae415c05888410a4222a2058c13d0dfe1b5c440809300da034c17084f303aa417c10d838f016220bc7b883b51a0e2fc4681866b0b7e235c58c826b19d502c60698093110204f40ea905f071e1b5c37f8791060201b417084f320ae34346e18db1076a0edc2df8f7106960d0c15682af16c2336c3e4815501620c24703922483ab024c03680d305c204f436b84f30dfe16643bb905f1102086c1c781d517e20ed47b8882f185504f644080d3012601b400787c705e604f406b8735053a0c346588ca7119232ca138c9591d8e3e02131c54300e5075612392b703aa0b220fec6670f7d034e036809301a609c444081fd04c61f1c17980d7053a0c34208426384e21b5c04980d300da0a5417d888103fa175c3bb87730de6007c013805d1d364f1410d8d6f210203347f68be111ce098a138c6db1d960bec13884610a1909c60c1821b00da024c06982950a8635bc23185c3292e46fc00f8027019a3fb4473827104c628e45fe44638306086c036809301a60a542a18d6f08c246fc0138463019a3fb4335827104c628e45fa4463804e01740668fed11ce098c6054461803e46fa17dc461248611840c1806d0126034c14a8697176e1bac3e385770ee61ddc17d446180da024c06982950e661a5c5db854321021bac3e3869511023b2c3b987770823324c2e18ca6852b15142a087c9008e1bac28640d381a607f66fd813d801e0fda069c4f3012601b4069800f0f8e220c179829d0d661b4c1868c970cc60f7c0fe86a90fb222aa069c0d301261dcc09e8881105e367209ec0930eee1da43b986d70aee13cc0368183027a0a543e482af0dd60c0e72383b1104d04f60c184f3027a2edc17dc2fb04cf014c4ec8123124504f6029821b255a09dc0b189d9024601ec491922f00e6143448d8a13006a23e2069c4f3012601b406986d70ee61da409e81439102039209ec6d709e6024c03680e5027a1f2496c838b19f20ed482f413d8dd63dc484d838b19f103963ea90510d521bac3e440d389e6024c036800f0f8e220c17986b9053a1b4c1868c970cc60f7c0fe84108127024c069866b027a40bc072860d0286170c2e8852b151e363c59f8267001e220c1818d992482) (ReplayFast.packedGroup 6 0x7c42738c0480df024c2b0806f04061bcc75780f905170c9c81d420380de036405f888123da120c4b789550126158403683df010a35bc4ec8e3b019a0c340218299050a515467584e3207501be06c80bf110247b42418971123a024c2b0811f0292085c078806f04060f7c145924922920914135c6952381080e049811f01b202fc44091ed090625c448e8149042e03c4037857701f2068e37980bf012615840cd8d6f20760fbc8a494410752068a07cc09304d6066a06cc0930982052406c40bf812602fc8f680f9023e0524260821704061be414a8883051613cc36d818305d6189a14ac19b0406024c135ceaf0ac202146b791490e8e1aac35c884b107e4c540218fe920e63fb2101c0bf012603e40a482170982051408f91ed0ac2066c6b789d91c7640ec1f783ed0796080c0c1828b1d5e4524a20869b0c5a090c135428b910615fc18f420383360fbc71d903b13b235bc0428203017e024c07c8149042e13040a28561048a28d4135924105320a1c0e3900084d738ec732809300da1b54757830120ae528c3a394410d7a0acc32e93292515080e04980f9029201b494641d780aa014c0c141438792138a09ece6528d503e605f8453012603e475787b881f3036405f80930ac201b4441813d05e600d401180250086118407c8d6f0026033c0cd89d91c7607741e5830d090e1b74142896f1c8624a47d6817e827b024c2b091c882670774a3c412b805a435207cc2f300aa15fc37c92ba81cb49ec07a40bf812637c406c88b9200e02042b080910aee163405f8d6f13b20bfc0668045007a0394193828a81cb38ec3658883012601b43c987b30ec20acc4e789d71e3a25d477e81bb03221f9a05fc0bf117103660498561098212fc06c40bf812616442bb9007110637c42b0819b1ade27641e59401019e044451c8c05090e109c4b889a3064d024e0368093017e04f44a781d700ae070c0de815f01f204cc0408e6703ee0394095874b01b20324263853f1c560094022852b0d620c5491982e91f5a4ab43598394825703e40998093001e0dca072c0bf01f204cc0fb80931cce02040de813d129e01b43ea82e101ca1e6c0a186970d4a02449e1860d0aee04ac3b484d31b1222f46c2414382660b8404980f900da04f404080bf1cce07dc07281050f361b543ea81bd129e050c16582030d52020401284f509e2419c65c420389de1aac35f852b2362150437341438102032401281150d51039636a874b0de6032447e802501c904ce07c81d7017e06f40af8093027a253c01b81330406050c1ab8293046d080e09980f90126003c14a93b2826702fc0de81d7012604cc007938504d626fc1c493b0826703e405f81bd03ae024c09e894f244e0e2410183050af2255c4dd900481f3075c05f81bd02be0714049813d00da12fc27180f9006e07948348133109e0d7c1818176826704cc30643039252258c704842108360b2c16683cb244504ce0de81e5129e13bc2958133001e0c0a099c94f0a5606f401b815f00ae04cc0bc89251e8a500c0b58e092736146c130811281f301b405f81c509c612fc0de8093027a253c27780f905c2183429593a706071e6c7928541236221443578f9081f3024c18480bf1cce02040eb81bd02be04f44a7835f0606077418a804718d2032429f8e2b0596003c3568e6123fa03e218ac52b18990c0e05f81bd06be213c0498309097e0c0c20d430987964774007819a860702fc0de835f27d50bee01d903d286e2612170c1d7012604f44a7800f11061e642bc90070c1a1d8477c8640852b04f436a87d503ae024c4a781630712477414a833d12ae1c249bd9058852b02242a2879b0cf61a2439086ff13863bcc4bf937a851b1f3c139d1dd067909ae04993b301264e144e48969011202fc8ee93788407024c8b581d7012602249d441a98c82183a09ec0bf036e06a409e86cd110202fc04993db27ae26444c6893b13e222b470e815f1cbd06a609e86cd0352220405f8093070e37940eb80570c424f5c1db898913222634142897d127627c4456881d0cf6183495080811cce06f4089815f268d07666df8d990b8636220ebc0bf036d04f605f81b7012604f40eac00f1c5104f60ea838f027a22043cc83df1a0e342c6798d0d0b86232467c87351a1d07560d483b7051a024c49741a9817e071209ec0931c5102fe09e83c9017d050e35c87d51fcd02fe04980be827b024c03684e9017f024433584c114ca04f405f809300da167c2ce876f0ee61da43bb8d570406220423d847508fe03946728d1117fa075c0808241164e06a412a81271fb637842958712827b02fc33584c1012601b444187c701220abc2748d5707be198c888894e817f01b494680bf042a19ac260809317fa024408088c5164d02fe05f866b0982024c03681bb09d23544532879920be04f467291dd1a2218d46ab8845028602442cf812b1152207a0a1cbb70a5634c209ec4c10cd601b40dd84e91aa21e6404980bf027a49a46a9880d1a9504f63798a6512a20e2c8ee90511a220d7465d837f070210ac21786bd0e85034e0b6946b1d0a1a8c34c832c817f19ac260806d0f364a346a840b1801e26a2049c06d012602fc3e487c70de604f406980b100aa15ec00281430daa076435d81d50a562a0491c8d731c8e22dc3978d7883b301542bd84ef024601ec01b82670862))) (q (q (ReplayFast.packedGroup 6 0x45c50b82c11dc206049408e6a869715dc037805f012627344e090030a7e490c2bf9330863f0cb416e888300de024c53f89d5139a3afc4e08df3063d0cb616e806f0f2a220c02f80930d96060c17485770b1a086c6b894a9023e4a8c03789cd13820c7e0429003061314fc06642e98d96017c92142dd803e017c16e86cb237d0b766b8806f006a011c02180bf0a7e13b401186ad0de2017c049806d01f2273c49481a31cca39ac16e826506aa0a148f980cf061a37c20d1c277150d03e6441920714fe0bcc9b340bf8d5a4b7c801405f80de024c440805f0976130425f8a39017e1b241ef86f101f20ba41848047034613b4357882f0f9a213485a87e913ba111c7358a588613052450b41a383461bc43648023008e13b43578fc31ae209dc3e981610d26255c84a42e981f202fc364805f147212fc25d806f08b6116408c89cf12aa26e497382e900463f0c6b887d302c24252174c05f012613040a484bf142d03e6049805f0982052425f8043142d02fe02f84c1037a017c25f80bf034628e4260806f0126052404291cd0dfe285c6b88b330fa6429c01a80cf0d5e255c06cc53f259502fe02f84bf017e31948e640bf80de024c02f84c1097e21343568149239a285c5dc804280bf01bc03680bf01b220bc3e6884d0d5a03e402f82f11e8e3c0404286ff10f60f2c16282cb052a0d7c6af84e703790a563f592971cc1017e05f8295071e07c4037888101b220bc3e6829505d2121c1e5806f017e036407c882f0f9a1ab4426838f071605b41c38e8506ae1fac4f38969239a493443d82cb084206dc03684e703c2017a174c6ad109a3e7c4b7429580de02fc06c80f90f9a220404982950436014c244896f1e3a26e48b786c70d0a1b341c88eca852b01bc05f80d901f21ab442687cd105e080e79481358f9a45bc366905e81f30bcc07c40d9817e01bc0498a2b09da1abc06c82770fa6080c09a8c64840702fc06c8453052a4d020fecfeb0835036605f845303fa1f5c18480d9017e2204037806d040649dc4b789b9102e473427183150c420ba20fec7d7017e01bc2298203239a02fc184806f08a6220406c8851063e07f42918d6083fb02fc4408d63180607f40d2431f90a22204675852319d10c260378387071e0e2c0d18e1d02da1f5c4288355104a0f2c1ab8303836e07848b040d9817e220403780d90fae0ba402a86cd06060e1c1c781a3101a3874a35816d10a20d5c1aa81f1079606dc0f0841b12be259c7a2896b1296147486a80e317810c0e06c87d705d2024c51584ed017e0c0c0f880d90fae02fc440806f04060c2493b43158fae0d941c9946a861303640498a2b09da1f5c174830300de02fc4b68961040605b47e186110fae01bc30481b7267a078416589de860702fc02a888100de024c10d8621040649dc4b78f031e3a06740af92cc85d302fc037809308a64aac101c88105e604644eb8975091243541c7816c81b301bc0498a2b0d5e13b405f82770fa60364955813585e61b2437889b7023103663e9838b012628ac05f888100de036463282e9040604d49c442e998ca3d1c241896f12aa0cf414ac1610c21080e3e986cd110202fc02a838b1cfe1884037809314560364632813503e2121209ac96f12aa467206cc6cd09da15fc48b40bf910201bc0498081017e0f2c06c8203071647741e683450d9235c434e82c105e203e408c89d712ea122410885d7145604d42778577122d080e04080931be222040378295105e1f3442686ad04061fa207cc84d105e22043ca80f90231080e4d78a05040605ac3ca88da852b02fc1e5809300de5214174829519690ba63eb83cb110201b40b6835506a60e4c1b591dd10a2138c1ef87fd1ac50a561e580d9010201bc049838f27ae015c310815f13223c7449d89cf033a084423981350232164a06cc8810052018c0c086cd27ae4f6c310898d13e2204c3eb835506a60efc6f240bf8102024c6f8888100de02fc4b889bb01b20bc40b581198d92481a06cc971137625bc78e8dfd0d9a036205fc081012637c4440806f06060bc46fe86cd052a06041c793d7090a3c7410889cf017e046214ac09300de22046f8808106060bc410189c105d2045c08982950b2608442428d71071e0e2c81486af27a10c0e4408483090e0e1c1c7838b042206040b688fa85d30b2c04080931be2220403782f10406270414a801f03023f6480d838f1306156c0fb86af24b63c9214ac09300de22046f8808105e2080c4b081170226164c1088e0d090a1a8c35282c1070e0e3c1c5946b1bc2088c735835703c2214420d42039bfa1b344c489cd01b34f5c0c08117017f15dc53f859280df080c0378081012637c406c80bf1102158445c8d6f13b238ec17f83271326406c3c987b3004a010c9be8295105e1f34427835f0d6226ca14ac7d713521b8465a420380de020406c80bf012615844ff874b117238ec9be922680df1be403740f9a4da236a037c0bf00de0e1c1c7838b01f2385c351903a83470e2c1c787d7285903e605f80d923da01bc1c3838f071603e40d188810126158414a820305c315fc2664295910225c4145cdf9036d080e4dd8a288347220435586990d7251ac41787cd109e0d5c3f589dd12d607c424340f9817e01bc1c5838f01b22204049856100da1bcc757819b13b2068c81d83ed0516163c3c281490486) (ReplayFast.packedGroup 6 0x102e0b18389079a102c19e445b804a220c3658e0905920bc425f803900ae273c4eb89551e3a24a44ba851d08b611ac238d3f11d2e1842235c02508c63b0c1a781e51bcd118e25f806d0a2e208427186a9232e29ac4668a6488b705740b1818f21a90ece44187d910920f8425f83b31aba25dc6ab41098126164c2c688830aee18c4012806d107e20e441e845b08c6217425f84650bea1cfc706810909c60f041e2834f07120f3466f4109991a04241634465804a024c036813f02060404273820b03c63fda231c6430c6215242b987951b31116e41e883f0d96220c22d86f114fe38244e682c713820b2c95f860c88b720e441f86430c7e18c431c8025012601b42ac92e327c23b9442e803703ca08340118021097e240c5d5835508ab0f042714453980a2ff45ff8839119a300a215c85d25e5104670483b4877f0e1c1c491ee876b1bd41f08c5c87371b541cd43ab8d5e15243788795280e1c841f087011c12511a1cdceaf11320b3a09cc15f1f0104a61c382550436120207bc82508560d52037c87b290a185c8bb402581ee0094002405fa4260e6c5f2402582721bfc1da8129004a017c1d5402580de011c357802510a2017c09c86d5248e0454723412980de0ed442884bf01ee04e404981290d5a0d7c20881dd077e114c042924d019a0f2c29f855b083600ec9528962877f1044049806f077e04e40a480bb0cae4cf2208c3b500de04a443d8851097e0214049806d08220b2c22a80cb0292139c0f08ba888ab0d7c356853f0ab63d74513412980de0ed4428808501ee024c515803b02520b2c22a845b0292032c2f9853f0d5e119222dc3bf0272017c5f9812908aa0ed407b8215265209140484455812603dc05d8453818e40da094c05f02720efc03783b510a212fc37f80850daa01b492682c502d6104409481f922ee4e0c3f184e30eea465a094c4bf00da139c6e7812888230efc042813900de024c7f680c90abe4cf40a443bf80de0ed442884bf010a017c09c86d5012631940b083591bba1f548c783351e0e257c20d841903ba078498443b582721bfc049910500be1b5403791cd1ae240fc6328e0107c237743f1889d20c50eae01286d50faa0eaa1d9c06d02850eae08a90568607095409e42dd804619d207bc3030272024c2c980f70292085c260811f00be15dc7a380f1123624744aa8971239a3194240838905ba06d21c0c71f0a7e1d3207bc30300be04e40498d7101ee163c88286d5010a1bfca0582c50f0a4d82181c05f027201bc25f8851070206d49348c6506b20c0a1c0c1390126164c037838107560ae60b182b8875704e437f821b00de214425f805f0daa01b40de928b048a13a451a8c031c8e21ec3fc43818272024c2c9805f043601bc42884bf0daa1bfc1d58e65070224cc781896112de0ecc1af87e317ca21f41c3927687671bfc04286d520561e1478091b705890eae10d8c6507123a5c1ac8f071da2257c4b6841909020b2c840438182be04e4049859300be39941a5cbe5070e3e0216ec6d5010a1bfc6b8903b058a3eac3c287e2855f01b427381b6827301bc15782dd05e6481c1d9834b02c204e44e783810aee024c4ea8ebf1be628ac01d89290756178c0be817906b2077489943b380be04e403782af05ba0bcc903834b070215dc04989d51d7e37cc515803b0faa01b41d587c1053a1ba49c0830d231250048058ede87030d2c16e806f055e0bcc90389d51d7e273c4bf805f0272024c921857f1be628ac357845486cb05840eb818304360e240c9434b855e017c1b2806f012604e430c86af00860b7415782f3240e275475f8df320820dfa157c06f012604e415786190d5e37c402182dd01f20e044e642af855e0d2a1d5c6af012603e4a3085f4855f0abc04982dd00be04e43ea806f00da1f043748a2b01f2024401d89cf0b2224a43f19027201606dca008255223e40fa157c2dd00be04e43ea806f012601b41d587c1053a0abc37486eb145603e404889cf0b22161c49487e3204e402c308940107623dc40af803b237200c454c817c875704e41a5861087531b4435a86ec86ff010c1bf43819382496c1bfcee113a50d2e0498df105ba04e4037888301220cb62bb8a7f1456273c357803b12fe36dc2fa42e9812632d216ec05f02721b2c0c184f30d8e1f5492191bf231200a403487e32016409c7fe94011ee21ffc1a9413980de1e5402f80930d5a0b741a589cd1382021419686cb05d216244a791bf003e402c09c432d8696275475f805f01260dfc1968df306cb15dc2bf9242865b0d9403782dd0de20d2c4e689c1010a400c29f8961139e24a419684bf0d5a213402f9041019e007c01a8025008e010c0ee8e0709da1b940bf841b1cca057c4da437f86ca01bc16e834b139a270404284bf11062134801853f13ae25d44b089cf12aa0cb4356805f012637c49f89041019e399400f8023004a011402181dd236a381c1f990bd08350d9603782dd069627344e08085200614fc4b0832d097e1ab4426809305e20bcc70682c11be21a941e5925b019e007c0ee8e0708350d2e03780f900de1e54441809306950cb616e806f0d5a1e544418093059640a44df89cb065a0d2e36582e90b1a15dc951432d85ba01bc35682cb20520c7e4df89cb01f10b766b8832d05ba01bc049831f0aee0d2c90382f105e637c40408fc11bfa)) (q (ReplayFast.packedGroup 6 0x22ac44187d504960de414e84530d521b7436d86d1076210ac048857f1a05114e27a9062853b01b434e8e3b0f820a741d88ea886f30eac12581fd0712042445588830faa2aac68583b10dba1aa4381906283fb0de49b381fc87571e4c3ca8e3b05be1d0a0fec10906f2024c1d588ab03fa114c2c3906288a7220c0498d4909821602215c09300da1f042f192f286f307f408483ab1156220c0c187d500da0bcc1bc842b08a61aa436e830d196632344688ca688a715fc38182bf0b563282215c57f09ea16ac552437983060bcc44187d500da114c2bf8ca1096a16aa0fec109075622ac0fe842b0faa0de421b880086f31f541bc8800887305843a94379830615fc179802500f6075c441942104ee13bc3ea806d06f210e401b81611e861b64229c30d0dba0ebc754442b83fa0eac3ea8801086e108c704900b058d0f8671d8f5487571f5408486d50756418a125c7d504950eae27a86fd0d5107f63ea8109004a024c25f84d703fa1b541ba89b505770b344288c631a2a29cc15d43758de6414475784f509ee4dba0fec4bf0faa04240128883115626d468b83f104aa04f41b881e509ca195c5d541098fb207f4215863f0c72190c012845308ee220c08481830d960f841d588590d72135c25f863100da26d414784d313521b442728165227a00fc02483750565139644184bf004a07941068bab28022e6226bc4791001134e4418a57280229da147c1810dba0ebc147447d83c606ba23dc1e51dc50eae04883ab0aee26fc4e58a7e87c3042422981fd085611dc25f87d90c8618fc3188639004a01b427886bf0e024c7c1f086a9136a0d640f2820d0da211f43ca88510f8211ec23c8b8e88fb00940f281610d7e12fc049855910b21d241658ee312c624a48704477812611da215c453012611dc0fe885b0212508422981830fb2190c31f86310c720094365847d0d7e10ac704931f287a00dc0b082f11002481c1ab89cf090724a40be442b81261564215447d9106114c01286430c7e18c431c8e09082250f404883ab0f2a0bc42bb89bf13961d820fec4530212060c2778025012611dc36581fd0d620f8423e841107561bc40d189c288fb024c23b87d900da12fc42789b5028611ee441863908f6500441c8d1488f7358c41f8d1688f301b499f44778daa226423ac5931c4907f62298109030613bc321863f0c6218e401286cb1c124c7c1f082770f9e07f437886ad1db6111c4e689bf240e501c178943c83fb1f3c1ae8e09004a104463084bf109e07940fe837a88571bd4215446b806e183a231c9e70fe1115613b84a102c2246400e80f512b2247a229c10923c200940498883030618e432185ab03ce0f861f78264876b47440db43b3847e06d21cdc2cd22f1042631c8109048e0ecc1da839b110647821cdc6870d0a1b1c10d81d70fb2190c318802501260f8437d889914861aa4611845505e20e6c10d802500f615dc07a845327aa246222acf5723c630542a48eae88a715dc10d802500f62f8407a877712362474614925512e2236492b43e18d0e1a1410d802500f6075c3ec86430c7e18c431c82f30d96490c2bb80f51236246448e925527aa25c47af8e5707c10ed61d986870d0a042410d802503ae024c1da846308b60bcc22a807b01ea246449093d513ae3c6c97143b38212086c012807b03ae1f6404983b309e61b6c229845b05e6490c2bb80f51242275c90387011ac9118e049846288a70ecc049845308c7220c22dc58b2485114e1d98109043618e412380250126114c32186311132162c1cdc39b0a9215cc60a445388a611562bb924288a70bcc276821b004a01ec0eb87d90c8618fc318863901ea246c48c8921123a49544eb89710eca1a3498193d502ba3d7c1f0c4bf21a90ece084821b0c72091c012807b03ae190c03684ef076a478444185ab0afe0bcc1d98a3d17ae03d41f0830d1236246414d829d24aa4f54a4643bf91822ffa1dac4ef0212086c31c8247004a01ec0eb864300da0ed48f085ab0afe0bcc51e80f517ae246418693d5050a0da45f443b589e2042410d8639048e1f64012806d0766220c36a9057176e1b0c35f82cd10a20bbc43d8bd08767042410d8639048e190c01283b3077e114c44c85ab0afe0ed2229c4bf00da301422a8bf0876b12fc0368bf908aa2fa21d9c21b0c72091c03d81d70c6207941068a1f16d6511444c89190afe3e1a084c7d9004a024c03680910aee164c2c6810907661ecc70483b508a64b8c772803703ca008c0268041237a24947838e9707de0e541aa44538fb202442bb80930b26163408483b30dea1e4c3658883004a38241da84530ec21d6c1788e0d0d120b2416583cb07de058c1c4833d12b23c1c3fb895f26b2438430844539c121f6404885770126164c2c6810907660ed401280390f66273c4aa892908a6061430844538c7e18c403693f107de186c0df948c87671b2c441802500da1f0453f87010dd21bac4e686a913820eac2784109812602442c9858d0d9613bc4418577004a04243788a7f0e0238244e789cd13820eac30686ad257e068c165853082131f6404881090126164c441806d076617d409f81010982085422984e708210ece37a80930b26163436588830aee1f6431c80250a7e156401c83b32802104470482c705921cf4178845b0eca19e4344840b08c60d540ae93f508d5) (ReplayFast.packedGroup 6 0x11f420e443d8652148c21e81b48b831abc9a645bf843a06c2291c02506521fdc2da89130d7238ec29180390126079c75785210b7b01ec09081e31349121636b858b0f150ca6049832912ae25647e889bb13ea1214229c1e708a512162da848505e60462242c0250b6a01ec13b84851102417c198803702c216de27780550039121603d82770306075c27781b5006e058400e4329890a16dc02f8f8b06520cf22dccf350b7112162da821d0716405c0b081bd110200942608217090a25c448e85b988ca47420d8c6f3036116de0f385b70aee16d4179802500f604644e685b90306075c2778e0b0c2116e64ea8ebf05e6009480b800d02c248422dbc5b505e600940f38119139a16dc7c590168b6f01ec0c181d709de382c00245b58c1a060404985b503ce3abc2c9916b02d64594a2190dd0f1916d627686af0b0202422d9c6f11541160602f8277012615dc2c9858d11061bc43ca86cb217d079e71d81e68ae313040db456b8bca024223dc6cb01f1046690381190d96060a21ec05f004a12fc166837b1fd611ea213c427087a0b1a291c0930ab218642b889590fee38ec0f385230ad515c604985590c321afc02f837b10da3f3a2b5ceaf2131154e0d881e7012614c62c98090881704840a88b2a8363009403d83ab0126079c757827703620e2c0c184ef081614c416f848d00721e744958537a45206d2298c05f079a0dec19d84d786b61842205c3ab1f1506c61d5840b02c206c20d9c1b3037911962bb800483670094260821725ca3e9424041b1835e085c0128121098201b40d881b302a213a458581a515990cbe0b0809303ce3abc02f83cd18c20cbc16f808f011a23f424686b108ca20bc09a84d3a5321fba232c09302123fcc2c780048817009403d83ab0126079c757805f04ee0cf41e6824d05be0bc447e848d060a4c0c0d7891b25c90eae04981e71d5e017c012816307120cf48ee83cd049a01ec02982df05e223f4246830524aa246c150d2e50379079e02f83ab03ce060c0b183890542255c1bcc33d11be3182150c3ab03ce060c2058025012624746ff82df196a383403d821b099a03d20f3c40b07560de402f8277004a13bc36581e7054225ec4c2803702c20d74783833b05be0f2c1f081d723f110962bf80f488170eac1bc840b0712042426b81b688170f347588f071da2257c4b69359284e46521d5c37907161b2441792e7216a27ac4fe82a086f3017c0498379079a134c4b783ab07160f7c8ca82f308164c7465a440b879a46541798e09110612fc242821105e210940c086310c8e044c232811c8757134c4b1802506f204241d584d712b21fdc20585208a47146c0124521835e146e0b090e089af0f3425f8883004a01b427381e309ae22ac316863b07e2082c5cc44d7879a12fc012806d09ce078c68b9073175510961e684bf11060094049806d232a121417882f3042238240c082c9023a044c8398591027e22ac27381e31755102e25f805f004a102c70682cb08490eae02f83ab06f1134e02f837912aa0eae1bd8610866331c40da42a185420cc400242a1804a024c0f3897b25c600e42768f0713d2017c13b81b502c60e24973833d1bd2318403c88f0843b003480b81d683cf024c0f3821d25c5093e4a9833c843b0de40f38bb70542212c16f809311061234706879300da08744e7875d0ec219e45dc83cb18c209341f0802705123c5210ec35d02c2009401b848283cf0de44418025012613b401c86b105be38341d581e70aee141c10e807b049e11540eb882f2169093e1bc80250d620eac049888305be38340f380390a0e0874127824d036a086c175424f8aee0094036828900f6505c908891b24aa06d210ec85d10960b7c3588883004a024c2c893bd1c120f8408188ab18c210a410e8bb9049d0a26144830c896b1af4208c04905050eae1bc82df1c1a38041d58695004a13b435880391106024c0f385770a0e14fc33087930ec2273c4ea89cd12aa3afc208807b282e1284908441180be38246308f9b0126161c2c884111fe50eae01282df1106024c97987430bc6079a1bcc883004a024c0f3833190da1ae497980930bc60eaa0f3c1e707ed017e012867b0f9e0cc435c805f10da0de44bd84b5054200e49838506896b0cc471d437980be0cc43e7809306f2114e3798eaf07570b7c47e437993960cc43e7805f10da1ae43418689110638ec1d5875d05be3832150c0930ab24bca02fc7cf0c1a1f4c3e78331062238ec25f8025012600e402f888303ce15dc308816106b2079415087f702fd0a86341868912ce275423d94270ec9017e012803901260cc475787cf0d721f4c3e5802500da1ea453682ad0542017c30881e520d10cc63e78025066212fc166885106f2152471089c912d2109623d861086f3009419887cf0fa61f2c341867b09e21afc8d6831f280d0cc63f280250a920de433d833108a6270a198c6890cf61c9439088c7119a233c6a98c73084a10dc692833119a511de03d935c86f31f3c3088161004a1f94341867b06f2114c4e780f888a7152401c92a48857009403d82f303ae514c90343798fa6152401c868f0cf609dc044807b03ae4c12084c64702110a762a4850683fb042445588830faa07f456084bf09ae358c6ab88c91ac107f608488ab110607f43ea8109097e135c1e683f11a2d07f60fe83890212)))) (q (q (q (ReplayFast.packedGroup 6 0x258c15dc97f0b810a5601285490d5e03e401b809302be0a540f282cd10a21c94346853100f6014c0569303121d0a5601285490d5e03e437f801d00be1f5c01b836b1cd64ecc7e1834f043600b41c380ff05920bc414a868d0e421c9445a88cf265a122214ac05300f6057c2768037050323c44bd85c0823305b40f289de81f30a0408c801d00be1f5c012806d01f20a5429f85490d7e1434011804d1f860d4c17784bf10a21ff423c8c6281f304640128037003a024c4df89c3139603e434286870d921b2c1328cb502be01ec02988f8852b0a043ca86f123d21c82140c119003a017c3eb8025012601b416582cd06d63f0c1a7802d02da51b416382f1050a1a7434b8703061a32d43659207139e3c749eb91b92312024208cc01d004a0f2c73584bf03ca0b34428841d12be25944e589c5280e19dc07c405f803a009435682950796017c735835f059a39848fe940680bf0a541e5805f0f9a1f2c00e86d50232095409e8e6b109a009403684bf059a21ec23c82bb18c60a04177411982320a5600e805f0f9a09940af86910d1e1f2c341884d0d5a009401b809300da0a548b2807b03ae086c4d888f911e224644e1897b00ce13c48d686b722ca075c03d86ff04ca0c7c16680ff0c5200b41788e131146070a18fc6890e3e38843c9853f0bd617d42bb811f01d90a56049842b196a382402b8295063e08fa14ac01d004a0b34a3682f1240e273c4e688f91382026c801423f8de24afa07fc2cb0dfe0b1a02fc0ff00be04661e5801d1cd600941668e6c81ff017c00e802500da03fc41781091cca095481388271f1a06dc73583ed10ea081c27381e30e3503fe02f83cb003a39ac42686ad004a0d7c14a405f803a017c4f189f101fe05b41329357110220bc1ab83531d0a1a7c1c391c1026a1b2c40a40ff80be24dc4f1815f13e2028c356884d047e024c00e810902320e1c73280250fe23e041ab835f0122161c2c8899506a6402c7a880ff0c0d04667328118847f024c00e8e650a623e041c38119a11a0d3a051c093110220bc1c78817102a188436492aa80bf0094049870900be019c051815f023214c41c7882f1102024c029821b047a1b5c2c58ecd22c6205a11ec38f0d9a3aac49c92e68233017c4e2891d109a1ab40128037003a024c7328de908b6459437f807b043604649da83550d1a00b496482c90aee0bc4775811f02a5046610d802500f6007402f870900ce04641a083a50a2e1b540498de909e2271448e803700da4ed437f868d1dfe010411f808d0386130411e84e9146508fe012807b109a1ab40498033259201c42bb8eea82331b540498de9003a399448e802500da0d4c1a7802d0a2e0e948b286ff1dfe0b2408c81c281470074132884d105e1ab405187eb13ca1fdc01281e7836e077c0bd411985e24b92051c01d04ca20bc0b6805f109a1ab41ab8e85070e080a02fc9c51376009401b801d0de2400c95f80f90136017a033c6ad006e0a7202fc6850d0e1b2436582651bfe057c3ce401d804a019c00e823f006e05841ae81e70de20cbc80192bf014623fc19989cf03ce08fc00e806700be3e6c182838908da0462199c06703ce00741979003004a1bc495f80a3047e0d740b0803727310cbe03381e7047e0d7402f89c31f8e4d5a0f3c1e7003908fe00e81e70c1e007403380250a92400c4df8005139615dc00e879500ce1ab444180f90ec21a141798580803b0cbc033801d0d5a009404984ed0072152411f8333000a11dc2c94333803a019c012854907650cbe197860f003a019c02f8277004a00dc0b0835d26ae27744f28f071f360c148ee838b00f616dc0c1432f80ce007442686ad00be0e24362860e852b0b3414a421d93c61fc200ec0930a62024c75786f304ee009403d821d079a0b7c24684ed00720d94832855312b20074199832e86cb009403d827702c60eac0299322843b024c75786f300ce017c2df89571fa23b444c689f512da08741c5916f026a4194363868504360e44961421d81263abc03386d5043a162c0c182cf1e1e086c43e82ea843b16fc4ac802500f609dc049821d12b23e2c012807b04ee024c0b1821d8b6e00dc01c92e280cf087404992ab0c2208740338025012614c41a5c16304ee01eca2289331d561f541a5421d83ce184403380930de21e5410e891b139e0d9423d8cb486cb009401b888300f6014c10d82f301ea0b9c3ae857f0d0a0d942508932843b017c049847d043a32d223ec6f104ee13bc365843da75e260210ecf0300ce06c61c481631f01019e01285b50362087403382f30232273c49481b5006e0cc60b0922880cf06c410e85b5004a10f419882cb00ce11f42a481bd007201ec09080a90b72242a23ec61900cf0cc4165843d004a16d403d8277006e05840db81df02420294485890f1e6a23c498191d109de15dc36b806688a7162c9c64331887a114c19881b5004a06c410e86ff07960b1c01787d5235a1afc2a480390d56060c277843d0b6a01ec13b81612609114e0d886ff07960b0c178843d004a16d403d827701263afc97281af006e05842db92630dae162c033443da0ca16d2198c88103621bfc1e582c305e200942da807b13e6417c2778331006e128448c8329a5ca06da10ec3cd0126114a0d8c5b5087a256410e832903ce06c2194c32900be10f44ac837b12ce12fc01282cd10a2) (ReplayFast.packedGroup 6 0x7417980f5123624744dc8971014639143eb9220809f0094049803700be02cc0af81fd0aee013c2c5858d11060bcc03d8053043604ac09a80f509da246c18888f907be050a027c1fd004a034c0f280b300be00dc00e809300da03542c885931c76013c2788bb71dca013402091bd124a3d149eb81091c8e22ac3688395104d013e0fe809301aa164c36588830166015c2bb804f071e0f7c9eb86211cfe3c7434489cf1b6a1d6a027c0d5004a07f42bb80d30126164c44186cb1c12017c71d85870b22079425f80b302be00dc00e81091cca22ac0a181c904061ae40bc892512523d144b589630fce08f481583cb0592182435083e1021e3d4401982db00ea013a101c1e5006e213c1af86b11d3224ac494870912c6141c04d8420839307940af8037276a4eda0a1c0d3097e01b40a18a7481ab02cc02b84ef03fa15dc0af8025006e01ec10d81c901aa220c17986cb0405035600e812b0fae034c02f809300da3abc06a917114da11e41e0882483fb07f4048423d847a0b2c77e8e0d0322121a11ec417083a0d5c425880083fb034c02f801d00da04ac3eb81fd25b203540e484e308f245c494441fd826a13b409580b30436014c012807b02be017c01b888305e607f418886cb0afe080e07a891b124223e44eb868d0ec907f6059821b00a6009406981e5006e0e3c49a40d580be04ac35c80b30436009406981e5097e007404992d90392042495680d5146a072c51141c98166057c012803711021b3418f41358c1a04ae059821b00a6009403d80d303ca12fc0af805f006e0074427835f01d213c45db817f124a24a44f4896b12c6028c210841b1cca4ab416583cb11060bcc71d812b058d03a627686b102fe249417688f113ce1a443f840d38166057c02f8025006e0074049806d01a60e1c71d9225244e0b7c5068e01004e01e4016802f00a6086c1788285061a3f0c757848d01d204d40e4891b11462dbc11e8e65255a070ca51923a8393057c4bf8f03148a067428892aa826b13b410d805302be03d448d88f9147a0e9c12340e9803a017c912802d1f8638ec049922701a62834142806d061a0bc4059821b00a600bc03c8e6b070e057c2bb858b01ea08f448d8e651e06528c2f381c31c25038e2c68ef681471f3405140d38166057c02f801d1cd648949138027005a3f0c1aa869f1cca08f42eb40b380be0074049806d02da02cc0718881105e03a406983df039238ec735922505be380409a83551d0a023c14c86990fbe1f846868d2b08b211bc6b08c2b087613a41138fcf0aba19220e4c01d074604d600e806d1c76489c1868a0c81a703a405980e3105e1f3400e816d00be009401b80930de63abc06983570392212c222842f091a1ac47d987ef0a7e27743a289e90d32439c09a41c981a60d5c049805f1d5e1bcc07480b301c620bc3e6801d02da009401b81190d621fbc4ee89e313d21c2409a8507070e14fc3a387410d3203da069c09300be03a407180b3003a05b4012803701a6046435881c90a7e141c4bd89e9026a0e1c88141c98126017c0698eaf01d2198208cceaf0de615647ad40d38126017c75786f301d202cc071882f0f9a00744258119087e034c24683870d62080a08cc02520fe03a402f886f01263abc37980e3110202cc00e816d0ae204645d58449086a123497d8352823303a402f885d01263abc07180b31152163c1d385590bd503a605980e3004a12fc427835f03ca04641578cbf097e22040748cc0823300940f280b3109e12fc071882f110211e46af8d6101d320e425f888110ea18b432e88a91755038e059801d02da017c01281091cca099412a83cb28d61eac071843101d212fc42781e528bd03a600e8e1881c700747358883003a009425f884f03ca11e41f680e3041a18b432e88ab1ac5038e42784bf11062eac5d488ab0c5a21d2059c01d02da017c012809300da1f5c18a8fc3097e079427180b302120c4413289b504aa0fb406a888301c608342728bab0cc6199c5cf88fb0afe0602071c6b90c5a21ac0fe40d583ca1ae49568375144618b410640b380da007418a816d1f86138c01281e5097e017c3eb811906a60d541b781c907be02cc4d48a23040a407400e806d052902ce08c81c907be459400e816d0fae0d4c1b7835500da0c547e184e3004a079425f805f1c76024c3bf8f8d0f021b3c16482c30bc202cc5cf8b7f01d2038c5b28ab701aa05320e4c01d02da1f5c08c835306de0d54440806d062a3f0c271802503ca12fc02f8093175608140e48295838617820e4c7b31aba24146b04119910201b400e831502da3f0c271802503ca12fc1f681190b522eaa08cc01d07de0fb4036831502da3f0c271802503ca12fc02f809307be22a4757862d041a2e945d188d3174d03e634086891029017e00e802500be1f5c0e489c912d203e40b68fc3059a046207cc1c9138625fc4df8f7d01f2017c01280370126057c19786ff05290cbe2988eab25550a5600e80250daa43f4357829c839303e400e805f0fae009401b80930dfe0a5427886bf21fa46b467886d7110207240af8531063f015c310838f09de01ec755893712761e744fa89d08393017c14a86bf003a1f5c2788025006e01b40b683151f86138c25f81e5059a04640e4896505de09ec488913d00f64acc2864295803a017c3eb8025052a05b47e182cd0232)) (q (ReplayFast.packedGroup 6 0x41941ee8e6b1e6a17ec30380ff0aee17ac2f9811f0286224c0368668839f06cc38489e312f602f4a2e86ad0f9a06d40b6839f211208c497881ce8463487435180bd02561a7c8e0941b012601541cf8e6b1e6a272c378857f22a23e2475384b3278e21f45b341b3836a02f4a2e81b3073e05b484482310126487434f91c10afe08e413d869926161bc41e88e8506c20d9c351825104b509ee3e69357216e454212dc0b71d4e23bc3dd85e30f7a1434010804112820b22128c1b5006e487434f91c102da0e7ca2e9089017a1ab43e6884b0fe24c444f280190fee48a211cd21d0d46517405e81b500ce506a118c1b328ba06d405e823100ce3b9a118d21d0fc21a8c0b683d1073e3a141f3929d21063dcc118808f086e4f1c11c823d8c0e19220e7c39f1d4e3ae46c94143a0ca14fc2a586490dfe050a0d9ce6b003a517405e8093036a06cc1ee90651d3e073c07f85770bd617cc29f855b0aae152c08f80370dfe17ec0a18649112619a4036822712322434857414380f6380404682cb059202a4178890b1e6a0ca207fc01d1d3e024c83280ff02860ed47a340ffa0be13bc049801d1cd602f4a2e86ad0f9a04ac0da891b123224348e6823d023e06dc01b807b003a3a7c10b90af03be14fc05285eb0e1e03fc38b89811492290211ece9f0bea14fc101c1b703fb0484857414383e217d40a1855a83e3047c07880ef042e01ec0a441cf80ce47320d9c0bd28ba1ab43e6812b012606d40b6888505e61bc40d984ed0076019c283853f02221d944e789d51a0235c449489811d7e0d5c00c8df3232605fa0d9c0bd0de2024c179888528ba04ac088876513aa273475f81b300aa3ed400a81c983e203d20d9c11105e6470434a930b028741340db41118aee15fc93540f789a6205205ec0f7176e02f42ac8ed30a1903de08881b50286024c4bc8055036638c40e78e490146072434a86990d661af490e80f703fa15dc787832883fb024c4bc8055036638c40da8143039e392405181c90d321acc35e80f7243a474483a40f782da050c35881b50076246c48c897f121a141c29f87470bea0b2c17280f7023e02942f081df0299073e02a803b0a5615ec4f741c9a57a06ce0b681430d6206d401d87cd01260074417839f07a2422490e8e8518b61fbc351869913ba278c4e587090a0e14fc7e784450e8a1e4c757857f10fe4c643b0414390da1ae456041118126417c8e086950d3a1a7c90e801d1cd60b7c43382c30f6e0a2205ec111017904ae36386cd238104460a18111110a050c095921c828721f404981b5003a21fc1cf83d120be1aec09a8225199104d63358142817b2edc04981b502da02f400e839f27c6422490e87cd105e1a7c35191c1036e19ac09a81430e9648ac3a4898910964cda0a1c1250af6077c0ab8b49157e09743cb8206826b04942bd8e2b0ac6077c0ab8b49157e097410340bd812606d4095921d026a38ac2a88563017a417c1fb85a701ae18ec33281b7042e077c1038b6a826b38c45db8fce82571a7c8e080bd812604442d280bc82232edc398410da0f606da084ce310f42123a049d2270126003c9d940e1824e06da06ac1dd03be136c09f912a814738c43a591d4812714c404992a72439024e7048e6b02da06dc0dc8093034a0d5435182c902220242049c01d030205b447d80a30126164404840a39c1239ac0c0816d06a61a7c35186990d4e0b24163827b05ee02cc2f0409387463824735801d036a05b41b3834301261a7434b8701115e028c16082f704a202ce3dd86ec81470adc6b884370886077c7fb409386ce3824735816d05920b1c17b8445086e09443dd88ee80df13dc969406d8472089c00e92e51d3e0bc430a405f859a39e2027c0550af64a4a012c7df23b1007600e804f0369007604980250a620094059804f003a4f5c4c689f10146184200ec88300be12fc027801d00da042494584e300de0dc407080d51155038642794911ac5035602f884f00da0074027928b09c6042425f862d10ea358c3338fe1180501be027806f0009034e35e82db082101be00e8e65009e395c1a98109004a024c2c8858707da3fca02fc025016600740278e5724423f0c73280a31cfa4f5a012c0b300ae00740278e57004a48847e187cb1cca20bc44086210d9a11949c3402580be01bc37f82f10436013c012809300da12fc06984e703c609140908b65159a073c04a820b17fa2ffc32e88cd0219034e02781bc80df013c0de802500f602cc02b821b00be034c44086d510fa01bc0498eaf059e15dc07a8f35128601b400e804f2516035427184bf03c6091409083bf04b501be036801d009e034c440928b01aa138c25f821b10a206f40378245180503560698881003a39940598057009e0da407083cb0365034e012807b0166015c02780d300be086c059805709de013c049891b1e3a4b3448e8971003a013c72b8e6501a9017e10d802500f602cc02b801d009e395c44182f30afe03d402f891d1cca25c406ad0d5097e4882059c01d009e395c03680b30212399494582e90436035444182f302560f2c0708355097e138c1d2830d17aa5164646412b85d2035417988830436014c059802500f60074732804f244212fc23292ba81ab02cc049845a81a7228c0de40b3812632d4059804f08ca017a059c04f0126521a02fc21b00a6009403d838f009e) (ReplayFast.packedGroup 6 0x1932088c093036a02ec012801d20be04443d0922b131225f481e81c9976e38ac8a441118176024c3e681b500da0d7c42986ad13c2251c062c06d036a06dc10b8125178102f636787a70d6e1bb205dc0bd012601b40da80c506be1f3442980bb0a7e156c01d8fb28177009405e8093018a47a40da806d0186277420386ff1e6a419400e8e9f037602ea062c025220a007474f806d02da1f5c18a85fd018a17ac2fa858f0292052c27088ef0caa21543fe9140818b157c29f81b5145600ec05e91e9004a101c2838985129a0bb42fe801d062a009474f806d036a05b40db81e1042e13840bd8bc111de3d2c54c811f10aa0fb47ff8dd8817717ac2fa8577029207c40f084bd042e13841789081073a02ec5b240c386be0f6205ec1b500da009400e856121760d7c05e8bb70d7a1acc34c8e9f02da17d40a481450296078425e85e106aa20941e5838528be0f149b940bd803a158474f91488127009400e8e6504aa019636a888d1d51009600e80251cca09540328093017a158472491490d2a409a05ec025030615fc365825505e61bc405e80c30006004c0128255027a0d5c0da892702fe01b408681b4818701b40da80c5018604360f081b6818b00940c1857f03ae0bcc48c81c8818700944938255027a0d5c0e540bd939a4d6a049c02500da39944da825505e601ec0eb81b7104e12f410b812110fa52c2032c025030615fc0eb82f300da06d400785a51c76019403d803703ca048ca4f8a5f09e22edc48d89191c8e3c7448686dd1db215d44d285c301263262032c00f1c7600940c1857f03ae00740da816d13b235bc0619011017a019492040c3801e1b2c01d852b28f64da44c4885f0d7225f44538748817b35bc061402580da06d40b680250746073c05e800f1c7627646b7810d24820d7c10e80c38ace404205ec1cf003a01b405e811f018603142bf85f10de247ec4e689c10be647a481b87931dd614fc39084010221031693580c3839e0214012839307460e1c44282f3003a01b40da816d0aee03142798e9b202200cc01e8227061a413c06184bd042e12244b889bb23f638ec086835f0439089e8e0869d0da624b2062c577110a1b2417984ef00aa08c406289d9149e1bc48fd89cf1e3a47a428e8981100a32c2062c01d047102f60e7802507462214179801d017a052411380c504622bdc11cc30d012642b2118c6630cbe22ba062c227003a02f40e78149010a00941d1888505e605b42798e9b0b1200cc01e804501860c342f08af70f76433c06282c08187052426f87bd1006030c2fa4227803a02f40e78149010a00941c983a302da089c2798e9b006600f402285250566137c3de8803018617ba113c2f3003a15fc5768363061902f60128387110a0bcc03681b5097a085c05e41cf804a0e1c44282f300da06d40db84bd042e048405ec48912e6252c5e0409386360c32012c88500da06d40b68093017a00941138297053618040b681b500da221404980bd004a089c14c8297036e13840e7422783ca0074186904f24820a7c15383170636089c5be8ac317560b3420181231c7639641c28b94844f089c32e8f4c844f08345c583ed23a5073e0f284bd0242081455b4025836a01b405e81e5012605b401288af0c5a18ec3338663041a23ec0328e9b061a49042bf8317157a048413a40bd812605b4012806d036a02f4457862d0c76199c47d8065209e49047ec8209036d02f6049816d004a007403681b5017a0d7c0e78e3b1ade08745db90111c561d1403287b7061908763e686c9003a00ec358821d00aa15fc57c852b1c9215848ea85f5109637cc7dd87f0843b1f3444282f3003a08742be8227109608c44bd89dd04d643b2118c9cb04d644fa113c6b100761fc47d989dd13c6272c38487610b8a291210ece490ac209ac3a241cf8f9a06d4036835f110a1b240b686f110a61ab43f889dd139647ec2bf8e9b202213b40e78bfb155d02f604982f3003a05b43eb8355104a0ad415f8357021a1bc405e821d139e0b9c3c987fd091d087649481cb82f606d2088c88505e601b42bf91fb13ae25d4145410d803a1ae442f8e590e8615f43db913f0512273c7b88f1d245613ca05ec1b500da07840ee816d0fae0d5404982b5010a0bcc00e800f0de23b5c0a4803b0d5e033c7ec853f0a0e25ec4e582e70f2623ec1348f4a8127221436482f300da06d40b680bd04220434113809314a2293c08881dd03ca02144ec800f0de23b5c35781b30796072c4128357039e2214364801d0ffa32cc247840d0f26346a0e7c7cd10a61a4c10e41cb8fae0d1c1af8c8083670d543518ede8127433c0494111817a06d4036810d110a0bcc1308b80821b221417981e1021a18ec32381cb115e2e02086c1e1048618b43338209170102f644286c905e6007403681b502da06dc0f084bd042e28c45e98be116c628bc5ea820511c623945ee89d917be2f6c40386f110a61c4434987d712e24352049c3550fbe22ba036ce19036a02f403681111216024c007810d2399050e81881b6821b01ec01b8545021904460368093017a003c82f857b20ca3d1479a933b1cd608b48e686ff00f6297c07682f104220b2401383b51c3501b605e8093036625ec4e581cf00da03fe08891fa80db024c05e81b3130a24540da91cd00da1524101406d836a06cc4bd91cd006e073c00e8e9f0126))) (q (q (ReplayFast.packedGroup 6 0x217c35c880106ae060c01281610c1a00ec149823d8a0a141c295853f1c92447206ac1e501a9089e01b811f027e08760ef80a483a315ac08941a590c641dc26d87930e3223a20b6c54f001e1552096c5330b5504363d1817e813b156c0078e2a8127081409e408985560aa4153829705ee24b2036c35f24010096012809d0a62009404881b5013a417c0868093004a01b404481e50aee04b42fd859f0b2e45941f783ed047904b635882670a56002c72e4093836e06d4086802527a201b404e812d0126477400e835f20be078425e945f10a605b429582fb001a004c9b389ee82db164c6f885f0825b00940da803700764f42086c02521de0094048806d013a00940868f2523ba0c5482f8181036a164c26781b703c2183430485b10a562eb45b881d11a31043600e809d062a01b435c885f0f423a74477845709c206da04ec025013a470434a869d0da61b7c877801d043a1634007812d03720432096c09d004a08742c6800f00da43bc0db84bd030622148e0869f036a05b41af92d721e204b41c9826109c20d4c0a78cc0825b470434f806d036a05b41138824821b217c3398e6308ae4dc204ec06d036a04340da812d013a2624036835f152504b601290ef003a17f418a809d1312249c012806d036a05b40db81e1012205ec1ab8a99060619cc0a7825b020f0074474848f064a138204ec1b7034a024c365802500da06d40f0821d0aee027418a860d007605ec492892b13963cd43848107025a081629f85010a0e14ac3578560825b007418a806d097a009409e812d0de237c41a885f50eb6436c3de887d110a138412a8ce2827b1ae442f8e3b0fe9041e01d801d03c20814083813d0a862ae435c885f1c76508a09ec4bd0a0e2e245ce87fd0d5e1384192831d0e8d041e00e853f025e141c2f186af10be43c4132409d834a024c08381b500da00949e8820509e212f40f0818102da06ec7048837009a0e141818b85110a138418e8b9506460c5c160809d219d041e10e8025030201b40da816d04d2399412a813d204e23ec0dd86a1020e0e1413f803284d3069404987cd036a01b40f0802502f606ec358801d12560bb438489e7207a1fc4425885321e23924132c4e111dd03de3e680f684c30cfc1f9827907c108760128090834b024c00e86cb004a01b40da816d06ae0d7c54c83030fae17f433986f1036e07840d2825104b6200430486ab043a0244442801d0d9613bc2bb814f145a2f2c24787932269096e096801d10aa218404885870b22450a128d3670a3908761af87d706ae365c10441a580da12f40da81e1000200341ab816d06be1f5c4128303110a2a640128181034a05e4492896b236a38241f682f1023a1824104814f176614545e2414f8cc6433a049d0ef004b009404982a2818b1b243a6875e8127053c04980c50de60874012839f00da06d41f18ee71ee60d3416182db05aa2e1c1c284b1095e0ab475c8225105e130c20540c5818a024c012806d036a0f8c1a6814d1dca089e13f81bb070905362d280b6818b009406287cb22010316012814d018a0f8c1a6414d843a1ac40da803b004a053402a857b0d9a45d210ec0251cca4402062c0c5029f00940a6d1c10d3e4402062c1b5004a031488087e1016e143c30d40c5836a00ec036835f012600943798eaf029a0e1406282cb02321a64880414d8d7a09e408cc7430e8a212c29f8fb2818b06d403680c503ca00ec10e917f038903160498025092d024e012806d036a05b406286f102320f8c880826515321f2c3eb86c910a61ab404984ed0076111c3f880191061024e012806d22021f5c3e586990d460f8c1a6816d036a2a64049930b00f600dc0f282270a1a008413f82c705920bd4177411980da06d44ee81190f961f5c1af8853268504660129100822315dc05b40c5804a01b40da83e31dce1bfc7b99101069a0b0c3eb827905de0a9c1c240bb897613440f08416812702ec3cd800f004a01b40da80930d5a3b9c0f281230a8a017c7b2839a8177003c012839f00da06d475c809307c61bfc7b98d93069a2e1c16140938546009601281b5017600dc03681e50232048c37f814d022201ec00e80930f9a053c3d08bb7134a24444a480c4829f0d7c0f280370d5a15140a7411980da009408880930f9a1bfc0da80bb029a0462121c7cd0dfe0462118c0ad014a14fc08f85f4823301ec01b81e506be089c00e8e9f02321aac35687450e820b2c42585f50bd6047c2bb80a527f2242c20f842128ea3cd422e80f0823301ec113801d1d3e046416688530461046603d8227003a3a7c08c848d10960b2c118c7f113c617d44888c00829f0b34429814e844f14fc2ac82cd10a61ab40a7c0ad252a1fc20a6c1b500da04441af80bb03ca00dc358814d0a7e4bfc283414d803a00940da80bb006e01b40f2811106be4ba435881cf043a1e84379807b08a6015492885f50aee047c4d280a50d321acc35e8bbf05961f343a3884b13c206ec48d838523a251ac0a7814d0bc108760da806d06be3e5a0e7c07b0246150c0e5cc6b014d0446012905f036a18340888025003a072c5f941118c1a06d403680bb03ca00dc03d8025003a3a7c08886f310be1ae43268e590a7e0b2c056890f12523b02088c07b081102ee012801d036a024c05d811120be18340e5c03b0a564cec4c4897d27ee1bcc3d0885f114e) (ReplayFast.packedGroup 6 0x92c14d81bb0372071c144801d0faa092c36e902b110e223c41a828520aa074c03080d7001e136c09f913120c6161c0458116849706ec00e828901ae41540078863055e183418a81b9052a0e240b182fb0faa0ec415990270d2a24fc40081c300760d5c47985e683770a2400e886303720a6412586951ffa20d20dcc1bb003a0a2417b80d720aa003c0dc82fb0606218c18a82af05650c0e00e828903a6035c0db861102c21f541e6835903c212f418d8925125624a4783870912c60cd420d918f10961a54181431b83c20d640b0860d007605fa18ac7d510c60b92181d055001e1f5430688010d5e00ec283934d0a7e37c489042fb8f760ea217bc6dd075e20d2172c6c106ee2002157c4d90f7a23ba0e9c611055e1b2c14481d70afe0bcc06b800f0de205840e983890c1a3e04357803b126e1c244dd891d0a0e1d7c0f8853f2345074e157828901ae003c00e81d3055e1b2c2bf82f301ae1bc44b789cf0ebe1d943c9887d05c90ba6495851a85cb00741448827070e3d2c24781b70976218c10b83cd0901074e0b081d709de1f5413b897f12520b3c5158085007606dc88f820502fa05e44318d7106ae07740e98800859f00dc03d88f8857f119428e42af803a4154144c2890c190a9e0b08ed11c1e1c2a144c6110076035c35782a7055e0154366828902c209dc00e82bf00f615249818ac90b6e243c74f895903fa2e6c83b42bf803a0afc30882af0512035c37f838b0fa6429c4ab89590e121fdc9fb8e9f220a17f401d81b70c12447c1028863281617ac331848e857f0abc15382890c220e2c3e986210e9e0d2c63242af8512035c3088161054e0e2c36b91c10c1a0abc15bc9371f010abe01d870922fa4aaa153c2890c22058406b91dd202e255c38485310c1a0a2e9fb8e2885131b2444280d70de21f4c13b828b09de0a24179857f0eca10f44e74289851613bc14486c9110a035c00786f10c2205843e98277012218342bb86af00763b6c11089cd123224944bd875b24520a8e10283508517035c0078cb505121f4c13b86c901ae1bc4935857723f618344e784ed0d5e2602144c6c9110a035c00786f10c2205841c587d304ee09fc310860d09da1abc189893b1f0232d213fc38b0fa620744f889f3131a3b1c82993d7196909a64bd934c84ab13b43578692847b162c7bb42378d5e186206bc61101ae0a2c0498957003a217c35c8161202e1f54306880100760d5c19a833b071219ec0c1825512f608f206bc28b046e1ae400e83cb079a1be413f82691c764af443383e118c209343db8123005e0a241868e4305360a14442838b02aa2c4406b8b188517024c495801d004a19cc1ab837102be0a2c0be429580a2015c8df4265a142183211bc23720be007442f86b91d3a08dc96c82690126255c0b18389202e0cd43ea9424846f183400e885f0d723a7411b897b04ca009413482550c2109a61e682de84cb08dc4bd8f45012624dc00e905527ae3aac0af8610846f007442f86b91d3a08dc01c8d6e846f007485d853f0f42024c4f8892b0a0e081433b867b221221f444680ab004a0cc430840ab8c42472a049c01d10be1ae4384898d1222024c0128ac10c22183401d80ab1d3a42ec96c919f059614fc102888d03ca0a549eb40ab803a024c308885f0d72183401d867306ae00940af8ac1122226ec4c687091c7608dc1658d6f03ca05fc494896301561b2c32080571c920994884874111de21f429f84bb0462141c20b807900f619e41e58251059238dc5b340ab803a217c35c80931582184438489bb0fae183401d82371ade0794165891109e60c441578cf1110a32d42a185070a0202ac33c85d30b761d6a11bc01d10be1c244c689bb0d72024c3068611007638ec0128e0d1cb21d0c3a486410f2614fc18885070cf20b9a049c01d1222263442f86b91c760a8c70480931d3a1e8485d919f22d622e40b5916505960a5c29f888d11120fc447093d70c660604a2181130b26047c2fb87c30155024e1518e0918c20074384885f0d720a9c13487d50c1a20041ab8611051608f40b0867b067625643fb817f012608dc0f292bc84d3183415182a7003a1c2435c82b70af209a471b8264856f0a9c00e89bb10be1ae489f80391c761c2400e8611046e0a4c72c42a785460a9c30680390546253c15384cd0d92221471d89bb0e120fdc2cd858d0a860adc3c986710eb50ade00e885f0d7244243a088af0c6217da153c94f003a26ec42f86b9099a44fa151c9bb003a217c35c82a3054e0c44157813d227e15f42b042af862222141798e3b122224744dd86b900f60abc2be812314be1d840b980010f2626940da81e504d50abe00e89bb0e12217c35c8e490e82133429f85591d664d2a153c277131a0154308860d02c251eca38807b271d0a8e71d801d1222217c35c8e9d0f42467c16f8d6f11de21f444683cd09760a8c15382a98b7a06da153c03729110a8e1c581630436452a14fc5bd035d0a5e36b859d24a50a5675d80ac8527058416f8d6f06b22e6c0f288fe851700dc01d8e2b027909fe00e83cb079a4af416f857d07c109ae71d801d10ce0b7c3c98e0d0ec109a6365898d003a15fc2bc82510a263c8c95e42659c92217c35c8e3b1cb21d046b7853f0072140212dc037013a443a12ac01d10be1ae401281611e0e405c3ea880106ae0cec33d801d0faa)) (q (ReplayFast.packedGroup 6 0x38241ba85fb0c0e0b041648f510c921a74a4583551bae09e42f383f3027e136c89842b784ee1f3c1c4943a83d322340078031111e221c04c80910b0e057c15b804b20720274023860703d2512a025c17b03ba012c0ef8081013a376a15bce65111a003c018887d1122223c443839b013202442c3857702be1b2c1ab835f06860d2c15b90c91be10d2e02b89cf1e06179c1c38de28687223400780310122161c09f84db226217ec3039434856f003c378875b1cd6468c1a985571ea10266446839b1122009413b81b90f9e05841ae809900020adc37886ad1542208a15bc099000222441cd8031004a06e41ae81610f9e438c476833a81330094448839b03720d740b0827700622234447887d068619e437786f11c120e4c4ab89591e0e26ec48e87f712be0adc384803b0a0e51c481e817f0a7e02647248df10be90ade5db82b71c1a377c3a2836301390d0e448839b004a06e43e782770062223436584ef10fa0d0c3568edb062627347e883051f3611b49b38764868700940dc86cb09de1f3c13b835d02c2438c19d89570d261ac4783895f12b21fdc4dd8e3b056e38343b28ddf0af2123215bc02505960adc6b7430b804a0d740b087cf21c60cec783895f12b21fdc1f0819b05960ade16f8ce70a4100c6446839b0afe075c44882f30d96221c43e8031004a0adc4dd891d06de1bc40db92e501e6066c6b781f10146158483980ce856f00940dc835d02c21f3c49589571f360dec1e581b702f605f40ef8755006900c6448888d0736223c43e815f00620d2c15b857f05e626ec312834280630e6c448803106ba06e2018c87d112222341cd821b06ae057c2bf81d705e61b2c018800f0de20dbc4e789d512fe3c0c4948ebf1f020e8c07a81f11d5a05e403d802303ba4c84102866c806339941ab8891111a075c43e80d706160d7c7358e3129160d3c22688ef00622084396439b911a224443e86db030646fc4a78dd705e60e6c0c1894f04360bcc14a815f1f0224dc499891d124e05f41d1c003007600dc78280f4873f057c0dd839d871209c4182439b8052086c0af83571c3e3e04781896f09160f2ca45835d03750e0600785a707ed022e446888f112221f44e58f3501160bcc0eb838107361b2c2bf836f0ec207c437892b90f2615321cdc6db0b063b2a045cf070c7a191427a888d110e223c44880910b0e022c2bb85950a72003c36580d721e20e4c7329369176e504472380230082013436886dd104220941e382b28727035c3e78c611f350e0600780d71e6a18f431782f303ae15f452f861b0d750dde0dd83ed20c50dd630383cb0c1a17ec7e4914286df0bcc1b2c57f0ec90d8e2a885590b4215e4048805505e6297a049c88f112224ac38488210db61b5434f869d0d2a024c2e0853f135a035a0aec15d02c220920b8ce490e51024e2958925125624a4783870912c617040498e490e821d142fa884b0caa0b2c30d9251043203f408081710bf223ea0b8d2bd237607940b89144869b24ac384892513961b2c1a38641040a37c42fa87931ed639221a3c047068d0d2e446889110fa0bcc2bf834d0f261d844e7892906950d36448888f111a21f41a1892b0697057c6eb869502fa00d601a803b006e0d1e04e850c868715fc17986cb131a26ec48e8e2d0eca1d840b986f1023e174c2a685f286833c0c7c0430b85e6086c25d835706ba0d7c73284db1cd60d3c1c385e71e7e122208bc30b0b2637c408b43339dc2010c7f6432586ba0e849e5431f9096213444892f885c70e04392414b85c6052c2d88fec85ef06f409a82e5251e058c17b8303063b27640cd8315894612744134303810a0d6c3e786b1008600144299351001e1bc41818f9513ba278c78389c523b6130c43d925b0f2a356c66c83c51f310c0e429835b0f9e1e4c2f18ee9228e032c31181dd137e272478389692302476a17bc1cd07a90b9609a82af83a64a3a14dd09d25b645fa0e9c60f00f600142bb81d724aa246c3ab4135804a0eb409a81d3036e14b4427829b00f6060c277802504ee075c3078161006e23c4492922883a70abc0e9860e855f009409a83ad036e14b4427829b836a0a66358835b0f9e058401d81e10fe2519c74c4135875a060c09a81b503a63dd441380b7114208620e9c02506ba0eb429687cf04ee060c35d86ad26ae27742d98f74826b0eb4296818309de075c03d8135036a00943e7827702c20d7401b8bb526ad04d61d6852d036e060c01281d70532227c0e981b50de6048403d84ef04ee058401b81df026a0b3c757890f13490a660db812100f6060c277802504ee075c2bf81b502c200dc12f8f428513262470781b484cb4c2c34b941a83a71a5441d41c78376007413281d310c62b0435586bf038e25ec7a28025129e0a549b385190d964152132c1bb003a18444318ac10d7e00ec34a86ab01ae02442bb824b0a56164c378899503a6099449b870913762474283853f15720d44835875a84cb007443182af0376009402b8ac10d6a1a543eb82e50c2200740dd8025106a375c1ca85e70385074e06b801d10c606ec5608695049600940e993d68497018c714800f0a51074e0dd801d0c22218c56086bf00761a5c35580d7131225f42838ab92075071e77a861083770a240dc81830db646fc41a80691ff906e60dc8163037618441ac8e9712b21fdc13241bb8c22) (ReplayFast.packedGroup 6 0x270471680b70b5614e416282cb047e1c8c38f84fb0c3101be0218031003a227c00780811e6637c44ff80cb0986451c8f5860e806321f4448888f110e2234018806f008600140ca80930102032407e901b019607fc6b7800f01c6161c896816709ee0b64169913d106e526c125806125160acc3dd85f481fb3ccc04080051be2040c07e800f01ae401c7f486f902da168429584f50c8a320c1f8900082db060c3e2821505d503260498031000a01bc021888d110e223c0b680c91be2003c2d0856909e6059c7f240c9911a01bc0b6819509da00c40028577111e224443e81ed019200940c1827703721b2c2d086b10f9e158437889b70ec90326018806f0086024c0408891031208540f980c91ade0d0c1bf41ed831208440378093010200c4021888d11220bc4803811321960dfc0158181294a07cc1a180c8831322340378093032a00c40028887111e224443e818905e2401c007855f03da02046f0818109ee044c1178ffe83db2234448806f10fa223c4438031032a024c0c4900706fe05b40408043068603240f68ff2868700c4448888d00de06540078093196a092c94588870abe00142f182d3068652141f686051ffd0d0e43c88ef04a713840de424ba6a206e20c4c081000a010c12980c90596062436d818304961f1406b874b079a0baa0c4c16d0a7e00142bb86cb0b4215842f186f10d5e1d944e689d7138225d4392884b11de06d40c484bb1ba61222129c16d0aee07cc77081ff212212f40b384f70fb6253c36585a10ac21bc43b289d712ea122486a83891bc1024e0ca8031000a01bc4468887111e224443e82f3012614fc0b6812d0b4e13cc0c185610abe178c2f2821b0de21abc0b3837f010a3f74034825307960f34a428e6510a621e447784bb21aa25c44e2872505960b0418b830c84a70014034818305e615dc02183430192413c0de821b048a2f645b18253158d0d0e0c1821b03ae07cc25e8df9257625bc0c580131e06374c7bf4093800a024c1a18fe90146021c2d3434381ae075c17980050aee010c37c80e50b4e169427a80870306086c1758d6f2002033473b80692481039672480e503d305242fa40e58df20bcc6fc8d6f010a25c4066891d03e1024e002857701ca060c0c3821b001e075c1798043209207c40a4891d12e202147f68d71012612f41e68e570a110396378800f000a15dc02186cb06de16ac4ea80871d7e37cc91a4093842a4dda037c87d11222234018809303d201bc10d807b03ae0bcc30780050aee03d448d891d24aa25c472b8e651fa64352045c57f01c901be018860f03d20a54049808b0062224403782a382c60e246fb89591d8e09e67df81bc80df024c0458031111a395c732806f0d421b4436e8821048e20948788279249501be732888d006207a44a7808b0d620a8c0498887111e409c123806e854706a444a92a0848f1704548825080df399472b8e3b21e2392414e806f1c8e091c27a864907da0d4c1b681bf0dda0e5214ed0f11cae1a6c35986bd072a09e601f949a84a31ac4378854910a60b3439242479c9221942ae874083d300c40da41958062183a049c0310126183a04cc1632589024e0458031111a223c448887d258a024c3e782770d6206d402b8fe1020238ec16f80991c0215fc4918247023e04847344101807215242d99300813338ec16f90e31c1a0baa049c27700721ac42768183129e46fc0b182f303ae01ec10d80271d260bac4c2829d18c1022e30880318116183401893670132224404580d70062071c0af809303ca00ec99a85c081272234448808b01ae003c018887d0736026401d86af0122161c37881c702be221c44780930202273c4ea89cd12fe24a475f89c1040a05f40bc8351081e20b2080c1bb0d96035c3048f51010200ec37881c702be1d941bb82f105922a6434b834d02f9024e44688910116035c007887d073600ec36586f11312264478e897d1242273c151875a81170e6c04c8057111a1b2c0f480930af2040404586b122e9022e446839b013207a4049810102be00c444780910d761684045853b124a3a540ca4101807600dc35d409383d202640af839b0062223444788911c92024c1c4928106ba0c1409f895712b224743fb85f502fa158401d8362812707a4724809902be0e6c02b80311122489c1af8343006e079408086b11d3224944958f7d0e12141c522853f01260942080c031013207a49138e4904f20d0c0f2803706be057c443888f0ab205fc4928f071c1238ec048808b0bea17ec303943506ea040408190b084f307a4724803104f20d0e6f887b884f3008c448888d073600c404c81e9244e0d7c724815f00ae1b2c443888f006e07940488ee50aee161c74c84cb1ea22494049855d1efa09462fa9139027d07a6446839b112202640f4887d0062051e02b825109de1b2c37886ad056e057c365803b1cca1ab4378800f02fa0d5c1af817903ba09e44e7897f0a0e019c29f80811be2051c06585f505ba00f402287bb246109e604885771cca1d943ad82f11c1239ac3c990eb05820d3c34e86971ae20b4416b86ed03be070c1ca425180761ab4378800f0d9624944958f4513963cd438482510a0e2914033853f1c6e10b20f4c891073613bc44686cb01321bc435682b71cca21f444788870062003c02b80910aee161c0f4892513963df4783876505e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c0b087ed28ce05fa0b6c5ab1d8a48241e592e301fb07946228fc881bf021c2788e3b176e03f4702800d0ab200c4427806f003a226c322862f10ea1d2416d8ee525c6008c0f2820d17260e0c73290fe810f01bc018801d1142227c01c80b7010e037c0eb807b026a0b942d5815f064a14ec29c80bf0f1e213c0f280e8817f00e42a480be81bf00c4037801d113e1b2c05b8577010e1ac443e80df003a3b149e492090f9e1fcc1ad884f079627844b18419083e130c9d5415d837a257c0f1841e822b1f3c48440878062007444f80b70aee01bc00686cb10fa021c2c380df022a04ce1f49208822b00c400e88a11136418a06fc01d0de21e542a486af14fe27344e087211bea0eea043c031003a227c05b85770d9601bc43e808714fe0aec4e740878062007444f80b7114216ac29c853b00de01ec0eb803909de184404382f100220b240f283e304ee10e2043c031003a227c05b88a10b5614e409684f50d72184407e806f00f6075c3ea85770072003436584ef10fa021c3b287610d1a1e4c2fa8741023e1ff40ae8f42810f184403d81d70faa13bc4e789d5139a3c744948ebf1c1e147407a8025033e063c0f28e40801b01bc018801d113e15e40068127010e14ac0db864113123c744be89cf1d6e26f2043c06f001a049c08f8031003a227c45080df0b4218f432285a5001e226ca08801f21b1003606f8031003a227c45085a1001e1bdc31e862f0c8a16943cc806f1136003433581b7010e5044307860d009a0c947629209240a0e0ca0681e5041a213c5c940878a86021a006c00d0a5600c400e889f001e15e40378a4701be169445085a10c7a191444d94110c1e183401a8023064a3ec40af91a102f9003606f8031003a227c2d288a10b42003c37b85790f321b2c03785df132e266c7a289290a32003402b8025036a438490240fd903e208435440878a560ef2037c031003a227c037800f017101be0378031003a227c06080870bca02da043c08701bf00c400e80b7113d021e018801d113e01bc2b0853f10fa15dc06f80870d9629fc4e689c120060cb430840df8aee00c400e889f00de02742b086af0abe14fc450889b10fa075c096818301fa20a47d080de81fb1e5400e89c713aa35143b0885126a5037e3578795003a21f475f80fd26a6214443b8b5b1552037ca148c27093612948518d5b1a520fe45e340fd8f2a00743b080f5139a084410989c11a8a2144183406f8062007403780b881a31e642be876081931b2c1b240b993b2128c0cd409383c246f2041c6ef283501be018801d113e21f4007879500de1b6c0418111017228ac1a386ad109a1a5c0499353279e1d8477989cf1f8e1fc4192860e812700c400e889f00de060c00780870106044405b8a2b068e1a5c04986ad0172011c3ca887d24b626fc4e189cb1f8e1d847ca82f107420f8c0d94093909a1e54007801d02923ba4109941b098621ec613849b1ab5020e018801d113e003c03787950106024c0a48085248646fc774801f1fda032426183ff16ee126416040c980de020c04980850062007444f8183001e021c8df801f1fda07749218577066603449a991bd17764cca049c08300de11848a740838062007444f800f00de021c1658082810f02042c68df11bfa12b4a3440838d5e01bc018801d113e003c04193532052021416989c3138e24a44a5808700de060c018801d113e003c44d91bf0bea007c3e080cb0dd607740c386570076057c74c88771d81021e0c18031003a047c0a482130986095c0f082f70c21020e3578031003a227c3ca887d1ae240a44df89cb02221d82037c031003a227c3ca86f110fa1b2c049875d139a270404186af20e200c400e889f01261e5443e806f010602dc45085ab0a72021c27a857f0d961bc43ae89cf13aa3afc494800f0192184401d80fd02924ccc012831b283503f63ea80cd019e04540ee86a902f23b0441087fd02b9032604186af0062007444f806f1142024c3ca887d0bd202dc2d580870afe1b2c378875d139a27044ea8ebf139e24a4277800f026a068c80183a109fa4ccc06680cf0046010c0ee90891d01020e018801d113e01bc45080930f2a21f405b85ab010e191428786cb0de21d744e689c1139e13bc0078047017228ac356823f03460b2c9e780cd1fda183c104814880df00c400e889f0d961bc443e879501261d744e689c1001e37c40378993059608fc306406f8062007444f800f1be21b2c378887d0f2a024c3ae89cd1382228444d86af00de08fc81481890b0e418c86b8023010501be0378031003a227c36586f110fa1e54049875d139e003c6f8808112520b2c06680cf004604cc7d840938062007444f800f114221f417880c9010237c404982cb019a007c08984a50581024e018801d113e003c43e87950de2024c07e89bf047e28aa07ec6cb01f9024e43e8031003a227c0b6823f0062007444f800f10fa22840648df10102024c17886cb113606242bb858714fe273c4948195022608cc83141958076020400f818123e6032a0c4c01d016d05b636587950de200744df80fd939604443ad40c985e21b2c3ca86f1001e00742bf935314fe214404289cf139a3c744e08e2d016e16ac29c82c5059608fc391871f09f628aa049c2f10062007444f86cb0f2a1bc4450887d00de15fc9a98a7f10a202144e789cd1e3a) (ReplayFast.packedGroup 6 0x14c1c780d9000a15dc2c582f3110a039403d80f5123624747e38971091612241fd83f5245903960028577003a158402180e481b308f41c78cb500a605c400e8e4901ae00ec1af815f120e0c5c06c856103d103661af803b0d6201ec0f280e9088a212c49580d90e8d0c5e0b8803b196a007472480d7059635bc75d81e5088a4f341184171847a32d400e8e491c7615645db92e3091a1aec0b882cb1d7600dc0f28293004a50bc118423da37e007c772801d1c9208f4186c1ed10cd08f606b8e3b196a0074006823d237e009c03484a50796127435886db09e639242478e77061a490418b8f4d0bea212c39d8bb91c8d123e06b8cb5003a003424e835f0306057c0eb8e491ade3aec0f280e91096123a252c2c7209e0b2224ec4f30db607b400e8e3b257a391c204c49d081232d2138c4710712058c1384409800a162c251838b081206f2251c183237e01a424fcffd01bd09e64ac8ec704f1127600e8e49093a0eb4425861106b61f3c97181b508e23c1c4ee922c8547015c151449d8c220d6c00e8e4925c61ac41968f071fa227744fa87cf003a1fc4425848f10fa02ac0da4151893a212c08f86111c7600e40a88e030686482409f87cf06b60f2c0f1841f12be25947838911171a0cea0a8c1b500ee392400285770bca05440de42ab8cc643020a8c05300f605441d882ab1236495490d449d9c9200142f287471ade0b5403b848f11de13445bb8151241107467048df5046a06040e8449b90fe4ee224cc3eb1091121e7b9848488fb1564425884f1c923d6a23dc00f2871045613b811488ab11540dd4479801e49f2074c03b01d111de2a28a1888df188441343a79206035a1a8c00f06a1061e1ae818684f309e40da429b80a60a6a130c17504c104a609483a081871ab40614219874e08621b8d1e706e1087e007821e88db1f4c9924461a5ea37c222bcac922b9114e276891688930154949408b80aa022a1b7c6cb06dd02ae36680aa844f089c6f8444580763a620f3c1e7036910f60bd81ae839f00e40e743c39bea0f0a175c2eb037510e636693e8886f4544a31443580f615d2219c35f0c1510be46e81ba885b0584385442b89de50ca20ec00f25f9106e9b2886c8823003c8b3440f80f6228a0cbc19703691036029909e88171b248eb4337866e06ea204cfb70375100e27890448517003c145423d8dae08f2200c86315810ffe29585f487f3218c29743ab86a620941d5849e87cf1c0471943e59f5606ea1efd3f103750f7691981ba87b321fc93c43c7803a503209dc12302750efe1c78ce0877b4a040dd4137826e06ea1dac57725690ece9938e56868b0d149c943b180a642721ccc00d07310eb6006848e852f1bfc14b414f829e00321d5d0cf0019083e2bb820e87531bcc90743a38afa477a1cdce091fa90e0e00687e2870338ec9de436990663d1a1b2cec906d10d8e71d8a0c869f0d6454c434d970e10da1a2c3cd06890d2e75d900886870b343f941058de20412196c9fb03750c1e75881ba85ef021462a424b9cca3ea2119c8af001908be452800c84573d840dd41f3801a40aa0f6c00d1ecd06e62c3853c83470034415418f930a2644295857b25a1038e1d680df801a209a05ac07b045502c642780e8813713b40068925286609dc1d08826806301ec01b8357006213bc0378925286609dc73283a107c605340c7835480df057c21940318db613c482281750621003600684f30db602d43ea89a900de06e404d81e5001a060c0af80370062007444f887d01be075c03d80e30162501c33f94188163057c00e80b081c701ec00e867d280e02c608880e3137d026e00680b50faa1b6c27989a9016201bc04d807b03ae00340c181b902be00dc018801d113e21f43ca811101c624944df83d321861bc403d815f006e07b43ad86770d0a26c448c81a283db1bc40af8037139e27541678ebf0cfa068e84e84c923e6113c225884b05961c7a058c0b50faa00c400e82770161038e3ca86f11396038c343875a81630f8c1f2409b8136003405a87d50db613cc018801d0162227a0b6c86d0a921abc9b240b5801a060c0378031003a228444f887d016a05b413b8163129e46fc14a807b003e06e401b832503462de40ca8822834700dc03d801d0346213c0f280e9176e02dc1c085330a1906e6006894f030605b40e9806e834715f471d82df2632034478c8a5e833f23c4176867d13ce38f20cac4ed007223c20c7c0231dc905b6018801d07423994006816c816b0034018801d016a062673283a102db0f8c1aa8029237d02d6037803101be01ec0eb801d113e1e5443e8111016a1d844ea89cd1d7e27040779003014208fa05ac00d00de037c0c181d30062007444f80df022200340c1816304ee01bc03d81d70d5a21f401b91bf004e038c4df823f280e0b2c05a40e3939623c43428a7e81bf00c400e889f001e026e00680e2810f41fc0bf400d810e1834043800d0062007406f8ccd0062007444f86cb09de01bc43e86f10f2a1ab404d81a31386273c11f8a7f0eba15fc17883ba813701bc018801d113e21f4012928f064a015c42686ad0d9613bc00e80b70aee29fc4e789cd13c227043489003047e026c9ea40df8062007444f86cb00de21f406f86ad280e26fc4e5811114fd037e018808709e20034037801d1142227c5db8e3b1c0a037c0b680b6830f)) (q (ReplayFast.packedGroup 6 0x1a544929417032904fe724809b01b214fc47784d103fa046608c890e81ef0584425885f0f9e1ac45e18444816b026c06c8e3b0ab22edc05a8e49257a12347ad914925c60b2c425885f03ca00dc1ac81610f9e05fc492892b05da3c1c48889e70fe2449c75d8230816b026c06c80f725c60d6405a912f0686482409981e50796078c20b84bb098608a409f85a904e9078e4b181199252146a088c0d91bea026c7578aad0b260f649dd40b581ee4b8c05a8d6f006e079475d82cb013605841ac855902fe24ac48880a5023e17d407b92e301360d646b7803703ca05840bf892912c60b2c71d87370c1a05d423e81871b72335205ac0f7176e156406c8e3b091a1d2475780b5016e3b942c185890042195416383eb07d20f1c62b40b59d5e026c971816106b22edc13b84ef00aa0d1c01a81e5016903de06c8ccc8137036404d8c09004200b41b183e31dca03dc7248ea71c624af47a6869909520d5207bc0d91c76380c24b809b05be420c98c8c09005a4f3c7e187cd0d9220bc43f811107c600943588039031213240e18119102a03dc4f58357135e3c24226411981360364604802d1f86125c01c93cf0f9a0d8c17e82df07c605140128e3b070e0efc8448e850d3204641b083670f660aca0c4c05303be46f45dd840e822300940298ed51d92103c96088148137009406c8e3b1c06014c1f1809b1cae4b8c947915309da1ac43e681111d0a0e1c0c4884f105e3c9c7a289e9259a1b249cb41898136395c06c83e302220d4c34c849725c600e4276928f004a38ec70180531c9206f42de890b1e8a3cd496682e10761044606c83e30222051671d82d505ea0b0a088c09b037e0d5c06c849701364b8c8a986b1251e395c71d8e0307c6039435987b302223dcc37680250d3e1b4c1aa8621092612a496a8f4a822300142bb8039004a0b0c16580e9853606f2072c36d1cae0f8c92581ad05fa0d54164869f242d026e04d80d9092e3ad4012409b804a057c06c8497006e079471d8e0300f6014c1f189251256272c488809b06ae0d3c1258023005a4a6c16482c705e20b2c05280ad023e14fc07281951dc9039634681110189026e17689e7125624443848925139600940af80d9092e00dc0f28e3b1c0601ec029809b01ca19fc346868703120514283853f01d21ae496c84cd03c61e4c8698e4881cb0bb44f3892b124a1e740ca867d0d1e039204dc0d9092e38ec7018025006e01ec492842b0cfe0bb44f3892b12221c240af81e500a60514283853f01d21ae404d81e383c61d1204dc92508561a1c34689cb0f263abc724857f21a6026a074c03703ca03a4058884b1c921d1c0f1c2cb04610516348867f01cb183423e87f081b338ec00e80d71c9203640728559176e12347ad9149257a0b2c42592e306be079401b8145004a015c0af817f124a24a47be89630842280422c845d032505160728bb7003a39242ac9149257a4b8c01b81e501ae0d7c18b816111fd03960f4898505da25ec79a89e901b2007472480d703c60bc4126802504160ca407290f11e960c6409f81bd06461ee2072c1e912f63cd40f182f1049a035c06c89e9004a082c194898505da007472482a10ac202148a485f50d360a4c0a280e520010a86126802503d225ec79a81e305e2035c06c89e904160ca402b898505da0c8c150432981b2009402b801d1c92028c91392e511d509360f4897b1e0e3df47a280d9003a392418b8e31075a093499793d6862f035c3e7837b081109360f182f103d225ec78380d9003a392406b832d0716219c0518e31060a1af4359824d21e206fc17f84d4849b25ec79a80550651078e0f4897b1e0e3df406c801d1c92035c71d81e3049a3f242048e3107020eb499781b483c7035c06c81e912f627a4012820b06c6276401c8985122a007472483c91e96078c18c420b90fa00343e680aa83c727641b181e3004a085425e801d1c9238ec16a90f1062e0b0c12288ef16ca0fb4432820a8793035c0f4898505da27640128363037a0c8e0af81e508890c6601280571efa3d1427083c106321b342488621057d0c66012800d251611bc7b143179c9243c426f832300f604840f193c10be907a618b81e9003a0f24204928b001a39247a583f50ac227642fa831909c205221fac01d1c9207a40068f4b062e035c06c83c908124a2c35880390a0a141c29f83ff0646094a1e4ce4906190c5e0f480d70d62036400e8e49007629141d68507109638c429f83ff062e00941e68bb8862f0074724800d1e960c8c06b83ad1c6238ec14989251e0e11c473281ed03e6037c3a2807707920b6c0c6429382be00ec049844503ca05220f4c0d70d62036400e87cd0d9a07a4012838f0c42015c149803b02be141c29f92510aee1f9c6628991110a24ec197429381b207a401280570c420e3c143c6cd057e065e4c8893b032d07a606b86b1003a392411e840905be028c718803903d108f61c580d70f9a1ac401d830506ba141c1498f070a7e47fa0f4cdb70e8d05c6310844881cb0a1c03540d981ae05c435884ed196a007472480d910ce0b7c0518e310d2a1a6401c807b0e8e14fc07292210a0e26149af91c081cb0b7c00e8e491c621d1c29f8171014600e406b86b1196a141c4c2891503fa41d206cc17101ae08f43e680d9004a10241ad838b007623da06cc17101ae08f43e68cb50436) (ReplayFast.packedGroup 6 0x255c384903d176e033c01a83a6819f07740f282f68173007404a806f0302060c0128e09001a011471d8381059202e4067883f11d1033e1f888e10c7619142d0811c817301bc7048e3b058a0b6c012838106b6276400e8095051e43c40068045019e037405c86b30da21bb206ec12709c20ab41e2815b16022b9c3a88b06819f00743d88f410173060411184dd275a044a04ac06f02d63dd400e83a880df0034022806f004a060c04a819b01721b547ba801d2722050412e83f1021102e64ec800d0172007406f83af047102e60c1814d00890256022806f012a02e417980e28173060c2bd84ef004a075c52f949f1232383c3074095808a01bc0c1857b004a075c7ba801d0f420ea41788a5f293e246c5db895510ce033c183406f9c7601bc36a80b50f9e058c05c807b019a3dcc75e91990aee02542788bb70d521f643ed80dd01b20d6c16f908281bb256406e8599237e007ca0840dd80f609dc23585b681b30ce4067c38701bd033602281230daa003471d801d0f424e441d485770bda267c48d8bb712aa11c443340b993b20f54180849e816b1b5400680451c763994218918b204e02d400e821b0a2e4e441d48577231202e4505819b1ade021481d833f256e2f8c51b835f1c0e4dd425a82a480df01142be806f0116048c05c84030db6169401882f302e6246c49089d71f0600141af81e5006e51ba018ce6507c64a3c1d0824b06aa00c40168c08817339940eb85430d6200e405a85031f8a25ec1d08f451db2409a045c0b91cca01142be81d713b235bc042849723da1aec10d86b1016a022c07a86db1236409c4bf83a51c7e13fc9208308817301142be81d700f6125c8f686bb0436026c3659369008611e204dce65013502d6295809b8db607ca037c0450afa075c71d806f000601e403d8ebb058e0b1435d809b09460c5204dc6b10d9645d2037c0450afa075c71d806f23da0c740b1821b071203d4752842e80df01142be809500de026c16f40b184220e1c25c409b86b62edc091857d001a026c8df9497003e4f14251860f0a1a39c466881750e721cfc5838aff2956430204dc16304ee075c277809b12ae26343ce80370351026e2d291bb016d01be022857d04ee075c0378a5f1236246478e809b288a06a204dce3b237e009c73b84a3283a037a037c04502c61f3c71d82f1263239dc161835b07960cec4ab8959131a1fdc8df806f03510256022812302c609dc0eb84ed0a86495401c935f121e3d0c0c780a905e251fc8df40459c76036404d80b5008a0b7c902834b2836302484180272632025405c81d70162495448d91bf0afe484205cc0b51c76036402282df21060334358941b007248141a580b909da026c364887f105e02c4029935f022a0e344fa80f8816306d404ac0b51c76036402282df2106033435892052632506c01c834b0172026c0b080950162060c1ae882f106238f2066c6b910da23f40608748816338ec06c8045240a0b7c8419319016a506c01c834b07a613b404d827700a64f5448c840f099202c49b6835706ba21b422640b181b2026c05a80451c7648141a5941b05be420c6048027263246fc04ac161007213b413b80550afe0b3c0ca8f431236249408f812101ea13249f34045817202d4276809b04ee036471d809502c200ec1ac804503ca0334757918d090e044402a807b26da0b3c0588195121e1ae449285bd0879033602280950172026c06c80cd037232d4904813307960fac09f80cf093600348318591047619a2067c0d924120fac6fa81330372382471d85fd265608d40c0859102263ba49b740cd812a011404d80b502c209dc03d80cd00aa0654492851a819b011404a809b05d2036405b8589099a011403d809503ca02d401d809b02c202e413b8e3b13762444a3881d7282e21fc34a80cf0f26030409a876101ba033405283eb059608bc3a48a211585033e03d816104ee51c4a0b869500a6244401d82a8819b01ec17880dd250e0b0a022c09501b215844ec819b1ade02141ea82fd05ea0fa407b87b3026a033c066803d008a0acc0a88209038905466b7856101b20f5407b8135019e025405c80b5013607e41dc884f053104d677480b681ef03640cd83eb1ade158404a80b9016a026c71d83270e8e51040a4884b053221aa04ac0b901b238ec07b8561033635bc042804307d63fb406681ff012a510207bc1b501ee01ec05a8039013618441ad84ed01b24db415740f78c2202e4427809b06b61f3c06c834324120f2c0da816306763c1c0ae40b99c76036405c8135240a026c07b861106b61f3c90483cb21be32d472480b502a217d40e8873f02c60eb419d895327ad03de06c80b9026a48241e58e3b240a02d401c8e4901360d640f280f7027e193429f835902c205fc492892b1e0e1c248938506827f0d6407e40b99c9203644ec819b203202e47a541358136036409f813506ae135c0c5c2df07a6289209ac13f01b204d416f83d31d4e38c4226818b08a104d60f180b5027e184403d80391c92026c06c81510bea14fc0e581d703d2134409080a7121e495409a41cb816a392409f80d902a217d429f81e30c221ac403d803909da026c9b681af0242072a0f4ce49001a3d2a0f1ce8d027f026c0f1835903ca04fa0f1ce4901b23a9c71888ee827f026c0b0807b016a392413b8e3b01ee04fc3268741088a))) (q (q (ReplayFast.packedGroup 6 0x1ec0488031110a01e4912835f004a0e3c0228e3b01720b240818b0104c22c5205cc1e507da053c5e4948303b102d6018888500f248941af80251c761e4c04a892512523d144e5896327ae133404587611c1a11cc2338fe2812b46f4012408b806200941c78935004901365db801d004a00c4022804d0246086c1d180ed1232243403787930f422214136406f806e38ec43381e5134901360188025071e00dc91381e5126a013404885950b36489c0f2835f21e200940af8037042a24bc0bb86df0da6249478381c503860acc16d83e1009f0fbc1ba404d806200940af8037008a1884366804d27ae489c4c4835f03ca313a026c1230436013a018c045009a01bc0eb8095016a022c091807b006e02e4012809b02be13bc13384310062169404f8a9d1e8502e604a808b006e01bc03d8045024602d40eb800d01ba02e4058c16104ee00dc03d84ef0b6e0b3c7a1895912360bc47e4830501da0f2c05840b980de025405a808b00f600dc06e835d02c2075c02691bf004e30240f280b902fd03760eb809f08aa13bc25140b982c209dc0cf8924816b011406e801d01f1022e0cd83cb012a01bc02680b901ee009404580b481ef066c1e58d6f012a01340228e3b0f9e0d747e48c5b1e0e2edc71589dd1e221d2205cc6bb0d62026c7e48efb1c79025605c831d00de02540e980f681f315dc2be8ebc81ef02e407140e186ae0d6c0c540b9812a1f3c03781d7008a007404f80b90306058c1c480dd01c2297c48d895506f103861c48163008a38ec2178ea528ed03762bb857d24e502e600e809500de003402280b90336037436a87a12722050412e83f10619037603780cd008902e6022806f017203362d28004817301bc022857b013e075c52f8919121a246c4aa949f176e007404a8e3b019a1e84433822b053d027e00e82f105e60ea204ac06f008a4a3c04d80950af6009410d81d708622ec40d482f31322248449e4095808a01bc04d8025251e086c00e8e6503ae1ac44fb91ed008611e429a406f929e01bc04f809506ba0a4204fce091c7630241ad8e02812b01bc1ab90f1009a011471d801d0172027c0128e65244e395c945809503522094358852b13120a744be92a11ade045407b818d150a391a04fc01d017201143e790e3036a0e240d48163049d01be026804500de027c012931f02ca14ac7d889510c9d027e0378e09008a027c00e80b90352262476880dd244a0d947c240dd808a01bc04f801d017206a44c48ed112fa43c41ef8e651cae4a2c04a86b10a5626f44ec8d6f022a0bfc07b812e812b2edc5d88094813f01bc70480451c7630248978e030f9e027c4ab80cf8e12410a04ac0f905b6421a03ace09181201d4897406f80de038c0378045009a00943e78c5b176e38240068e3b003a02e41da830b012a38c47e788e91c56136c213842303be2e4204ac0450f9e316c0ba80cf199e2e4483986390c861682037d0f1009a00340228e3b00de380c7329227003a02e41da86cb26d2033c06f851704c2333c5c88d97012a1384137409599b6007465e88e91e9611a443287370e6a31fc1068103132501be704804d001a01143e78c5b00de0e1c1c48c09225e0d0c9048df5013e033c1e589591e0e1fdc4af881b082e08a425d8e7a80df011402687cf18b6057c704800d06723c1c4af806f181244bc1a19209019e0f2c20b841f0976212c42788e880df057c3e7833912ae26ec022804d18b600741de80b908f603840ba82ff1ffa32da026c0451c7601bc7048095009a4814912916b0712438c3e78163067a255c38489bb01ba253c1de903d08f503760378e09009a489471d920521c61f3c04a816307120cf44ab898d22d601140d4894e809b01bc026894e813f058c8dd9125067501d690483cb01f9013604a806f008a027c00e83b501721b2c02687cf06b6438c238895b12b214ac3fb80dd0d75013603a82db009a03de1b684b4809b01bc03a82db0d7a027c00e80b90d9601141da9369009a0a0c13080de80eb01d4732806f01ee0bfc04f801d017201148788e57251603e4088852b022a04be15986d103e5045602190f12932526c25e82bc80eb01bc04f801d01721b2c02283b521e2382471d936909e2100c368811500ea0b1a08ac04500de027c00e80b90d960ed49b484030da2033c04a805721e235bc01b80df070e0e54a2881c281ef01bc04f801d017202547048e3b13b20b1416d80e101ee044604a806f008a06a44c4897d27a603e69458e5721e213c42018bb10da21b74a4d82b281ef01bc04a809f008a00741da80b901c238ec70482c9058a0b6c36590f126d213c420186d100eb037c1a4839500ea526a070c9d9008a11c473789590fee037675a860e817305ac1d4409f812a01bc00680451c7644bc70183432412437c6fa87cf02c60d6c1e5833b12ae3c1c4c6895f027e06a48c683a90e6e213c20c88bf11ae371204ac0e3008a060c04a8579004a01bc704801d0172037416f8e310122040c04f8161072603844ac852b0fee2edc35d825b0a6d027e048931f06fe14ac097854318ce2cc404f812703ea2eb2070c01d1c620094022839312ae1c244ce903d176e219c7e787930a7e38ac07085da81bb060c04a806f01ee009402286cb1c12037498f86b10a5606bc25e845714b6378207bc06f004a060c04a90f11c1216b406ec0450726) (ReplayFast.packedGroup 6 0xfc02680750716404c01f803100ea0e2c039895713761c240278bb7009201148b5821f00a101d601f804d06ba012403a4073809a0124704803f1f920e4c892404f807e01341ae80370092382402286b10a8601d42838fcb07250126024804d809a06d2024c0b9008a048c024803f009e15ec058814d1d71013e05c804d009238ec74d91c10d2a022c1c3807305be302470083d31c623a9c7e78451005a013c2b188fb040e0892039c031010e022c406804d23821a5401f80490172038403d8045024605d408c806f0f6e011409184350a7e150c0398b028117013404391c10d2a417c01880490172022c01f80e100f60114091830512ae256478389bb12221fdc4ee806f0f26034428d825e81a315f43e687610ebe202433c87ee817301ec0228123009a012401f827700620e2c0da803702c20c144ab8959137624442db905f238215f417988850d2a1d843c9806e810f0134018812b008a00c401f804d010e012405c88971d72038409181b5036e055c022857d168e2bf42d38175011e3022043c03f00920114018804d0172038409180d1070e021c067905f0afa06d40db8157168e2bf40ba8c090eb24d12043c03f00920114018804d017203844c48927036a00dc0b080868163015405840d1807e01240228031009a02e407093f312b21fdc0f340cf80aa15ec28e40b98f9a0e2c05c881d10fa2214084905f20ca0c1c2bd925d12ad02e64f889eb0e123b441829042811738ec36386c90f420372026c0450062013401f8049017203845c189570e122474029838d0746297c178808b00ed02e602680450746013410d8045006200fc0298123071a38ec4cf830f245d013601f8031071a01344ab8709131a26ec9eb8051007e011471d92050117404c8214051807e00c40228e29099a221449786952086404c135404d9c12058c71d944d0785012601f8031008a00744178049023e048c0938df521b204ec03181810aee4e52024c031105e007401f87cd009201dc1ad804d071a058c5c18f071fa227744fa920d0cee19f435880510492183c43f8621006e38a403d936c809b00fc00e804900ee0d6c018882f0f9a011402692090796022c783833b1f924c7c2a180130825022e00e8343109e0d6c4af89dd083e48340f286b1263d013600e804900ee213c01f8031105e0114026905f09de0154144808b006e07940c3408ba676183a026c84f105e15f4364887f0f3201348ac88da80ef38ec16f931680a320547ce8338809b280c50389cb1f8e51cc3ad4049806220bc00e803f0f9a01141788df51ee615f4364887f01a2273c4ea89b912523afc40a8a5f01e20e1c1c68051042223ec01681650a36302201fc031008a38ec012808b1c06048c03d8053017200fc1788f730afa21fc0778f1901a100fe026808b019e012471d83e3028a00fc01880b9105e380c022812306c60b0c42784f900ee2d7c39f8b40819f00c405c882f019e022c1f18145008a38ec7018123056205545ac8799141502e6067808b004a38ec701807b008a048c01880d30171037675c88b081a71acc02280d3029a1b4c37640b9809a022c05c40d39c763ae47b9924521821e247ac857704261b1c0b840cf819e022c1f18145008a38ec7018123009a00c441780d305621acc374879f02aa001443f8a1d16c21aa433187df045d034e018882f01160f8c0a280451c76380c09187c71ee60d8c161884f0e721cdc6cd826316bd033e045804d0f6202e60df804987c6051472b8e3b01ca3a1406981ac807f0f8c72b803f00924862045c04d1cae0094018801d011643c405c87b10f42033c310892f25ae1b7c01f804903820aca05cc08b0062009402680450172033c14b93d7131225f482140cf8062009402687cd008a102c06789f0817343c4704801d1cae00940228e3b0c4238a449784f300c64b5c34a869f0dbe1b4c01f80491762393c7a482b307de0f044778f4b10ca053c11986370cce15b408e82b50e89022e012804d008a048c045857d016a05ca045c0250436014c03d80450246007402687a1011602d648d897f2085022e075861301d9013601b8025008a38ec0268e0307c6048c03d804f176e022c0f2942f086a029429f82cb058e0084286408b809a38ec70183e3009e2edc012805300f60114091815f006e0b7c604836321060084178857d01de246c48c8929121a4f1467f80a709920774219817c809f00dc01887cd008a1ac42a181cf0a0e07740ef81e50e12132416f89e308a210cc8e7404d806e0094022804d0d62150c283897b130a3cd41768323244a0d8c913807905e2048c0a9404d8062009401b80451c760134005805300ae382491381e5012238a42bb859b0b2a221404a89251256272c7838911009e0f8416482cb05e2029405685cd0ec1013600e802502be00dc018804d00f201ec912835f03ca022c3d08297021a4f5a045c04d00f248940f2835f00f600c4012838f02be00dc3e68045110a02d404885770116084410a80b9023e03dc7d1892f00c605dc36f8113124a48fc17889cb01ba1d8207bc11f042202442bb8885071e102c66289f100c626ec08982f105fe1d8491f80dd8ba6175467740b9804a0854018888500f248941af807b003a011471d80910172037416282c905b6053c71c838519ae173c66340dd81220e3c17f8103247e2c342e78b128173)) (q (ReplayFast.packedGroup 6 0x15dc0128453281201c405b857722a22754489827b1572080a05cc025006e079416680b100de3e544f1891122fe06da058c02502c201ec55c81eb036d029e36480250fa601c44e58f071e6a1d9419c887d070e4d14108904b044901ce0398024814b008404693dc81171b54006847480e705840be4071804a06ec00081b501160e2c1828957137601c482f800f01fe32d2038c071036a00940dd808b07160c1478389dd00de3e540004071836a00940dd808b07160c144ab801d00e20d7478389dd00de09dc09584ef0d2601cc05280010de224741b9857b0285029600086f10dde01bc74f80c30fe235c481f884b0e1a1c1c4778423189101ce000802500e206ec0378277036a022c1c5830512ae04ac27786930de225640b08073006e02540b58531004a09dc0b081bb07160c144ac8037012a06044ab8911000209642089118811700940dd81b506ba037c1c3830512b21fdc043808a812b01ec2db408b8342069c0f39010810f06ec06f8387060a25643fb835d02c2428203bc35b066d01d601c8549261901ce0da80851c1200dc01281bb06ba058403881b7042e04840ef8177124a249c783894506720cec22c825680c3376444280b6809f003c000404d8e3e1e4c3c4878b10fa3ae42bb879b08721212018cf35006200dc024c049000900c603d80530062057c002815f1e6a01262bb803f876206f2018cb970e4a1a2c34688f0805f1b34a2289f8801707740f283d1089d000603a803100160004308402b8cd606f2005c03f225d0006018804500ea00047b9800b231a0c443ea86d50235002e03a80011ee601dc0f28e3b0016380c8ee816106b21f4c629400b80ea00047b98077006201140398e3b00160b0c164804f005e242c4878f451252146c01287d725b2188467880ce801701d40008f7300ee079401b83cb07c605841ac87d307b5000601880751c7600047019205241205841ac83cb00160c443e9833b12b21fdc28d400b806201149e180450af201d400092090796437c16d8e3b240a43c46fa8e0300620464005811f024e08a486c802b0302018402c91571c860e64a2b400b808a15e43658075000238ec90281e51c060d640b08343006e0294005810d0a3100060228075029a0114091807b006e00c400089d51226013c0268049014e150c306404d80022754489804500f63cdc02640758062035a039c0310d7101c63e781ba80df1ab4018405183761f5a027c03f006e01ec022812305964312026c0310c19012601880d703ba07941e984c910da1142000c0310c2238ec000825f008a00fc03d8123006e0794024890f086a02941658d6d09f10126000825f007e079401b892901f60252000c0450afa00c401f807b02461ae471d80490f261e64433885f0e861934165853f000224a4026806f12163cd407780530a360092000c07b121e246c000404d80621842000c0ef000202a2024c03106221b24022857d0ec21d7c43e887f0d121a2c346804912522554018803f01ae011405b8611009a00940b0851b18120f4c0c58ea70eb24efc259404d82be014c16740498062217c01f807b008a048c487891b01de00040298049036a00fc03d8045024600c435c8e3b03ca10d4052853f05961d22024c03110be00fc03d80450246035c35c82df07a63a9c7e7908f08a100fe01880d7008a27641ea82f10afa012402789cf007e0c443648437009a1d7a027c03101ae0f5402289551e3a013c9e18e2c809f066c1e58e3b0062035ca0d849706221f4c5ba839709d50136018804501ae0f542be89d903360f2c17884970d1200fc188804f008613ac029838d02c6013419e404f8d1219e4018813d1c5614fc06b8e3b2836125c5ba803b261d012601880d707aa35bc35c80451c761e4c3cc8f20807f011401880d7029a0f52018c049037a00fc4ec804f00a20c041ea88b90092066c1e582f100620114092821700e20dfc25e807301e615ec275838f048a2b2c56683c1076d01ce48d891d1e3a25c491581fb090101c601f804f00a2101c1ea88b90092066c1e589d905e200c43e6804502b201c410780f31236255478e83b3245643ea028c03f0062011471d86b100e615f4028801d086e20bc24b941b139e3f1c9064073809200fc0cd83cb13b20bc401887cd008a44bc442807309d61f147f082ea80e722142958f2f036901460228049019a01142be8049007e066c1e589d905e200c471d84eb00a601444429477071e3e9a028c049007e13ac029804313b20bc401887cd008a125c07091db009b06f44ab8213123a24f2024c03f03360f2c6b780451c76012424b941b02c20d747e4817512ae256438487f70d761ac401d8a450a0e11145dc85c3082a311a024c03f033600c4022801d0092009402688b90f4201440e486b10076291428385af0b8a170c1be8da080a30e3c0af926f12f5013671d803f009240ec1af8031004a0e3c0af80851ade066c4ec87cd008a221402786b1009a25ec4c2870912d60bb44f18efd20661112027c03f0d750136358803b207a291428385c307ee053c6838cd7050a042a024c01d007e27641788085006238ec21689570e1226ec02487930f421b24442804d04021d8471b8a450d750126018803f1c7610b44ab870900910136022803f006238ec216895713761c244ec82f10afa22143b08793009308f435d403f8062) (ReplayFast.packedGroup 6 0x8ca0a80230162002c51580010d5e01e400a80b70b12160c01e807d802200ec2838c43012500f605b8577000245440058a2b09da1abc37880f30fae031c26880d10abe03047a588ef11161ff47a883aa804700440058a2b09da000435786f101e61f5c058807d00fe01e400a80b70b12160c029853f01ee03844e789cd1e0627043c381490bea468c01184d10f761ef401e871f109623a444580e30022057c07c40238022057c92d802301f30efc0cc40e1816e1624058801500f201fc03e80f70a7e002c51584ed00021abc37880f307c6031449b8933138a249c07040f7802200040058a2b0a8e14fc27686af0de203cc1f186c90c3e187406889cf1e0626043e8880f100a26843158527134e257433783cf1a490346008800b145613b400086af0de203cc05b85770d9200ec02991510c12034410981e1012624d4492880f088d03461f187d701a103ce0088359177902c605b85890b06000437886c9001628ac357803b09da02c406693e3019e0396380941a819f05bc83140cd802209dc3e9935f062502c605b85890b06002c51580010d5e00ec06780b1282a0044058815f001628ac01d80d5018e1e1c0f08930818f02dc2bb800122a2002c04283e30fae1bc4364814909a203342af80c11e9621f444587651ea20bc41aa82c10956031c13a40cd816e15dc000915107c61bc40058a2b0d5e03142fa91a3126e1eec3de89c5007a1c82058c01102be002c51584ed0076000406a87d70de21b2435780530a7e02c44e789cd1e0626e447c89c10f0e1a440a485f52346033426887bb0f7a00f438f884b11d221f4445881d077e038e16e81f91ea100f604283e30fae0b2c8a382c1004600f417e80d39cc60d4a066c0110d9221fc92d881d00460efa058c0110a7e002c0af8a2b0076000404280d507c602dc2bb86c922a202c406289371266271449380cd03c205e2062c011016e15dc00091510de21b24005805302be1e1c0a484d1018a468c178875b10fa4d22067c00b1456000405b85890aee1abc06980cf10a2445c8a840cf8022002c51580d507c61f5c00086af007613b4029815f0c12141c4bd89851efa3cd447882ed019e05e40be84d107fa101452a40d3802214fc0058a2b01aa02dc2c4803b02be034c49283e302f205f404981dd069e052416e40e18022021429f80b70aee1b24515803b22a202c404980cc81ab004401d88f481a700440058085016e15dc00086f10d9228ac35784ed02be272c7be8f35044245443eb83e30c12033c068c149038603142fa82f10f761ef4160946505b206b41aa40cf8022014c1098ded01ea0efc1789464819b02dc2bb86f10d5e052426891a305c61d6c425910c81631bc41658717220e0b02005c011006e01ec0008ab9001613bc05880ad004a10ac4bd80c98b821832012c277004902b6008807b006e014c0f282cd019a02b474883908163004400586cd0c42000455c807b00a615fc28e8cd11e3a02c44e780c88017000455c800b0dae162c7898027269e0336008807b006e079416680ad121624544e48f730062214493a400b8022000455c807b00a602dc2bb8cd101620f4c26480c9139e27544e6891313821834008803724aa05b41b5800b28261132064c6f10d9245440d240b180221bc455c803702be079416680ad121624544e58b971392454439287211096422a053ce5f1e724f5a052c40b239901c60f28e4a804b4f8c016929c802301c407181b5014e004403880a5010200943e9915b1cce00040588ced0c1902c60538181014a00440388081022e000426791e9004a1f4c13e859d0aee09dc145852b12f63cac7838aa30209029e05881b5014e032406681b7024a004482f807124b202948fa935303550336052807104c903260538011004a05840528001039a1832053c01120ca417c0128161014a000403882770d5e029c92c926301064c6a053c03b002200940b087d3014a0d6455189590fee06dc0f0817e814b06d403880e3004a004403880a7014a1f4c0db812727f600940b080a7014a0004008835903ca477402f9169067502960088071014a029e0da801120ca029c82f84ef004a09dc0b082cf121e06dc05cc03700f6048410e40a780020b34008807100e5029611a81810b26510a039c2cb2105015601c90f4802301c407181b50002003c008818100e208d402a808100e5015601287d30002003c3788055002209dc052835d0d5a2a7c49289dd26ae03540bd40a58c1a00943e980010de2015413b86af153e09a2039cdf1206901560278cb50023013c0da801100e202dc2bb802504ee01cc27786cb00aa000437880b10fa602948f4931b153e0c4c4c087f7131e27747e889cf0a3a029c419875f01921e4c408830507f102c603880e2814f00947ca831b036d01ce0c18e9b09e60044039804726423cc2039c0110002029437886c9004a1f4c038827700760954495807306ae0d647538d7107a611341ae8862814b1b2403880b70aee00942298a2b06ba09ea008c1b5009e00dc012816100e209dc00884ef0d96025407187d300021bc448086ad01610046012800101620d74012827703061f4c3648071016e15dc00086f1019a02c403a91c10d2a02e4941869d0b12160c0b080a50022029c492803706620092052c5fb014901d635684ed00e902c683f80b0819b060c3648071016e)))) (q (q (q (ReplayFast.packedGroup 6 0x12c13a400380220024000800b001e1bfc03d91e9002e000c003838f00a6006c3e68073126626bc153806d2399006e008800102be01fc306400b8022002403d800704360074029815f001618843668eab126e24cc7be898d1da2250c28e85770afe036c6ec86ff07ca05245e0903a80174aac008800b0f9a0024000807b23d2005c00a8007071e1b2417986f1009a1a4c4e7893705ce47ec293857702921072005c01109e60024000807b000e086c1c7801d02be06ec0288071126e3c0c4dd891d138a25bc005858b1d3e2dbc36b84070dfe415c00d92c30052017435a83cb01a5002e008801d23d2086c1c7888505e61bc417391fb09121e4c1a88577097623bc29f85f3083612f40a440098022002403087cd005e0004003838f00160da403989370e1224748f2822d02a501ce0088007071e04e2005d1e906be214c92780728013004403087cd005e0004003838f02be002c4ee80c300121884755893312763b444fa8305014901860088001000e0e3c0af860d0076018403fc071126e1c248be40719f020042030c011005e1834003801d00a6057c00486210d9a3aac49b893b131a2474a3889f50a3a1a4420580ab0aee3a7c43e80610f1a0bc4230402f80220004003801d02be01c40058009124a25ec01786211d561f34033893b13ea394c205820b048601e674f84db1e9501c600880370002001c10d838f00a6048c00785450dfe01c4485802f015201cc49b8933123a3b44075830505e218a2039c139002101c600880531e6a0e8c07640098022001c10d801d00a6057c004832f0b161b5c74f89370be63c3c48e92b08013004400080070436014c17986f1009a246c4e78008809b0044003838f02be0d02017c01d03760082005c0110002001c0af8f7d00160cba010cab9121625ec01084010b821afa010c03700e1002e00886f105e6086c02989cb1e6a00268fd82e701d615dc08f841c800f001c0048001001e002c03c925925364a740498f730dfe0f2c1ac919b0dae0b144ab8f07059627144af8031001e47a40108e51005e1c9a018c00f0dfe1e4c3cd80dc805f212c4288eb9017623a2012c01106ba12dc8ed400b800e0024000800b00430044007815f0041002e0038001001e00247738ff907a603543064009800e0094004800100221514091807b00a63dcc005890b122a3cd44e4802d269e420c1e980270596083c0188cd101da21342648211210900b600889151392242c42982cd0061009600380010a8a0024091807b0016242c30680110a8a01ec029815f0ade0654346802514f22a242e78476801700dc05480af00e5002602780078022057c0058007001200860008ee71ff207341e9400980220024366800700161f34000806f1ee6020c9a79083005a0084165802f26722134417807f011a1a347dc86950d32499402683bf10fa43ca046c0110d9a188403d80370f9a057c215809513ba27cc3f58819070e422203fc01100ce15244bd897f138600c2017c0110106001c84182d105ae0b2c9a78021005a0f4c7b9800100121b3431084ef00f6002c0298577072200bc4c4898d0d1a09dc4be890d135e27c403380b900fe13240e18eb9017a06b425840838022000400484ef00f600dc003800b00a60d7c056846d0a7e152494e83e3005a008428686990d860d4c1f983548013001c36b858b1e26009c004934e80ff004435687cd109a20bc7dc82490d3244ea026c0110d5a1f344e18f7324ea2134417804d0d2e3ee201ac011006e057c27687b500cd002600386d70b163c4c013801100160d7c03d8037000e000499c929d10a621ec0ba8a5326d9001e008800b00a61b2400486210afe14744c8893b0f0e00d4003807e806b004400486210d92014c2bf851d132224ec3c38989001601eca22800100ea001c2688aa7098a298a004c011000e00240418833001602dc2bb86c90f9a014c037941b1ae21a5c985803509da01fc109808d1d4e460c4928f350262111a046c06f00021f34426882f22a242dc3f4407f8022506c34b930b09da1a8c6b88e5500de020c0a481f7099210cc13a84c7177a129c9f74009802200dc05b857702be00240ef83b127fa246a004c00b016e15dc00080750f9a1b242c180070012162403f80a10bf6181c04640a18fbe1c041eb408d8c923d4404681da80ff004400580b70aee000403a87cd06ba476c4ac87f7002200dca244075802201ec36487cd00a620bc8a8887f139e27544e689b91d7e27044098815200608fc0c880a101d9002600880010de215dc03a8549017e334400486530ae500267538a89098a2972003c00b06be1b243e6800100de1bc406189dd13ca1fdc01e8009000e111a01ed4490021008e0f2803706be000403786f110a60b34011892b02f5008e48889c525ee08c2005c01100a6057c0058a2b09da00ec0118621007a01fc0129259136224cc3c3814903ee132478b827480ff00f4011800b00fe024e00886cd0c42014c773919b12ae25644c68ec70a3a039c967407f807a002c51580d51dcd00f600880010de2002c51586af0046188436680530afe14744c7931b1e3a273c4c8893b0f0e0f8c8a880b7018a0304155812c80474aac000800b145602dc2bb85830b12008c1e98d7101ca00f406793e2807b004437886c90d5e13b45de845306ae218c3ee40238002002c51586af0076) (ReplayFast.packedGroup 6 0x1c9c0e989bf23ba513a018c00300161bfc7b991991d7a46345d886d51eae3a7c2c2858f0a1a21ec3018699093100b600a8610804709dc00a802d0f9e000403780310b6626fc0114031800600440e9894e805b005400082cd0de22ae430c86af0052501c00d40298576270a00dc00b0e4a1c8442591a4802b000c0008015064a006c00c40218006037a00dc03700225124a338f92802b000c00a80198742037a00bc00307c6092a00ac0010a36004e49587090191003600186db0705002e00680038022000c00580570c421b3415f89911276004c00a801700320dcc99791cc8033004400b80150006002c02b86210d9a0afc78e89cf131a27c400086f1110a102c1b787cd038d005e0098015230e004400a80130006002c02b86210d9a0afc4c484ef00021bc40168edd04ee17fa00ac0110006002c02b86210d9a0afc00a838f032d005600880130006002c02b86210d9a0afc4c48ed1002a00643e68ee702c60e3400b401980220054001832b22a6004400980030016015c31086cd057e262476881630fa6005e849833c802b004400180130086002c02b86210d9a0afc4c489c1131e000400786f1002a37c400b86ad10a6188c98d879302d2499c2fa40158022000437880130006002c02b86210d9a0afc4c8893b124226244c784ef0afe005c3568edd26363fec00c80151cae0f8c07a819d05e20e1c0d940178022000437880030016015c31086cd057e263c30c91530d5e4c6a009c0110006002c02b86210d9a0afc4c48ed1002e3b2400d80210026071c3e693b302c609ca010c01b002e4fec00880030016015c31086cd057e006c7b980171d9226344f8802907a23bbc010869f0d461f2c40c881d269e20bc43e808f1d4e03743c88e9f092a168a014c0110006002c02b86210d9a0afc00d8f73002e264449d93b9259e0f4c43e82110426433200dc011002e000c00580570c421b3415f89891da2263c00086f1003600a401686ad26360f0c3518eee805b004400086f10006002c02b86210d9a0afc4c78eed046e4c6a014c0110006002c02b86210d9a0afc4c889210afe00fa00bc017003700441c780030016015c3108286802f004c00d92910022000c00580570c421b3415f89891da2058c1c680168037004400080030016015c31086cd057e26244e0801b0042008e128860e8043000c8a9401b8022000437880030016015c31086cd057e26244c7827726363ed411b40138022002c366800300ae188415f899112420122005c00b1c52008c01080130016000c1bf840716de01740ac801a80270044009821b0002000c01181230a8a006c0ab824515a215bc30740218022004c1c7800b0006008c01080291cae006c0088125048a12f410d84f3080e3f7402e8159159a4e8c565402980220084000800b00060ae2010c0010042008c00181230a8a00b4746805e8027002c0098e28802f1f4c13940138016004c7738003000a005c00180130046183c0018ee10002010c0058b6f004e01742d880cb0036052c0ac40178042008c001801300161b5c0008f73010a1bfc01882c50596434400b40238016000ca4340138006002c002858b0042004c307401780220004356885306b61c9c7d78b828027000435685450246004c03d805480270b2c16690828017004400080030d92003c011800b110a004c03187c50b1a3fbc13f40138016000c23280010de21b2400191fb0052273400a80171dba1842005c0010026002a017c2110ac9004e00880030002003c01180050aee183c7fd91e9004200bc0de80391cae1f34276805300861bc436484f31e620f8c02e851f00d2013417882f50bfe004c0258051123603d400a93ff1c6901460088f03130200640ce404b8022000c72b8387077e3a1434c80b32495004e00887cd0006183c276800123d23fec002857700a61bc436488530096014407a8013002a095449b8f8e80a300443e680010de21b2448d8f03130200647c7404d810a0b2416086970d460b4c0598f488097000c72b87cd000a15dc00086f10d920e1c4088e8503660d5c178922d216e1d9201cc011005e1f3427680010de21b24001827702c60e345de825506b6255c7708ea71ae24252017c7cd0d920004001915108a621fc41789cf1cae26e47e383e3102a0dc496340238002003c65a8023000601ec232802980220bcc10d805300024dac8fd40238002003c65a80030c1e00043788021000600142bb807500460f4c753800f0b12160c356807b0d9213b42a48039019a488472d80a10fc207bc22581bd0596048402a40238006183c0088001059a000c0028577007203a2010c0030c21006e00181bc800f10340de40038022000c0af80070002029c005c1d5196900264c58010800f004400380030002003c71493d713123b4437f83c2800f004400180910aee14c465a93d71e3a273c00380010c42015c4c8893b22da4544378898f23d24c6c0088df1010232d49eb89891da237d41e1816907c6044c865869d0d2e0b641698059036602cc0d640078022000c65a862100ae4f5c4c8893b22da3c744e789891da23d142778531012215dc713800107861bc48a886970d46001c00a8edd001245542004009802200dc4938184800f004465a84ef00ae00046fa83bb006e249c486897d0a62128411383e3004205a4865835300ce008c1ab834d0886)) (q (ReplayFast.packedGroup 6 0x23aa00cc011002e00540af839c802f004c0018015003a06ec0f68400802b004c00a801700321aec0079186802f004c0018017064a005400680190d764c2c99091e9063e1a5434b8699279e3bcc13b87f113ba3c1c2d99191060900660098003002e0004356831f0032000c008803700f6005c192800d09de1f3c9af8462802f183400ac00300260054006918728361a743518703016e46242d5401580220054029807b0002004c0018325007600d418f85490d223eca00ac0150026000c0d1941a802b0054009836b002d0036001809b0946004c0018011237e009c0068053004a007c01e86bb001e4d3a012c0130696003c92c401f807600c2006c003007a46fc00f809b08b600340128ee4801b000c0088013001a026c3e7835d00a600ec358803100660d2a01ec0390026000c8df8027007a013c9a7403d80060044009803700f646fc00f809b001a1f3c1ae805300623b943568033863e00440af88310fe100c60088003013609dc006835d02be51c47bc40298d2e40ea012c01300220e7c0078264802b004401b800104ee057c00884ed00a601ec14040138062000c00a801d0026399403283a50a2e00a4000802509e21b5437f91651c1205ac8d6948f058a0d243618eff05de016480840318022000400a8471006206ea014c003002a004c00e8033250900960058003002200f4012894f005214ac000854100261b5400a801d22ca38941da859f007e016c0de83ed0ade08541208c06807f000c0088025129e00a429580010a82004c00a91dd1e4a11c40dd835b0f9e255c429895b138a388a01ec011000600944a780290a56005400e801307ba4a12014c0030026022c012c003002200043578013002a086c0128029007a27dc15c805a807b002c0018015003a004c74f8f4b004a1b5437f878905f200cc94582528067004413880148053000c00680330135009600180150002004c00e802506be00f494240258006005400e9055002700943078029007e00940df80130006399406f83a503e607b40d186d100064a2c0218089125a492ca46949528b500a60018011005200fc4a78015004a0a8a01fc011004a004c00a8001005200e404293510072000c0088e6501be07cc0df83a50d4201ac80040398006128c04d4033802200541c4807680531844012c003002600a41af8025010200e42788047013a025c000800f1be24c2c01e89930bea1a5434c86c30d6e0c84813803300b20e5201cc011000600a400a801d00260d7c012894f00761ac400480391be202440a3857700060044378803b0d960a540af80df02fa0e1c492892b13963df43848193040a11fc8d1875e807b004400a8389066d00263658579001100e66f88e490f7100960088003002a007414a802902be004c1798039008e0274000800f0de21ab442980250afe008448d89c303e20d4431140398022000c00a82f3003a0a54014815f00261ac4000800f0de2214c01286cb0afe008448d89c3139e07c43af8eeb0f260d4428783ad025a18e443c40258006026c3e7802480530044001815f002a035c0078013005202442c38591003a0bec00181a30112000c00a801d03761f54304803910aa1ff41bb8f5106a500e6001800b002a06ec06f851707061b740f68705020e070c73140298022002c001801501ae003c00981bb01361b2c14a86f1003a1f54179857f010a008448d896f139e07c43af87931e9617d425d85f3025a462406f81a30dba04a41e584a48043000c78180df070e01c2009c0210c1e000412380128047004402b807b05e6086c21240218022004c0af803706be120c00180230002004c04885770042026c365835f03ca214c37882cd002a258c4e7841f084251d422f87648047000c008802101360a54009835f006e079400a807b05e6086c2bf80f528de246a009c015003a035c16686f10026186435785490052006a009c011002a035c0af81e5006e004c0bc40218022002c00a801d079a11c40dd89571e0e0d6c4e2895f000201bc16686f110a61c7c20c879309763d2a00ac0030022008c00a802100020ae494740238006008494780110002008c00a80210c1e0c0c0de40319e0e27747c940238c22008600880030042057c0008015004607348c540238006008436a83828043000400a800f0042008c51580390079008e0108031004600f6001800b074205a46fa83e304960d342584031800600843ea80310742409c34e8e02806300c40018021002a068c1a240218006000400780150042156c98580970d3200e41d090fe8073000c000800f002a4c2c34c86970d2a28ac3e78f9313ba3c1c8c790a68043000c01080230136086405b4023800600440008853064a1abc378800f002a09dc14c87cf1f2605244ee89e31e0e2a844e291bf23b6007c92d4021800600641ac800d0afe008401c83cb004500e600580030002003c060853f00761abc3788015040a01f44bd90c10f2a4e92010c02100630d6401140218022000c1e5801506b200342bf803b00021bc40078021070e241c0a491a3274a249401e402d800607ca011c011000600ec0b180df070e05f47a98334802b000c00a928f0022000c00a8163004600b41ad87cf00020b343568853231a1e4c01c80310a8a1c9c4df8f0701b100e60018011004600b41ad87cf000246343c988530d5a0b340b180150a92) (ReplayFast.packedGroup 4 0x4c902869d0d4600b2002c011002600140038369043600540068019024a003c23280f0801f0044009800d000e0d94002891b1e063e040b185fe800f004c00291870022004c001800d000a00547fa802500a6003c419857d0c1e001c077879912363cd478e8997238a46fc0138fe90a7e00ac2ee4019801a06f2003c013000a1d2c0068ee11d4e38c44f64005801a0014006801500f615dc05a8011002a00340034015801a005400c8004802b002c00980030022005400e80211d3e0eb47a584290876136c4348857001a014c00285770b1e16148e881671236522c78181b0804300440018013002a00e4006802312360264010401f8006004c9624015801a001400a8019801a005e009837f1ae202142f28332802b000c00682e50c210036009801f0022000c00680170af6005410d801d09de014c03d8037024600c4076891909424a1200bc0130032005c0198029261500ce00580030026004400c8e65002a007410d800d09de057c029807b006e00c40328e9f070e3d2c1d6807109b6110449b824503be287c3ce403180220054006815f0046008448d4017802e004c00fc003003239ac0d1903e802f004c005801f002e005400e800d00ce15244bd89851e6a245401181fd00f1007e00180110016004c01d8015003a027c0518e490312))) (q (q (ReplayFast.packedGroup 3 0x39ac7048e650346037c0f681f3058e143436882d705a201041ca4009800e004415b800e800300140488001009e011400b80050006003c4a786b1003e09dc3e781008003003c002800b001a004c00880070006253c14a86b10076002400a8df100021e4c7a583ad09b610a4220843f087604dc263948a8003003c0028003000e0044009800d0d62253c01d8009012215dc14a8995002a37c404080010de2057c04381a301be43ac1c3875f139e3c0c2f3802f03250056006800f0006001400986b100021bc4033854912f625fc78389c301be006c1c382cb060a068c70491f6801f001c0098005038d003600e8007800a) (ReplayFast.packedGroup 2 0xe6c47440158022000c14a400f80220014000800f02c60a32004c00900160014000859d1c49002600080030da90006000860f009e003c0018005129e13bc4ca8001008a1ab43788009002600340058003000a399404885870b2213c47048e6b07ce068c00a82c90c0e142c0878f51106d005600280130006)) (q (ReplayFast.packedGroup 1 0xc73240058022001c0048015000a058c13c800e80130014008801306ca001a002c013000a00049d9800700220024005800d0002004c00283bd09b6) (ReplayFast.packedGroup 0 0x28003001a000429a4005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530017 : (runProg 6 (evenMask 217) (s530017,get4 s530017 0) p530017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
  have Z1014 := (m.upC 19 1 [17, 3] (by decide))
  have Z1015 := (m.upC 19 1 [17, 51] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h44 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u108 := (R Z5885 u44 44)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have good : Claims4 f s530017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2994 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,Z3881,Z716,Z716⟩,⟨Z1509,(R Z5265 u124 124),Z1509,Z1509⟩,(R u106 Z2170 106)⟩,⟨⟨(R u65 Z221 65),Z3218,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z924 84),(R Z4560 u100 100),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1574,Z5430,Z1574,Z1574⟩,(R u49 Z2495 49)⟩,⟨⟨Z335,Z3325,Z335,Z335⟩,⟨(R u85 Z1168 85),Z4822,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R Z1734 u42 42),Z5630,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3637,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1338,Z5101,Z1338,Z1338⟩,⟨Z1997,(R (R Z5781 u100 100) u112 112),Z1997,Z1997⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3043,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z753,Z4129,Z753,Z753⟩,⟨Z1526,(R (R Z5304 u112 112) u124 124),Z1526,Z1526⟩,Z2209⟩,⟨⟨Z263,Z3256,Z263,Z263⟩,⟨(R u84 Z1013 84),Z4643,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1593,Z5487,Z1593,Z1593⟩,(R u113 Z2513 113)⟩,⟨⟨Z355,Z3390,Z355,Z355⟩,⟨(R u84 Z1221 84),(R Z4849 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1812 u100 100) u107 107),Z5683,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,Z2757⟩,⟨⟨(R u76 Z541 76),Z3733,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1380,(R Z5142 u107 107),Z1380,Z1380⟩,⟨Z2024,(R Z5828 u112 112),Z2024,Z2024⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3143 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z773,Z4237,Z773,Z773⟩,⟨Z1542,Z5326,Z1542,Z1542⟩,(R u109 Z2324 109)⟩,⟨⟨Z290,Z3272,Z290,Z290⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4764,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1616,Z5541,Z1616,Z1616⟩,(R u113 Z2557 113)⟩,⟨⟨Z389,Z3460,Z389,Z389⟩,⟨Z1264,(R Z4873 u124 124),Z1264,Z1264⟩,⟨Z1936,(R Z5727 u112 112),Z1936,Z1936⟩,Z2781⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z3811,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u84 Z1425 84),Z5170,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2040,(R (R Z5866 u112 112) u124 124),Z2040,Z2040⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3196,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z804 76),Z4524,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1558,(R Z5370 u124 124),Z1558,Z1558⟩,(R u45 Z2384 45)⟩,⟨⟨Z309,Z3292,Z309,Z309⟩,⟨(R u85 Z1112 85),Z4790,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1653,Z5600,Z1653,Z1653⟩,Z2626⟩,⟨⟨(R u1 Z414 1),Z3599,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z4902 u124 124),Z1315,Z1315⟩,⟨Z1966,(R Z5751 u124 124),Z1966,Z1966⟩,Z2811⟩,⟨⟨Z683,Z3845,Z683,Z683⟩,⟨(R u85 Z1482 85),Z5221,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2056,Z5883,Z2056,Z2056⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3005,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z720,Z3890,Z720,Z720⟩,⟨Z1514,(R Z5269 u100 100),Z1514,Z1514⟩,(R u108 (R u106 Z2174 106) 108)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3239,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z969 84),(R Z4601 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1578,Z5460,Z1578,Z1578⟩,(R u49 Z2499 49)⟩,⟨⟨Z342,Z3337,Z342,Z342⟩,⟨Z1174,Z4826,Z1174,Z1174⟩,⟨(R u106 Z1755 106),Z5648,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2737⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3644,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨Z2008,(R Z5785 u100 100),Z2008,Z2008⟩,Z2835⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3049 u107 107) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z4173,Z758,Z758⟩,⟨Z1530,Z5309,Z1530,Z1530⟩,(R u45 Z2298 45)⟩,⟨⟨Z270,Z3260,Z270,Z270⟩,⟨(R u84 Z1017 84),Z4713,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1597,(R Z5503 u124 124),Z1597,Z1597⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z375,Z3415,Z375,Z375⟩,⟨Z1232,Z4855,Z1232,Z1232⟩,⟨(R Z1817 u107 107),Z5703,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2762⟩,⟨⟨Z550,Z3759,Z550,Z550⟩,⟨Z1384,Z5146,Z1384,Z1384⟩,⟨Z2028,(R Z5832 u124 124),Z2028,Z2028⟩,Z2872⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3153,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z777,Z4272,Z777,Z777⟩,⟨Z1546,Z5336,Z1546,Z1546⟩,(R u109 Z2328 109)⟩,⟨⟨Z294,Z3276,Z294,Z294⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4770,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1635,Z5557,Z1635,Z1635⟩,(R u49 Z2586 49)⟩,⟨⟨Z394,Z3472,Z394,Z394⟩,⟨Z1273,(R Z4878 u112 112),Z1273,Z1273⟩,⟨Z1943,Z5731,Z1943,Z1943⟩,Z2785⟩,⟨⟨(R u45 Z634 45),Z3817,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5189,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2044,(R Z5870 u124 124),Z2044,Z2044⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3200,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z809 76),Z4539,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1562,(R Z5374 u100 100),Z1562,Z1562⟩,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z320,(R (R Z3313 u112 112) u124 124),Z320,Z320⟩,⟨Z1119,Z4802,Z1119,Z1119⟩,⟨Z1657,Z5606,Z1657,Z1657⟩,(R u84 Z2661 84)⟩,⟨⟨(R u65 Z440 65),Z3604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1320,Z5071,Z1320,Z1320⟩,⟨Z1970,(R (R Z5756 u100 100) u112 112),Z1970,Z1970⟩,Z2816⟩,⟨⟨Z699,Z3850,Z699,Z699⟩,⟨(R u85 Z1487 85),Z5239,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2072,Z5888,Z2072,Z2072⟩,(R Z2967 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3018,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z724,Z4008,Z724,Z724⟩,⟨Z1518,(R Z5280 u112 112),Z1518,Z1518⟩,(R u108 (R u106 Z2178 106) 108)⟩,⟨⟨Z247,Z3244,Z247,Z247⟩,⟨(R u20 Z1000 20),(R Z4625 u107 107),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1583,(R Z5465 u100 100),Z1583,Z1583⟩,(R u49 Z2503 49)⟩,⟨⟨Z346,Z3376,Z346,Z346⟩,⟨(R u20 Z1193 20),Z4830,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1770,(R Z5658 u112 112),Z1770,Z1770⟩,Z2745⟩,⟨⟨Z531,Z3651,Z531,Z531⟩,⟨Z1368,(R Z5112 u124 124),Z1368,Z1368⟩,⟨Z2012,(R Z5807 u112 112),Z2012,Z2012⟩,Z2839⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3073 u44 44),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z762,Z4195,Z762,Z762⟩,⟨Z1534,Z5314,Z1534,Z1534⟩,(R u109 Z2316 109)⟩,⟨⟨Z277,Z3264,Z277,Z277⟩,⟨(R u84 Z1021 84),Z4752,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1601,(R Z5507 u124 124),Z1601,Z1601⟩,(R u49 Z2530 49)⟩,⟨⟨Z380,Z3422,Z380,Z380⟩,⟨Z1242,(R Z4859 u100 100),Z1242,Z1242⟩,⟨(R Z1844 u44 44),(R (R Z5712 u100 100) u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2772⟩,⟨⟨(R u76 Z593 76),Z3763,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5155 u100 100),Z1388,Z1388⟩,⟨Z2032,(R Z5836 u124 124),Z2032,Z2032⟩,Z2877⟩⟩,⟨⟨⟨Z88,Z3173,Z88,Z88⟩,⟨Z791,Z4367,Z791,Z791⟩,⟨Z1550,Z5348,Z1550,Z1550⟩,(R u45 Z2339 45)⟩,⟨⟨Z298,Z3280,Z298,Z298⟩,⟨(R u85 Z1104 85),Z4775,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1642,Z5564,Z1642,Z1642⟩,(R u113 Z2603 113)⟩,⟨⟨Z400,Z3553,Z400,Z400⟩,⟨(R Z1285 u81 81),Z4882,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1956,(R Z5743 u112 112),Z1956,Z1956⟩,Z2796⟩,⟨⟨(R u109 Z654 109),Z3822,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1474,Z5206,Z1474,Z1474⟩,⟨Z2048,Z5874,Z2048,Z2048⟩,(R u49 Z2904 49)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3205,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z817,Z4547,Z817,Z817⟩,⟨Z1566,(R Z5408 u112 112),Z1566,Z1566⟩,(R Z2458 u44 44)⟩,⟨⟨Z324,Z3317,Z324,Z324⟩,⟨Z1129,Z4809,Z1129,Z1129⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z452 65),Z3610,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1324,(R Z5078 u100 100),Z1324,Z1324⟩,⟨Z1974,(R Z5760 u100 100),Z1974,Z1974⟩,Z2820⟩,⟨⟨Z705,Z3855,Z705,Z705⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,(R Z2080 u112 112),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3023,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z735,Z4019,Z735,Z735⟩,⟨Z1522,(R Z5287 u112 112),Z1522,Z1522⟩,(R u106 Z2182 106)⟩,⟨⟨Z256,Z3248,Z256,Z256⟩,⟨(R u84 Z1009 84),Z4635,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1588,(R Z5483 u112 112),Z1588,Z1588⟩,(R u113 Z2508 113)⟩,⟨⟨Z350,Z3384,Z350,Z350⟩,⟨(R u84 Z1214 84),Z4837,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1788,(R Z5663 u100 100),Z1788,Z1788⟩,Z2753⟩,⟨⟨(R Z536 u12 12),Z3690,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1374,Z5127,Z1374,Z1374⟩,⟨Z2020,Z5813,Z2020,Z2020⟩,Z2848⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3134 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z769,Z4217,Z769,Z769⟩,⟨Z1538,Z5319,Z1538,Z1538⟩,(R u109 Z2320 109)⟩,⟨⟨Z286,Z3268,Z286,Z286⟩,⟨(R u85 Z1057 85),(R Z4758 u100 100),(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1605,Z5519,Z1605,Z1605⟩,(R u113 Z2553 113)⟩,⟨⟨Z384,Z3428,Z384,Z384⟩,⟨Z1259,Z4868,Z1259,Z1259⟩,⟨(R u109 Z1911 109),Z5721,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2776⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z3771,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1393,(R Z5162 u124 124),Z1393,Z1393⟩,⟨Z2036,(R (R Z5861 u107 107) u124 124),Z2036,Z2036⟩,Z2882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3189,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z800 u12 12),Z4509,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1554,Z5365,Z1554,Z1554⟩,(R u109 Z2363 109)⟩,⟨⟨Z303,Z3284,Z303,Z303⟩,⟨(R u85 Z1108 85),Z4782,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1647,Z5582,Z1647,Z1647⟩,(R u113 Z2614 113)⟩,⟨⟨Z404,Z3560,Z404,Z404⟩,⟨Z1294,(R Z4898 u124 124),Z1294,Z1294⟩,⟨Z1962,(R Z5747 u124 124),Z1962,Z1962⟩,Z2807⟩,⟨⟨(R u109 Z664 109),Z3829,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u85 Z1478 85),(R Z5217 u112 112),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2052,Z5879,Z2052,Z2052⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨Z194,Z3209,Z194,Z194⟩,⟨(R u84 Z920 84),(R Z4553 u100 100),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1570,Z5414,Z1570,Z1570⟩,(R u49 Z2491 49)⟩,⟨⟨Z331,Z3321,Z331,Z331⟩,⟨(R u85 Z1159 85),Z4815,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3618,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1333,(R Z5085 u124 124),Z1333,Z1333⟩,⟨Z1983,(R Z5766 u100 100),Z1983,Z1983⟩,Z2827⟩,⟨⟨Z712,Z3861,Z712,Z712⟩,⟨Z1503,Z5260,Z1503,Z1503⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2989 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2999,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z717,Z3887,Z717,Z717⟩,⟨Z1511,Z5266,Z1511,Z1511⟩,(R u106 Z2171 106)⟩,⟨⟨(R u65 Z225 65),Z3220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z934 u81 81),(R (R Z4572 u100 100) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1575,(R Z5444 u100 100),Z1575,Z1575⟩,(R u49 Z2496 49)⟩,⟨⟨Z336,Z3326,Z336,Z336⟩,⟨(R u85 Z1169 85),(R Z4823 u124 124),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1735,Z5631,Z1735,Z1735⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u76 Z486 76),Z3639,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1339,Z5102,Z1339,Z1339⟩,⟨Z2004,(R (R Z5782 u100 100) u112 112),Z2004,Z2004⟩,Z2832⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z3046 u107 107) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,Z4148,Z755,Z755⟩,⟨Z1527,(R Z5306 u112 112),Z1527,Z1527⟩,(R Z2210 u44 44)⟩,⟨⟨Z267,Z3257,Z267,Z267⟩,⟨(R u84 Z1014 84),Z4645,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1594,(R Z5499 u112 112),Z1594,Z1594⟩,(R u113 Z2515 113)⟩,⟨⟨Z357,Z3395,Z357,Z357⟩,⟨(R u84 Z1225 84),Z4850,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5698 u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2758⟩,⟨⟨(R u76 Z543 76),Z3739,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1381,(R Z5143 u112 112),Z1381,Z1381⟩,⟨Z2025,(R (R Z5829 u112 112) u124 124),Z2025,Z2025⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3145 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z774,Z4252,Z774,Z774⟩,⟨Z1543,Z5329,Z1543,Z1543⟩,(R u109 Z2325 109)⟩,⟨⟨Z291,Z3273,Z291,Z291⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4767,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1622,(R Z5543 u100 100),Z1622,Z1622⟩,(R u113 Z2558 113)⟩,⟨⟨Z390,Z3469,Z390,Z390⟩,⟨Z1265,Z4874,Z1265,Z1265⟩,⟨Z1937,Z5728,Z1937,Z1937⟩,Z2782⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z3813,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5181 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2041,(R (R Z5867 u112 112) u124 124),Z2041,Z2041⟩,Z2889⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3197,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z805,(R Z4529 u107 107),Z805,Z805⟩,⟨Z1559,Z5371,Z1559,Z1559⟩,(R u109 Z2422 109)⟩,⟨⟨Z310,Z3294,Z310,Z310⟩,⟨Z1116,Z4795,Z1116,Z1116⟩,⟨Z1654,(R Z5602 u107 107),Z1654,Z1654⟩,(R u20 Z2646 20)⟩,⟨⟨(R u1 Z420 1),Z3601,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1317,Z5058,Z1317,Z1317⟩,⟨Z1967,Z5752,Z1967,Z1967⟩,Z2812⟩,⟨⟨Z685,Z3847,Z685,Z685⟩,⟨(R u85 Z1484 85),(R Z5225 u100 100),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2059,Z5884,Z2059,Z2059⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3006,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z721,Z3891,Z721,Z721⟩,⟨Z1515,(R (R Z5272 u100 100) u112 112),Z1515,Z1515⟩,(R u108 (R u106 Z2175 106) 108)⟩,⟨⟨(R u65 Z233 65),Z3241,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z970 84),(R Z4603 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1579,Z5462,Z1579,Z1579⟩,(R u49 Z2500 49)⟩,⟨⟨Z343,Z3372,Z343,Z343⟩,⟨Z1175,Z4827,Z1175,Z1175⟩,⟨(R u106 Z1756 106),Z5649,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2742⟩,⟨⟨(R u106 Z504 106),Z3645,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1354,Z5107,Z1354,Z1354⟩,⟨Z2009,(R (R Z5787 u100 100) u124 124),Z2009,Z2009⟩,Z2836⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3050 u107 107) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z759,Z4176,Z759,Z759⟩,⟨Z1531,(R Z5311 u124 124),Z1531,Z1531⟩,(R u45 Z2312 45)⟩,⟨⟨Z271,Z3261,Z271,Z271⟩,⟨(R u84 Z1018 84),Z4720,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1598,Z5504,Z1598,Z1598⟩,Z2522⟩,⟨⟨Z376,Z3417,Z376,Z376⟩,⟨Z1235,(R Z4856 u124 124),Z1235,Z1235⟩,⟨Z1819,(R Z5706 u124 124),Z1819,Z1819⟩,Z2763⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,⟨Z1385,Z5147,Z1385,Z1385⟩,⟨Z2029,Z5833,Z2029,Z2029⟩,Z2874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3158,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z780,(R Z4332 u100 100),Z780,Z780⟩,⟨Z1547,Z5338,Z1547,Z1547⟩,(R u45 Z2331 45)⟩,⟨⟨Z295,Z3277,Z295,Z295⟩,⟨Z1076,Z4771,Z1076,Z1076⟩,⟨Z1636,(R Z5561 u112 112),Z1636,Z1636⟩,(R u49 Z2587 49)⟩,⟨⟨Z395,Z3473,Z395,Z395⟩,⟨Z1274,Z4879,Z1274,Z1274⟩,⟨Z1951,(R (R Z5738 u107 107) u112 112),Z1951,Z1951⟩,Z2786⟩,⟨⟨(R u109 Z648 109),Z3818,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1447,(R Z5191 u124 124),Z1447,Z1447⟩,⟨Z2045,Z5871,Z2045,Z2045⟩,Z2893⟩⟩,⟨⟨⟨Z139,Z3201,Z139,Z139⟩,⟨Z811,Z4540,Z811,Z811⟩,⟨Z1563,(R Z5380 u100 100),Z1563,Z1563⟩,Z2455⟩,⟨⟨Z321,(R Z3314 u112 112),Z321,Z321⟩,⟨Z1120,Z4804,Z1120,Z1120⟩,⟨Z1658,Z5607,Z1658,Z1658⟩,(R u84 Z2667 84)⟩,⟨⟨(R u65 Z441 65),Z3606,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5072,Z1321,Z1321⟩,⟨Z1971,(R Z5757 u100 100),Z1971,Z1971⟩,Z2817⟩,⟨⟨Z700,Z3852,Z700,Z700⟩,⟨(R u85 Z1488 85),(R Z5241 u107 107),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R (R Z2077 u100 100) u112 112),Z5889,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z2968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3020,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z729,Z4015,Z729,Z729⟩,⟨Z1519,Z5281,Z1519,Z1519⟩,(R u106 Z2179 106)⟩,⟨⟨Z250,Z3245,Z250,Z250⟩,⟨(R u20 Z1003 20),(R Z4629 u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1584,(R Z5472 u100 100),Z1584,Z1584⟩,(R u49 Z2505 49)⟩,⟨⟨Z347,Z3378,Z347,Z347⟩,⟨(R u20 Z1201 20),(R Z4833 u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1772,Z5659,Z1772,Z1772⟩,Z2746⟩,⟨⟨(R Z533 u12 12),Z3652,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1370,Z5113,Z1370,Z1370⟩,⟨Z2013,(R (R Z5808 u112 112) u124 124),Z2013,Z2013⟩,Z2840⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3076 u44 44),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z764,Z4209,Z764,Z764⟩,⟨Z1535,Z5315,Z1535,Z1535⟩,(R u109 Z2317 109)⟩,⟨⟨Z281,Z3265,Z281,Z281⟩,⟨(R u84 Z1022 84),Z4753,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1602,Z5508,Z1602,Z1602⟩,(R u113 Z2549 113)⟩,⟨⟨Z381,Z3424,Z381,Z381⟩,⟨Z1247,(R Z4860 u100 100),Z1247,Z1247⟩,⟨(R u109 Z1899 109),(R Z5713 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2773⟩,⟨⟨(R u76 Z594 76),Z3765,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5156 u100 100),Z1389,Z1389⟩,⟨Z2033,Z5837,Z2033,Z2033⟩,Z2878⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3176,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z792,Z4415,Z792,Z792⟩,⟨Z1551,Z5352,Z1551,Z1551⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z299,Z3281,Z299,Z299⟩,⟨(R u85 Z1105 85),Z4776,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1644,(R (R Z5578 u112 112) u124 124),Z1644,Z1644⟩,(R u113 Z2604 113)⟩,⟨⟨Z401,Z3555,Z401,Z401⟩,⟨(R Z1286 u81 81),(R Z4894 u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1957,(R (R Z5744 u112 112) u124 124),Z1957,Z1957⟩,Z2797⟩,⟨⟨(R u109 Z657 109),Z3823,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u85 Z1475 85),Z5209,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2049,Z5875,Z2049,Z2049⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3206,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u76 Z820 76),Z4548,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1567,(R (R Z5409 u112 112) u124 124),Z1567,Z1567⟩,(R Z2460 u44 44)⟩,⟨⟨Z325,Z3318,Z325,Z325⟩,⟨Z1149,(R Z4810 u124 124),Z1149,Z1149⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5616 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2708 113)⟩,⟨⟨Z455,Z3611,Z455,Z455⟩,⟨Z1327,Z5079,Z1327,Z1327⟩,⟨Z1975,(R (R Z5763 u100 100) u112 112),Z1975,Z1975⟩,Z2821⟩,⟨⟨Z708,Z3856,Z708,Z708⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,(R (R Z2081 u100 100) u112 112),(R Z2972 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3024,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z741,Z4020,Z741,Z741⟩,⟨Z1523,Z5288,Z1523,Z1523⟩,(R u106 Z2187 106)⟩,⟨⟨Z257,Z3250,Z257,Z257⟩,⟨(R u84 Z1010 84),Z4636,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1589,Z5484,Z1589,Z1589⟩,(R u113 Z2509 113)⟩,⟨⟨Z351,Z3385,Z351,Z351⟩,⟨(R u84 Z1215 84),Z4840,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1789,(R Z5664 u100 100),Z1789,Z1789⟩,Z2754⟩,⟨⟨(R Z537 u12 12),Z3691,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1377,(R Z5138 u100 100),Z1377,Z1377⟩,⟨Z2021,(R Z5814 u124 124),Z2021,Z2021⟩,Z2854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3137 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z770,Z4219,Z770,Z770⟩,⟨Z1539,(R Z5322 u112 112),Z1539,Z1539⟩,(R u109 Z2321 109)⟩,⟨⟨Z287,Z3269,Z287,Z287⟩,⟨(R u85 Z1058 85),Z4759,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1606,(R Z5537 u112 112),Z1606,Z1606⟩,(R u113 Z2554 113)⟩,⟨⟨Z386,Z3430,Z386,Z386⟩,⟨Z1260,(R Z4870 u107 107),Z1260,Z1260⟩,⟨(R u109 Z1912 109),(R Z5722 u124 124),(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2777⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z3773,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u20 Z1403 20),(R Z5167 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2037,(R (R Z5863 u112 112) u124 124),Z2037,Z2037⟩,Z2883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3191,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z801,(R Z4516 u100 100),Z801,Z801⟩,⟨Z1555,(R Z5367 u107 107),Z1555,Z1555⟩,(R u109 Z2364 109)⟩,⟨⟨Z304,Z3286,Z304,Z304⟩,⟨(R u85 Z1109 85),Z4783,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1648,(R Z5585 u124 124),Z1648,Z1648⟩,(R u113 Z2615 113)⟩,⟨⟨Z405,Z3561,Z405,Z405⟩,⟨Z1295,Z4899,Z1295,Z1295⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,Z2808⟩,⟨⟨Z665,Z3830,Z665,Z665⟩,⟨Z1479,Z5218,Z1479,Z1479⟩,⟨Z2053,Z5880,Z2053,Z2053⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3210,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z921 84),(R Z4555 u100 100),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1571,(R Z5416 u124 124),Z1571,Z1571⟩,(R u49 Z2492 49)⟩,⟨⟨Z332,Z3322,Z332,Z332⟩,⟨Z1165,Z4817,Z1165,Z1165⟩,⟨Z1724,(R Z5626 u107 107),Z1724,Z1724⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3632,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1335,Z5086,Z1335,Z1335⟩,⟨Z1984,(R Z5767 u100 100),Z1984,Z1984⟩,Z2828⟩,⟨⟨Z713,Z3866,Z713,Z713⟩,⟨Z1504,(R Z5262 u107 107),Z1504,Z1504⟩,(R u108 (R u106 Z2164 106) 108),Z2990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z718,Z3888,Z718,Z718⟩,⟨Z1512,Z5267,Z1512,Z1512⟩,(R u106 Z2172 106)⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3229,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z967 84),(R (R Z4580 u100 100) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1576,Z5456,Z1576,Z1576⟩,(R u49 Z2497 49)⟩,⟨⟨Z340,Z3327,Z340,Z340⟩,⟨(R u85 Z1170 85),Z4824,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1736 u42 42),(R Z5643 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2734⟩,⟨⟨(R u76 Z496 76),Z3641,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1340,Z5104,Z1340,Z1340⟩,⟨Z2006,(R (R Z5783 u100 100) u124 124),Z2006,Z2006⟩,Z2833⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3047 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z756,Z4157,Z756,Z756⟩,⟨Z1528,(R Z5307 u124 124),Z1528,Z1528⟩,(R Z2214 u44 44)⟩,⟨⟨Z268,Z3258,Z268,Z268⟩,⟨(R u84 Z1015 84),Z4648,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1595,(R Z5501 u112 112),Z1595,Z1595⟩,(R u113 Z2516 113)⟩,⟨⟨Z362,Z3412,Z362,Z362⟩,⟨(R u84 Z1226 84),Z4851,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1814 u100 100),(R (R Z5699 u112 112) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2759⟩,⟨⟨(R u76 Z544 76),Z3756,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1382,Z5144,Z1382,Z1382⟩,⟨Z2026,(R Z5830 u112 112),Z2026,Z2026⟩,Z2870⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3147 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z775,Z4269,Z775,Z775⟩,⟨Z1544,Z5331,Z1544,Z1544⟩,(R u109 Z2326 109)⟩,⟨⟨Z292,Z3274,Z292,Z292⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4768,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1629,(R Z5549 u100 100),Z1629,Z1629⟩,Z2574⟩,⟨⟨Z392,Z3470,Z392,Z392⟩,⟨Z1267,Z4875,Z1267,Z1267⟩,⟨Z1940,(R Z5729 u124 124),Z1940,Z1940⟩,Z2783⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z3814,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u84 Z1431 84),(R Z5182 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2042,(R Z5868 u112 112),Z2042,Z2042⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3198,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z806,(R Z4536 u112 112),Z806,Z806⟩,⟨Z1560,Z5372,Z1560,Z1560⟩,(R u109 Z2423 109)⟩,⟨⟨Z314,Z3299,Z314,Z314⟩,⟨Z1117,Z4797,Z1117,Z1117⟩,⟨Z1655,(R Z5603 u112 112),Z1655,Z1655⟩,(R u20 Z2647 20)⟩,⟨⟨(R u65 Z434 65),Z3602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1318,Z5062,Z1318,Z1318⟩,⟨Z1968,(R Z5753 u100 100),Z1968,Z1968⟩,Z2813⟩,⟨⟨Z688,Z3848,Z688,Z688⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨Z2060,Z5886,Z2060,Z2060⟩,Z2953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3009,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z722,Z3977,Z722,Z722⟩,⟨Z1516,(R Z5273 u100 100),Z1516,Z1516⟩,(R u108 (R u106 Z2176 106) 108)⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3242,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z971 84),Z4607,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1581,Z5463,Z1581,Z1581⟩,(R u49 Z2501 49)⟩,⟨⟨Z344,Z3373,Z344,Z344⟩,⟨Z1180,(R Z4828 u100 100),Z1180,Z1180⟩,⟨(R Z1761 u100 100),(R Z5651 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2743⟩,⟨⟨Z512,Z3647,Z512,Z512⟩,⟨Z1357,(R Z5110 u112 112),Z1357,Z1357⟩,⟨Z2010,(R Z5791 u112 112),Z2010,Z2010⟩,Z2837⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3051 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z760,Z4185,Z760,Z760⟩,⟨Z1532,Z5312,Z1532,Z1532⟩,(R u109 Z2313 109)⟩,⟨⟨Z272,Z3262,Z272,Z272⟩,⟨(R u84 Z1019 84),(R Z4725 u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1599,Z5505,Z1599,Z1599⟩,(R u49 Z2527 49)⟩,⟨⟨Z378,Z3418,Z378,Z378⟩,⟨Z1236,Z4857,Z1236,Z1236⟩,⟨(R Z1839 u44 44),(R Z5708 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2764⟩,⟨⟨(R Z564 u107 107),Z3761,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1386,(R Z5148 u100 100),Z1386,Z1386⟩,⟨Z2030,Z5834,Z2030,Z2030⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3169,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z781,Z4340,Z781,Z781⟩,⟨Z1548,Z5341,Z1548,Z1548⟩,(R u45 Z2332 45)⟩,⟨⟨Z296,Z3278,Z296,Z296⟩,⟨Z1096,Z4773,Z1096,Z1096⟩,⟨Z1638,Z5562,Z1638,Z1638⟩,(R u49 Z2589 49)⟩,⟨⟨Z397,Z3475,Z397,Z397⟩,⟨(R Z1282 u81 81),(R Z4880 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1953,(R Z5741 u107 107),Z1953,Z1953⟩,Z2787⟩,⟨⟨(R u109 Z651 109),Z3820,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1448,Z5193,Z1448,Z1448⟩,⟨Z2046,(R Z5872 u124 124),Z2046,Z2046⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z141,Z3202,Z141,Z141⟩,⟨(R u76 Z814 76),(R Z4544 u124 124),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1564,Z5386,Z1564,Z1564⟩,(R Z2456 u44 44)⟩,⟨⟨Z322,(R (R Z3315 u112 112) u124 124),Z322,Z322⟩,⟨Z1122,Z4805,Z1122,Z1122⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5609 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2675 u100 100) u124 124)⟩,⟨⟨(R u65 Z446 65),Z3608,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5073,Z1322,Z1322⟩,⟨Z1972,(R (R Z5758 u100 100) u124 124),Z1972,Z1972⟩,Z2818⟩,⟨⟨Z702,Z3853,Z702,Z702⟩,⟨(R u85 Z1490 85),Z5243,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2078 u100 100) u112 112),Z5890,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R Z2969 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3021,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z730,Z4016,Z730,Z730⟩,⟨Z1520,Z5284,Z1520,Z1520⟩,(R u106 Z2180 106)⟩,⟨⟨Z251,Z3246,Z251,Z251⟩,⟨(R u84 Z1007 84),(R Z4632 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1586,Z5477,Z1586,Z1586⟩,(R u113 Z2506 113)⟩,⟨⟨Z348,Z3380,Z348,Z348⟩,⟨(R u84 Z1209 84),Z4834,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1774,Z5661,Z1774,Z1774⟩,Z2749⟩,⟨⟨(R Z534 u12 12),Z3654,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1371,Z5114,Z1371,Z1371⟩,⟨Z2016,(R Z5810 u112 112),Z2016,Z2016⟩,Z2842⟩⟩,⟨⟨⟨Z35,(R Z3077 u44 44),Z35,Z35⟩,⟨Z767,Z4212,Z767,Z767⟩,⟨Z1536,Z5316,Z1536,Z1536⟩,(R u109 Z2318 109)⟩,⟨⟨Z284,Z3266,Z284,Z284⟩,⟨(R u85 Z1051 85),Z4754,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1603,(R Z5515 u107 107),Z1603,Z1603⟩,(R u113 Z2550 113)⟩,⟨⟨Z382,Z3425,Z382,Z382⟩,⟨Z1256,(R (R Z4863 u100 100) u112 112),Z1256,Z1256⟩,⟨(R u109 Z1905 109),(R Z5715 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2774⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3767,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1390,Z5157,Z1390,Z1390⟩,⟨Z2034,(R (R Z5856 u107 107) u112 112),Z2034,Z2034⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3185,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z793,Z4469,Z793,Z793⟩,⟨Z1552,(R Z5363 u100 100),Z1552,Z1552⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z300,Z3282,Z300,Z300⟩,⟨(R u85 Z1106 85),(R Z4779 u112 112),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1645,(R Z5579 u112 112),Z1645,Z1645⟩,(R u113 Z2612 113)⟩,⟨⟨Z402,Z3557,Z402,Z402⟩,⟨(R Z1287 u81 81),(R Z4896 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z1960,(R Z5745 u112 112),Z1960,Z1960⟩,Z2801⟩,⟨⟨(R u109 Z659 109),Z3824,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1476,Z5211,Z1476,Z1476⟩,⟨Z2050,Z5876,Z2050,Z2050⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3207,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z827 u112 112),Z4549,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1568,(R Z5411 u112 112),Z1568,Z1568⟩,(R Z2461 u44 44)⟩,⟨⟨Z326,Z3319,Z326,Z326⟩,⟨(R u85 Z1157 85),Z4811,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5620 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2712 113)⟩,⟨⟨Z459,Z3612,Z459,Z459⟩,⟨Z1330,Z5080,Z1330,Z1330⟩,⟨Z1976,(R Z5764 u100 100),Z1976,Z1976⟩,Z2822⟩,⟨⟨Z709,Z3857,Z709,Z709⟩,⟨Z1501,(R Z5258 u100 100),Z1501,Z1501⟩,(R (R Z2082 u100 100) u112 112),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3025,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z750,(R Z4040 u124 124),Z750,Z750⟩,⟨Z1524,Z5290,Z1524,Z1524⟩,Z2205⟩,⟨⟨Z259,Z3254,Z259,Z259⟩,⟨(R u84 Z1011 84),(R Z4637 u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1590,(R Z5485 u124 124),Z1590,Z1590⟩,(R u113 Z2511 113)⟩,⟨⟨Z352,Z3386,Z352,Z352⟩,⟨(R u84 Z1219 84),Z4841,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1791,(R (R Z5667 u100 100) u112 112),Z1791,Z1791⟩,Z2755⟩,⟨⟨Z538,Z3692,Z538,Z538⟩,⟨Z1378,Z5139,Z1378,Z1378⟩,⟨Z2022,(R Z5815 u124 124),Z2022,Z2022⟩,Z2865⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3139 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,Z4221,Z771,Z771⟩,⟨Z1540,Z5323,Z1540,Z1540⟩,(R u109 Z2322 109)⟩,⟨⟨Z288,Z3270,Z288,Z288⟩,⟨(R u85 Z1063 85),Z4760,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1609,(R Z5539 u124 124),Z1609,Z1609⟩,(R u113 Z2555 113)⟩,⟨⟨Z387,Z3452,Z387,Z387⟩,⟨Z1261,(R Z4871 u112 112),Z1261,Z1261⟩,⟨Z1920,Z5723,Z1920,Z1920⟩,Z2779⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z3774,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u20 Z1409 20),Z5168,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2038,(R Z5864 u112 112),Z2038,Z2038⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3193,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z802 u12 12),Z4517,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1556,(R Z5368 u112 112),Z1556,Z1556⟩,(R u109 Z2365 109)⟩,⟨⟨Z306,Z3288,Z306,Z306⟩,⟨(R u85 Z1110 85),Z4784,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1651,Z5594,Z1651,Z1651⟩,(R u113 Z2616 113)⟩,⟨⟨Z406,Z3595,Z406,Z406⟩,⟨Z1298,Z4900,Z1298,Z1298⟩,⟨Z1964,Z5749,Z1964,Z1964⟩,Z2809⟩,⟨⟨Z671,Z3842,Z671,Z671⟩,⟨Z1480,(R Z5219 u124 124),Z1480,Z1480⟩,⟨Z2054,Z5881,Z2054,Z2054⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3211,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z922 84),(R Z4556 u100 100),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1572,Z5418,Z1572,Z1572⟩,(R u49 Z2493 49)⟩,⟨⟨Z333,Z3323,Z333,Z333⟩,⟨(R u85 Z1166 85),(R Z4820 u107 107),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1725,(R Z5627 u112 112),Z1725,Z1725⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3633,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1336,Z5087,Z1336,Z1336⟩,⟨Z1987,(R (R Z5779 u100 100) u112 112),Z1987,Z1987⟩,Z2829⟩,⟨⟨Z714,Z3868,Z714,Z714⟩,⟨Z1506,(R Z5263 u112 112),Z1506,Z1506⟩,(R u108 (R u106 Z2165 106) 108),(R u106 Z2991 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3003,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z719,Z3889,Z719,Z719⟩,⟨Z1513,(R Z5268 u100 100),Z1513,Z1513⟩,(R u108 (R u106 Z2173 106) 108)⟩,⟨⟨(R u65 Z227 65),Z3238,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z968 84),Z4589,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1577,(R Z5459 u112 112),Z1577,Z1577⟩,(R u49 Z2498 49)⟩,⟨⟨Z341,Z3328,Z341,Z341⟩,⟨(R u85 Z1171 85),Z4825,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z1737 u42 42),(R Z5646 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2736⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3642,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1341,(R Z5105 u100 100),Z1341,Z1341⟩,⟨Z2007,(R Z5784 u100 100),Z2007,Z2007⟩,Z2834⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3048 u107 107) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z757,Z4160,Z757,Z757⟩,⟨Z1529,Z5308,Z1529,Z1529⟩,(R u45 Z2297 45)⟩,⟨⟨Z269,Z3259,Z269,Z269⟩,⟨(R u84 Z1016 84),(R (R Z4673 u107 107) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1596,(R Z5502 u112 112),Z1596,Z1596⟩,(R u113 Z2518 113)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u84 Z1227 84),(R Z4854 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5701 u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2760⟩,⟨⟨(R u76 Z546 76),Z3758,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1383,(R Z5145 u124 124),Z1383,Z1383⟩,⟨Z2027,(R Z5831 u112 112),Z2027,Z2027⟩,Z2871⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3150 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,Z4271,Z776,Z776⟩,⟨Z1545,(R Z5335 u112 112),Z1545,Z1545⟩,(R u109 Z2327 109)⟩,⟨⟨Z293,Z3275,Z293,Z293⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4769,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1630,(R Z5550 u100 100),Z1630,Z1630⟩,Z2575⟩,⟨⟨Z393,Z3471,Z393,Z393⟩,⟨Z1268,(R Z4877 u107 107),Z1268,Z1268⟩,⟨Z1941,Z5730,Z1941,Z1941⟩,Z2784⟩,⟨⟨(R u76 Z612 76),Z3816,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5188,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2043,(R Z5869 u124 124),Z2043,Z2043⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3199,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z808 76),Z4537,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1561,(R Z5373 u100 100),Z1561,Z1561⟩,(R u109 Z2424 109)⟩,⟨⟨Z315,(R (R Z3311 u112 112) u124 124),Z315,Z315⟩,⟨Z1118,Z4799,Z1118,Z1118⟩,⟨Z1656,(R Z5605 u124 124),Z1656,Z1656⟩,(R u20 Z2648 20)⟩,⟨⟨(R u65 Z437 65),Z3603,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1319,Z5065,Z1319,Z1319⟩,⟨Z1969,(R (R Z5755 u100 100) u107 107),Z1969,Z1969⟩,Z2815⟩,⟨⟨Z695,Z3849,Z695,Z695⟩,⟨Z1486,Z5238,Z1486,Z1486⟩,⟨Z2066,Z5887,Z2066,Z2066⟩,Z2959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3015,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z723,Z3984,Z723,Z723⟩,⟨Z1517,(R Z5275 u100 100),Z1517,Z1517⟩,(R u108 (R u106 Z2177 106) 108)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3243,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z988 u81 81),Z4608,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1582,(R Z5464 u100 100),Z1582,Z1582⟩,(R u49 Z2502 49)⟩,⟨⟨Z345,Z3375,Z345,Z345⟩,⟨(R u20 Z1188 20),Z4829,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,Z2744⟩,⟨⟨Z525,Z3649,Z525,Z525⟩,⟨Z1360,Z5111,Z1360,Z1360⟩,⟨Z2011,Z5792,Z2011,Z2011⟩,Z2838⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3053,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z761,Z4193,Z761,Z761⟩,⟨Z1533,Z5313,Z1533,Z1533⟩,(R u109 Z2315 109)⟩,⟨⟨Z273,Z3263,Z273,Z273⟩,⟨(R u84 Z1020 84),Z4729,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1600,(R Z5506 u124 124),Z1600,Z1600⟩,(R u49 Z2528 49)⟩,⟨⟨Z379,Z3420,Z379,Z379⟩,⟨Z1241,Z4858,Z1241,Z1241⟩,⟨(R Z1843 u44 44),(R Z5709 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2771⟩,⟨⟨(R u76 Z592 76),Z3762,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1387,(R Z5149 u100 100),Z1387,Z1387⟩,⟨Z2031,(R Z5835 u124 124),Z2031,Z2031⟩,Z2876⟩⟩,⟨⟨⟨Z87,Z3171,Z87,Z87⟩,⟨Z786,Z4365,Z786,Z786⟩,⟨Z1549,Z5344,Z1549,Z1549⟩,(R u45 Z2333 45)⟩,⟨⟨Z297,Z3279,Z297,Z297⟩,⟨(R Z1100 u21 21),(R Z4774 u100 100),(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z1639,(R Z5563 u124 124),Z1639,Z1639⟩,(R u113 Z2602 113)⟩,⟨⟨Z399,Z3533,Z399,Z399⟩,⟨(R Z1283 u81 81),Z4881,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1954,(R Z5742 u107 107),Z1954,Z1954⟩,Z2791⟩,⟨⟨(R u109 Z653 109),Z3821,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R Z1473 u21 21),Z5197,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2047,Z5873,Z2047,Z2047⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3204,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u76 Z815 76),Z4545,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1565,Z5395,Z1565,Z1565⟩,(R Z2457 u44 44)⟩,⟨⟨Z323,(R (R Z3316 u112 112) u124 124),Z323,Z323⟩,⟨Z1128,(R Z4808 u112 112),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5612 u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2681⟩,⟨⟨(R u65 Z449 65),Z3609,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z5077,Z1323,Z1323⟩,⟨Z1973,(R Z5759 u100 100),Z1973,Z1973⟩,Z2819⟩,⟨⟨Z703,Z3854,Z703,Z703⟩,⟨(R u85 Z1491 85),Z5245,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R Z2079 u100 100),(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z732,Z4017,Z732,Z732⟩,⟨Z1521,(R Z5286 u107 107),Z1521,Z1521⟩,(R u106 Z2181 106)⟩,⟨⟨Z255,Z3247,Z255,Z255⟩,⟨(R u84 Z1008 84),Z4633,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1587,Z5480,Z1587,Z1587⟩,(R u113 Z2507 113)⟩,⟨⟨Z349,Z3382,Z349,Z349⟩,⟨(R u84 Z1213 84),Z4836,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,Z2750⟩,⟨⟨(R Z535 u12 12),Z3689,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1373,Z5119,Z1373,Z1373⟩,⟨Z2019,(R Z5811 u124 124),Z2019,Z2019⟩,Z2843⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3078 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z768,(R Z4216 u100 100),Z768,Z768⟩,⟨Z1537,Z5318,Z1537,Z1537⟩,(R u109 Z2319 109)⟩,⟨⟨Z285,Z3267,Z285,Z285⟩,⟨(R u85 Z1053 85),Z4757,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1604,(R Z5518 u124 124),Z1604,Z1604⟩,(R u113 Z2551 113)⟩,⟨⟨Z383,Z3427,Z383,Z383⟩,⟨Z1257,(R Z4864 u100 100),Z1257,Z1257⟩,⟨(R u109 Z1906 109),(R Z5720 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2775⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z3769,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,⟨Z1392,(R Z5160 u112 112),Z1392,Z1392⟩,⟨Z2035,(R (R Z5860 u107 107) u124 124),Z2035,Z2035⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3188,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z798 u12 12),Z4472,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1553,Z5364,Z1553,Z1553⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z302,Z3283,Z302,Z302⟩,⟨(R u85 Z1107 85),Z4780,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1646,(R Z5580 u112 112),Z1646,Z1646⟩,(R u113 Z2613 113)⟩,⟨⟨Z403,Z3559,Z403,Z403⟩,⟨Z1288,(R Z4897 u112 112),Z1288,Z1288⟩,⟨Z1961,(R Z5746 u112 112),Z1961,Z1961⟩,Z2803⟩,⟨⟨(R u109 Z660 109),Z3825,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5214,Z1477,Z1477⟩,⟨Z2051,Z5877,Z2051,Z2051⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3208,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4552,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1569,Z5413,Z1569,Z1569⟩,(R u49 Z2490 49)⟩,⟨⟨Z330,Z3320,Z330,Z330⟩,⟨(R u85 Z1158 85),Z4812,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z480 u12 12),Z3613,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1332,(R Z5083 u112 112),Z1332,Z1332⟩,⟨Z1977,(R (R Z5765 u100 100) u124 124),Z1977,Z1977⟩,Z2823⟩,⟨⟨Z711,Z3860,Z711,Z711⟩,⟨Z1502,Z5259,Z1502,Z1502⟩,(R u109 (R u106 Z2115 106) 109),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z752,Z4121,Z752,Z752⟩,⟨Z1525,(R Z5303 u112 112),Z1525,Z1525⟩,Z2208⟩,⟨⟨Z261,Z3255,Z261,Z261⟩,⟨(R u84 Z1012 84),Z4641,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1592,Z5486,Z1592,Z1592⟩,(R u113 Z2512 113)⟩,⟨⟨Z353,Z3388,Z353,Z353⟩,⟨(R u84 Z1220 84),(R Z4844 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1810,(R Z5682 u112 112),Z1810,Z1810⟩,Z2756⟩,⟨⟨(R u76 Z539 76),Z3716,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1379,Z5140,Z1379,Z1379⟩,⟨Z2023,(R Z5824 u107 107),Z2023,Z2023⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3141 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z772,Z4224,Z772,Z772⟩,⟨Z1541,Z5325,Z1541,Z1541⟩,(R u109 Z2323 109)⟩,⟨⟨Z289,Z3271,Z289,Z289⟩,⟨(R u85 Z1064 85),(R Z4763 u112 112),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1610,Z5540,Z1610,Z1610⟩,(R u113 Z2556 113)⟩,⟨⟨Z388,Z3456,Z388,Z388⟩,⟨Z1262,Z4872,Z1262,Z1262⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,Z2780⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z3810,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u84 Z1422 84),(R Z5169 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2039,(R Z5865 u112 112),Z2039,Z2039⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3195,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z803 u12 12),Z4521,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1557,Z5369,Z1557,Z1557⟩,(R u45 Z2383 45)⟩,⟨⟨Z308,Z3289,Z308,Z308⟩,⟨(R u85 Z1111 85),Z4788,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1652,Z5597,Z1652,Z1652⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z408 1),Z3598,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R Z4901 u124 124),Z1307,Z1307⟩,⟨Z1965,(R Z5750 u124 124),Z1965,Z1965⟩,Z2810⟩,⟨⟨Z682,Z3843,Z682,Z682⟩,⟨(R u85 Z1481 85),Z5220,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2055,Z5882,Z2055,Z2055⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3216,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z923 84),(R Z4557 u100 100),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1573,(R Z5428 u124 124),Z1573,Z1573⟩,(R u49 Z2494 49)⟩,⟨⟨Z334,Z3324,Z334,Z334⟩,⟨(R u85 Z1167 85),(R Z4821 u112 112),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R Z1733 u42 42),Z5628,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R Z484 u42 42),Z3635,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1337,Z5091,Z1337,Z1337⟩,⟨Z1996,(R (R (R Z5780 u100 100) u112 112) u124 124),Z1996,Z1996⟩,Z2830⟩,⟨⟨Z715,Z3875,Z715,Z715⟩,⟨Z1508,Z5264,Z1508,Z1508⟩,(R u108 (R u106 Z2166 106) 108),(R u106 Z2992 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530017 ok530017)
