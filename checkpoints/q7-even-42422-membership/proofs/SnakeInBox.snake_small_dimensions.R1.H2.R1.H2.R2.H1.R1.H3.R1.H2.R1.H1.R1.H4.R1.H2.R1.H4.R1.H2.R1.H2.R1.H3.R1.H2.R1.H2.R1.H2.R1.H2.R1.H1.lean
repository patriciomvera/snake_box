import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s486114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889558125) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 98966985670680) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751548574) (lf 9372062967922403770396) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 876647) (lf 9372081032898448162936) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 70926889590897) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468943) (lf 6420169578360718196752) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296242312) (lf 9298023798844391161900) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040943819)) (node (node (lf 97317584773263) (lf 3326229) (lf 97317584773263) (lf 97317584773263)) (node (lf 12416639155) (lf 783713199668314136) (lf 12416639155) (lf 12416639155)) (node (lf 1761491) (lf 9298023803242437673012) (lf 1761491) (lf 1761491)) (lf 70926084202601)) (node (node (lf 103914654638221) (lf 3277145) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 7084261378811794538524) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827019) (lf 9150512907644345892928) (lf 1827019) (lf 1827019)) (lf 66528440148023))) (node (node (node (lf 1204363) (lf 139104664395965) (lf 1204363) (lf 1204363)) (node (lf 466993) (lf 878307492130979886) (lf 466993) (lf 466993)) (node (lf 141300197728441) (lf 8855247890182446678046) (lf 141300197728441) (lf 141300197728441)) (lf 1990851)) (node (node (lf 112711552835717) (lf 141304359002337) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 6862972500923845558288) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 9150395804158429397038) (lf 130305886871693) (lf 130305886871693)) (lf 110016824868412175078228012)) (node (node (lf 14161436819) (lf 3522857) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 1008901980485435416) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 9298167918430513791028) (lf 1761367) (lf 1761367)) (lf 17248952557)) (node (node (lf 88521357615247) (lf 3309923) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697948) (lf 7084333436405832597532) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16980386013) (lf 8265060189303468556360) (lf 16980386013) (lf 16980386013)) (lf 136905775308983))) (node (node (node (lf 1105927) (lf 141304358985975) (lf 1105927) (lf 1105927)) (node (lf 1515657) (lf 1144016570873266234) (lf 1515657) (lf 1515657)) (node (lf 1459221259950293061) (lf 9150512888952648220702) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 15369543845)) (node (node (lf 81605370651179753903570950) (lf 3162371) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11289668611578937106450) (lf 9371783738148436525072) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13893197967) (lf 9371783754641110941742) (lf 13893197967) (lf 13893197967)) (lf 1957999)) (node (node (lf 12282224775) (lf 3244349) (lf 12282224775) (lf 12282224775)) (node (lf 105016045559963) (lf 927847081589604376) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106505241) (lf 9371954895824997842998) (lf 48934106505241) (lf 48934106505241)) (lf 16846348531)) (node (node (lf 53328528793629) (lf 3375473) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705583) (lf 7379562406379015110684) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321423) (lf 8265105227498765598796) (lf 15101321423) (lf 15101321423)) (lf 113643749955257345633878072))) (node (node (node (lf 900799099506311300) (lf 9445881521099734106302) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 1117004870861127756) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839069191) (lf 9371756731943835041836) (lf 5839069191) (lf 5839069191)) (lf 16175145191)) (node (node (lf 7600770206283894702214) (lf 3293453) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852236853) (lf 9371909838938003128336) (lf 7852236853) (lf 7852236853)) (node (lf 16174915785) (lf 9150512897748741242926) (lf 16174915785) (lf 16174915785)) (lf 132507191861423)) (node (node (lf 12550643867) (lf 3293509) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1080977167783411736) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 8855446063959214129210) (lf 136904298930391) (lf 136904298930391)) (lf 139104933028069)) (node (node (lf 87045020344130017658339344) (lf 3424633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 7896134290838605381660) (lf 106115691372703) (lf 106115691372703)) (node (lf 12987084341976316444704) (lf 9150593980134220103758) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 9445854497302812360920)))) (node (node (node (node (lf 155655) (lf 141304224768245) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 113262784528408) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1458226) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136398098442) (lf 70926889525313) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403519221903) (lf 7895909104260166680592) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893197963) (lf 9298086849239174463532) (lf 13893197963) (lf 13893197963)) (lf 68726792478797)) (node (node (lf 97317584773261) (lf 3522841) (lf 97317584773261) (lf 97317584773261)) (node (lf 16577405111) (lf 900806791724777496) (lf 16577405111) (lf 16577405111)) (node (lf 16443449555) (lf 9150485879449511854132) (lf 16443449555) (lf 16443449555)) (lf 13577380161132323242032)) (node (node (lf 846764701413228684) (lf 3539291) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557138605) (lf 9371657643955939688476) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056403) (lf 9298122889031309770816) (lf 2056403) (lf 2056403)) (lf 113039213253971786519593014))) (node (node (node (lf 1597587) (lf 9445872513900345000124) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 1008905283517022260) (lf 1368229) (lf 1368229)) (node (lf 141300197630113) (lf 9150422816960100646942) (lf 141300197630113) (lf 141300197630113)) (lf 7852630117)) (node (node (lf 7527046280383705464964) (lf 141304358904033) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 8855220860888101011472) (lf 16174686383) (lf 16174686383)) (node (lf 14832738445) (lf 7600878309163263246382) (lf 14832738445) (lf 14832738445)) (lf 132507057823917)) (node (node (lf 3557007385) (lf 3260715) (lf 3557007385) (lf 3557007385)) (node (lf 12953526453) (lf 927840484519739416) (lf 12953526453) (lf 12953526453)) (node (lf 14564384979) (lf 9372026952319524274228) (lf 14564384979) (lf 14564384979)) (lf 17248952497)) (node (node (lf 105014166282383) (lf 3195245) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9297942725255005323292) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 9298086864632337252424) (lf 1810589) (lf 1810589)) (lf 9372063017957968363734))) (node (node (node (lf 9597689991) (lf 141304358953183) (lf 9597689991) (lf 9597689991)) (node (lf 7181033517) (lf 1080971125838446656) (lf 7181033517) (lf 7181033517)) (node (lf 1459221259950268420) (lf 9372026940224896368670) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 909415)) (node (node (lf 81605370723245044522893318) (lf 3227907) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102816485367955) (lf 9298023783451228373008) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998050958) (lf 8265006131814288850990) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 61030076637231)) (node (node (lf 100066162524294) (lf 3162431) (lf 100066162524294) (lf 100066162524294)) (node (lf 105015911276699) (lf 1144019866924613656) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 8855301948771138011194) (lf 66526963769369) (lf 66526963769369)) (lf 16309182643)) (node (node (lf 35736342749201) (lf 3195253) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216607263) (lf 9371810766343270563868) (lf 69823216607263) (lf 69823216607263)) (node (lf 17114587351) (lf 8855446073854818779212) (lf 17114587351) (lf 17114587351)) (lf 136905775554745))) (node (node (node (lf 122891) (lf 9408965512754617893054) (lf 122891) (lf 122891)) (node (lf 130304812884133) (lf 1144037461594194016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1468220762757857286) (lf 8264979109117012951084) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 15638241481)) (node (node (lf 7600842271574514024582) (lf 3244303) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460787) (lf 9298239956233342550032) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174915729) (lf 9298167915131978907694) (lf 16174915729) (lf 16174915729)) (lf 140203773452495)) (node (node (lf 12550627467) (lf 3227975) (lf 12550627467) (lf 12550627467)) (node (lf 95507501207548606221221916) (lf 1135024762163740696) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16711885001) (lf 9298239979323086733370) (lf 16711885001) (lf 16711885001)) (lf 136905641205941)) (node (node (lf 87046201075363972919787536) (lf 3359103) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117023) (lf 9298086840443081441308) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321377) (lf 9372062995410194464846) (lf 15101321377) (lf 15101321377)) (lf 9445854497302006923448)))) (node (node (node (node (lf 1138821) (lf 139105067180221) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 139648916504600) (lf 12148056197) (lf 12148056197)) (node (lf 70922862567473) (lf 6862972508620426952734) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876131) (lf 1769560) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720901) (lf 70926620958785) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458745999) (lf 7084261372214724771856) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 9298167914032467279916) (lf 51132458639373) (lf 51132458639373)) (lf 68727060930605)) (node (node (lf 11879587985) (lf 3211553) (lf 11879587985) (lf 11879587985)) (node (lf 12282388647) (lf 1134993975837704216) (lf 12282388647) (lf 12282388647)) (node (lf 16443449541) (lf 8855364995867386429492) (lf 16443449541) (lf 16443449541)) (lf 141303419363565)) (node (node (lf 990895282651873420) (lf 3473761) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 7379472334386467536924) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056347) (lf 9298167925027583557696) (lf 2056347) (lf 2056347)) (lf 113039213249465437307715638))) (node (node (node (lf 4630618117) (lf 2089087) (lf 4630618117) (lf 4630618117)) (node (lf 1908903) (lf 864793393975787578) (lf 1908903) (lf 1908903)) (node (lf 9445602264933595480224) (lf 9298023791147809767454) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906709733)) (node (node (lf 1171471) (lf 141303956250849) (lf 1171471) (lf 1171471)) (node (lf 12953460881) (lf 7379508356586416799760) (lf 12953460881) (lf 12953460881)) (node (lf 130306960629901) (lf 9371765740242601426990) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 1243008891927805956) (lf 3195187) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 1531963) (lf 837769590141796376) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 7084387493895012302902) (lf 16577650899) (lf 16577650899)) (lf 7852679219)) (node (node (lf 105014032031887) (lf 3342701) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956091) (lf 8855247889082935050268) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338135) (lf 9150593976835685220424) (lf 6510338135) (lf 6510338135)) (lf 9372063017957162926262))) (node (node (node (lf 1368199) (lf 140204578889967) (lf 1368199) (lf 1368199)) (node (lf 1342130966160048138) (lf 1144021520621748288) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 15369576645) (lf 7084333445201925619756) (lf 15369576645) (lf 15369576645)) (lf 16577847527)) (node (node (lf 113810124972175) (lf 3293443) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 9371846788543219826704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13893214353) (lf 9371810776238875213870) (lf 13893214353) (lf 13893214353)) (lf 110621361578709332567638062)) (node (node (lf 117659959279750) (lf 3309887) (lf 117659959279750) (lf 117659959279750)) (node (lf 1126004373065261210) (lf 1117002666804314136) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12691900407449987498008) (lf 9150485882748046737466) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 13724936103172250681444)) (node (node (lf 35736342732825) (lf 3342709) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608856825886) (lf 9298059818845317169180) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587295) (lf 9150666036628746534988) (lf 17114587295) (lf 17114587295)) (lf 136905775456473))) (node (node (node (lf 10403045515) (lf 70927023841377) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025444) (lf 1144046259834699888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1646665) (lf 9371783753541599313964) (lf 1646665) (lf 1646665)) (lf 1925227)) (node (node (lf 10035244966473436872716) (lf 3375377) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 846777897163571364) (lf 864776894657298456) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16175079569) (lf 9372026949020989390894) (lf 16175079569) (lf 16175079569)) (lf 9372026984762366017742)) (node (node (lf 2214830093) (lf 3424585) (lf 2214830093) (lf 2214830093)) (node (lf 95509714816837451367415836) (lf 1144037459110920216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (lf 16443547829)) (node (node (lf 123705863954577) (lf 3211649) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866543) (lf 8855446047466539712540) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821465) (lf 9150666047623862812768) (lf 17248821465) (lf 17248821465)) (lf 16980599027)))) (node (node (node (node (lf 1138823) (lf 141304224653533) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 864785697394393132) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744829) (lf 9150368773764572102686) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892515) (lf 2015350) (lf 1892515) (lf 1892515))) (node (node (lf 112710479126669) (lf 116061638510497148122693696) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176731410574) (lf 9297870661063897497616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906480331) (lf 9372026947921477763116) (lf 15906480331) (lf 15906480331)) (lf 110016824881924623630630988)) (node (node (lf 1269907) (lf 3326241) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 1144008871808172056) (lf 135802505322663) (lf 135802505322663)) (node (lf 134155184308434) (lf 8855401024664405458996) (lf 134155184308434) (lf 134155184308434)) (lf 17248952559)) (node (node (lf 86441664369572614550798350) (lf 3162467) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905971869) (lf 9150359765465805717532) (lf 139100905971869) (lf 139100905971869)) (node (lf 8389402717) (lf 9372026958916594040896) (lf 8389402717) (lf 8389402717)) (lf 140204444672231))) (node (node (node (lf 11074117765) (lf 70927023726655) (lf 11074117765) (lf 11074117765)) (node (lf 1908901) (lf 1080971125435793466) (lf 1908901) (lf 1908901)) (node (lf 1663171) (lf 8265060166213724373022) (lf 1663171) (lf 1663171)) (lf 15906676933)) (node (node (lf 43432789811215) (lf 9482770506747171569856) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 9150395787665754980368) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 8264979110216524578862) (lf 7449862223) (lf 7449862223)) (lf 8855504637150434525356)) (node (node (lf 1243022086335823876) (lf 3326259) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 4228341811) (lf 900822184887795736) (lf 4228341811) (lf 4228341811)) (node (lf 53332287348809) (lf 9298023804341949300790) (lf 53332287348809) (lf 53332287348809)) (lf 16577896691)) (node (node (lf 8191210140627843104910) (lf 3260783) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956079) (lf 8855274910680699322396) (lf 69823350956079) (lf 69823350956079)) (node (lf 6376054863) (lf 9372062992111659581512) (lf 6376054863) (lf 6376054863)) (lf 66528440393817))) (node (node (node (lf 13490004103) (lf 140204310388927) (lf 13490004103) (lf 13490004103)) (node (lf 4094009357) (lf 1117002671837872200) (lf 4094009357) (lf 4094009357)) (node (lf 5839118409) (lf 9297942734051098345516) (lf 5839118409) (lf 5839118409)) (lf 7584161893)) (node (node (lf 113811198697611) (lf 3178765) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094074931) (lf 8855364976076177129488) (lf 4094074931) (lf 4094074931)) (node (lf 16175079631) (lf 7896125293534955274286) (lf 16175079631) (lf 16175079631)) (lf 132507192090799)) (node (node (lf 10330573028833030774792) (lf 3178821) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 35738222026805) (lf 1080976068271767576) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272279) (lf 9150503897146556252218) (lf 15101272279) (lf 15101272279)) (lf 13724936101522781798452)) (node (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 8855355975473992138780) (lf 106115691405487) (lf 106115691405487)) (node (lf 12987084341976450695256) (lf 9372062994310682837068) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 141303956283577))) (node (node (node (lf 42332338626565) (lf 70927023808577) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709976289488437388) (lf 963849490866044944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 7896071249239915102252) (lf 15638012101) (lf 15638012101)) (lf 16040960235)) (node (node (lf 97316511015053) (lf 3195157) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638441930803) (lf 1008892084880637976) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069697327248) (lf 8264979113515059462196) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 9372026984762097385646)) (node (node (lf 6241361933) (lf 3359063) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187741) (lf 1135043453861691416) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810635) (lf 9371864829330008408128) (lf 1810635) (lf 1810635)) (lf 66528440377431)) (node (node (lf 864779649745649808) (lf 1080953530431176720) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551833759) (lf 9150666010240467468316) (lf 140200551833759) (lf 140200551833759)) (node (lf 9445746397716005191840) (lf 9372081019704308629600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17114816747))))) (node (node (node (node (node (lf 90117) (lf 70926889558077) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 102265520603160) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9371810785588751483038) (lf 9372080982320913285148) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 942183) (lf 1146892) (lf 942183) (lf 942183))) (node (node (lf 80999653353768227677749252) (lf 70926889590881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61027123585039) (lf 7084252365015470014480) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302231115) (lf 9371810775139363586092) (lf 5302231115) (lf 5302231115)) (lf 1126030764565946570)) (node (node (lf 10805715087) (lf 3375385) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669491) (lf 810734797835190296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 9371810779537410097204) (lf 1990867) (lf 1990867)) (lf 70926084202545)) (node (node (lf 121506840682637) (lf 3293529) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 7379409283991684235292) (lf 103916399599773) (lf 103916399599773)) (node (lf 2056415) (lf 9298086860234290741312) (lf 2056415) (lf 2056415)) (lf 69826975260759))) (node (node (node (lf 1335435) (lf 139104127525053) (lf 1335435) (lf 1335435)) (node (lf 860209) (lf 1080959579020197934) (lf 860209) (lf 860209)) (node (lf 106115557105825) (lf 9150395795362336374814) (lf 106115557105825) (lf 106115557105825)) (lf 1990819)) (node (node (lf 112711552966797) (lf 141304358969585) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 7084333429808762830864) (lf 11879702701) (lf 11879702701)) (node (lf 15906480325) (lf 9297969756748374245422) (lf 15906480325) (lf 15906480325)) (lf 110016824881924623227781164)) (node (node (lf 1946361875) (lf 3162411) (lf 1946361875) (lf 1946361875)) (node (lf 12416639157) (lf 1080959575597105176) (lf 12416639157) (lf 12416639157)) (node (lf 7986683991) (lf 9371954894725486215220) (lf 7986683991) (lf 7986683991)) (lf 141303419347121)) (node (node (lf 10805829775) (lf 3342691) (lf 10805829775) (lf 10805829775)) (node (lf 9298023808194401632412) (lf 7600842270470639566876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101304989) (lf 9371864833728054919240) (lf 15101304989) (lf 15101304989)) (lf 140204310421719))) (node (node (node (lf 73735) (lf 141304358985967) (lf 73735) (lf 73735)) (node (lf 1908921) (lf 918841539252813888) (lf 1908921) (lf 1908921)) (node (lf 1459208065542299652) (lf 8855446048566051340318) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 9003074085041038983332)) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289920813158069854226) (lf 8265006115321614434320) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16040845519) (lf 7527136368864564609070) (lf 16040845519) (lf 16040845519)) (lf 69826572574827)) (node (node (lf 14429708423) (lf 3277117) (lf 14429708423) (lf 14429708423)) (node (lf 138001528627387) (lf 1008911876090232856) (lf 138001528627387) (lf 138001528627387)) (node (lf 66526426882073) (lf 9372026953419035902006) (lf 66526426882073) (lf 66526426882073)) (lf 16577880275)) (node (node (lf 18144022437905) (lf 3457393) (lf 18144022437905) (lf 18144022437905)) (node (lf 69823216705567) (lf 7600923335263932383260) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114603743) (lf 8855401037858544992332) (lf 17114603743) (lf 17114603743)) (lf 141303956300021))) (node (node (node (lf 1138699) (lf 9445881521099733975230) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1144027565989544014) (lf 130304812916909) (lf 130304812916909)) (node (lf 6912925775) (lf 7084369473998944649260) (lf 6912925775) (lf 6912925775)) (lf 16712016103)) (node (node (lf 7600842263877932630150) (lf 3326221) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447603) (lf 8855446040869469945872) (lf 103916265447603) (lf 103916265447603)) (node (lf 13758963857) (lf 9371873826633658515502) (lf 13758963857) (lf 13758963857)) (lf 140203773485263)) (node (node (lf 10671579283) (lf 3342661) (lf 10671579283) (lf 10671579283)) (node (lf 35738221977629) (lf 1117005965339246616) (lf 35738221977629) (lf 35738221977629)) (node (lf 136903762043081) (lf 9150593969139103825978) (lf 136903762043081) (lf 136903762043081)) (lf 16980582645)) (node (node (lf 87046200935750735069642768) (lf 3449251) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200686117047) (lf 8265069172313467502620) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321433) (lf 9150666037728258162766) (lf 15101321433) (lf 15101321433)) (lf 9445854497302812360888)))) (node (node (node (node (lf 155659) (lf 141304224768237) (lf 155659) (lf 155659)) (node (lf 10773348927599370608644) (lf 117658683621400) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35738356260897) (lf 8264916051025648255006) (lf 35738356260897) (lf 35738356260897)) (node (lf 1925349) (lf 1540156) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136196747268) (lf 70926889394241) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015105872015) (lf 8855139796094808195088) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634004080183119200394) (lf 9371873825534146887724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930661)) (node (node (lf 10805715085) (lf 3359007) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 927828389891653656) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443400389) (lf 8855355988668131672116) (lf 16443400389) (lf 16443400389)) (lf 13577380161132323209264)) (node (node (lf 990879889489084556) (lf 3318163) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557138589) (lf 6420241642551826022428) (lf 106115557138589) (lf 106115557138589)) (node (lf 1728667) (lf 9371909865326282195008) (lf 1728667) (lf 1728667)) (lf 113039213253971786519461942))) (node (node (node (lf 7158066364012550996100) (lf 9445872513899808129212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450151) (lf 1080962877555081268) (lf 1450151) (lf 1450151)) (node (lf 7121298999747529801888) (lf 7379562407478526738462) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7315693637)) (node (node (lf 7527046286980976582794) (lf 141304358772929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460909) (lf 9150368766067990708240) (lf 12953460909) (lf 12953460909)) (node (lf 15906480269) (lf 8264961095818015064110) (lf 15906480269) (lf 15906480269)) (lf 139104396091565)) (node (node (lf 3556974597) (lf 3309867) (lf 3556974597) (lf 3556974597)) (node (lf 16711622837) (lf 1008905279020367896) (lf 16711622837) (lf 16711622837)) (node (lf 135804653084887) (lf 9298276004821570879540) (lf 135804653084887) (lf 135804653084887)) (lf 9445818464107210014896)) (node (node (lf 122606352326799) (lf 3244397) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356244535) (lf 9371729701549977747484) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353229) (lf 9371873840927309676616) (lf 16980353229) (lf 16980353229)) (lf 9372063017957968363702))) (node (node (node (lf 1122439) (lf 141304358953151) (lf 1122439) (lf 1122439)) (node (lf 7181131821) (lf 1135012670153392192) (lf 7181131821) (lf 7181131821)) (node (lf 13758963909) (lf 9372062969021915398174) (lf 13758963909) (lf 13758963909)) (lf 974951)) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 133603213598867) (lf 9371810759746200797200) (lf 133603213598867) (lf 133603213598867)) (node (lf 13893214409) (lf 8855301942174068244526) (lf 13893214409) (lf 13893214409)) (lf 110621361578709332567834702)) (node (node (lf 117658348568710) (lf 3211583) (lf 117658348568710) (lf 117658348568710)) (node (lf 138001528610995) (lf 927851479636181016) (lf 138001528610995) (lf 138001528610995)) (node (lf 66526426767385) (lf 9298023806540972556346) (lf 66526426767385) (lf 66526426767385)) (lf 9224480056519836713138)) (node (node (lf 53328528793617) (lf 3228021) (lf 53328528793617) (lf 53328528793617)) (node (lf 96111964126363120197550110) (lf 7600959364060951412764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038111) (lf 9150593979034708475980) (lf 14967038111) (lf 14967038111)) (lf 141303956300009))) (node (node (node (lf 9597722763) (lf 2105473) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1144037463741677664) (lf 130303739076749) (lf 130303739076749)) (node (lf 1468229558850879494) (lf 8855274919476792344620) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 16175145161)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9372026932528314974224) (lf 134702322573477) (lf 134702322573477)) (node (lf 16175079625) (lf 9371954891426951331886) (lf 16175079625) (lf 16175079625)) (lf 140203773452463)) (node (node (lf 6862900449933387776138) (lf 3260743) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899919687724) (lf 1144031961552699416) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904298930377) (lf 9372026955618059157562) (lf 136904298930377) (lf 136904298930377)) (lf 16712114357)) (node (node (lf 87046201075363972785569808) (lf 3383707) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015911309487) (lf 9371873816738053865500) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305049) (lf 9150666042126304673878) (lf 15101305049) (lf 15101305049)) (lf 9445854496202495295672)))) (node (node (node (node (lf 1204357) (lf 141304224719085) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 864780749122306076) (lf 15369412773) (lf 15369412773)) (node (lf 70922862567457) (lf 7084333437505344225310) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925351) (lf 1933420) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 70926084087873) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780697969049742) (lf 7526983229984559317008) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551661581) (lf 9371954890327439704108) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349)) (node (node (lf 6493974569610265067656) (lf 3244321) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135801968418983) (lf 864785690750451736) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443482309) (lf 9150512901047276126260) (lf 16443482309) (lf 16443482309)) (lf 16175194349)) (node (node (lf 990895282853224588) (lf 3490145) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472861) (lf 7600833263271384809500) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956932425629850) (lf 9371954901322555981888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204444672243))) (node (node (node (lf 565253) (lf 70927023792239) (lf 565253) (lf 565253)) (node (lf 1450149) (lf 878307492936286266) (lf 1450149) (lf 1450149)) (node (lf 9445602264933327044768) (lf 9371810767442782191646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443580645)) (node (node (lf 43431850270731) (lf 141303419248833) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174817457) (lf 7600869285471334072336) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 7084387489496965791790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965)) (node (node (lf 1243022086335823890) (lf 3227955) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 34638710399027) (lf 927841584031383576) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577716439) (lf 7896071254737473241142) (lf 16577716439) (lf 16577716439)) (lf 7986896947)) (node (node (lf 12819095695) (lf 3162479) (lf 12819095695) (lf 12819095695)) (node (lf 35738356211743) (lf 9297969746852769595420) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338127) (lf 9298167929425630068808) (lf 6510338127) (lf 6510338127)) (lf 9372058511608756486326))) (node (node (node (lf 1677860873) (lf 140204578889919) (lf 1677860873) (lf 1677860873)) (node (lf 1342130966965354506) (lf 1080973872671359048) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 13490495621) (lf 7527055302971760164908) (lf 13490495621) (lf 13490495621)) (lf 16040911015)) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 8929061900174174208146) (lf 8855355968876922372112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101190345) (lf 8855337970971087274030) (lf 15101190345) (lf 15101190345)) (lf 110621361578709332299202606)) (node (node (lf 963870386419810438) (lf 3326271) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1126003273486450842) (lf 1135017065582231576) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12691900403601495359512) (lf 9371846811632964010042) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 112434676557187077582389300)) (node (node (lf 53328528777241) (lf 3162487) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251527134608588390430) (lf 9371846795140289593372) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918370892693662) (lf 9298239989218691383372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 136905775325369))) (node (node (node (lf 13624270987) (lf 70927023841345) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693858444) (lf 1144050655733727352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973286981) (lf 7379562415175108132908) (lf 5973286981) (lf 5973286981)) (lf 7449976939)) (node (node (lf 10035244966473436872712) (lf 3440913) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1098979476296319140) (lf 918820090991050776) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1080987069697327304) (lf 9298276001523035996206) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 9372026984762366017710)) (node (node (lf 4093911069) (lf 3490125) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 1117024657037197336) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 104576584825608356753915930) (lf 9150485886046581620800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9298276040563618513076)) (node (node (lf 123708011454623) (lf 3244417) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866527) (lf 9150593952646429409308) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272225) (lf 9298240000213807661152) (lf 15101272225) (lf 15101272225)) (lf 16980599019)))) (node (node (node (node (lf 1204359) (lf 141304224653501) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 878307491996762156) (lf 11745419399) (lf 11745419399)) (node (lf 106115691389089) (lf 9297942726354516951070) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 2097280) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 116061638501487749844697152) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 6420241635954756255760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980237) (lf 9298276000423524368428) (lf 13758980237) (lf 13758980237)) (lf 110016824881924623630630956)) (node (node (lf 1466515) (lf 3178789) (lf 1466515) (lf 1466515)) (node (lf 16577454263) (lf 837765192095219736) (lf 16577454263) (lf 16577454263)) (node (lf 134154915823812) (lf 9150548929844295155764) (lf 134154915823812) (lf 134154915823812)) (lf 141303419363505)) (node (node (lf 10551960982613844549646) (lf 3195235) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 139100905906333) (lf 9297933718055750565916) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321693) (lf 9298276011418640646208) (lf 6510321693) (lf 6510321693)) (lf 140204444672215))) (node (node (node (lf 13221601413) (lf 69826975227967) (lf 13221601413) (lf 13221601413)) (node (lf 1515697) (lf 1116994973108994106) (lf 1515697) (lf 1515697)) (node (lf 1728707) (lf 9150503881753393463326) (lf 1728707) (lf 1728707)) (lf 15906676901)) (node (node (lf 43433863553039) (lf 9482770506746634698944) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 8855256889685120040976) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449731087) (lf 8855274920576303972398) (lf 7449731087) (lf 7449731087)) (lf 9298240007368015970476)) (node (node (lf 12282224787) (lf 3359031) (lf 12282224787) (lf 12282224787)) (node (lf 3959840795) (lf 1080966172666970136) (lf 3959840795) (lf 3959840795)) (node (lf 66526963769431) (lf 9371810780636921724982) (lf 66526963769431) (lf 66526963769431)) (lf 16846332147)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (node (lf 69823350956063) (lf 9150422815860589019164) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523604047) (lf 7896134317226884448332) (lf 8523604047) (lf 8523604047)) (lf 70926621139033))) (node (node (node (lf 9731907717) (lf 140204310257855) (lf 9731907717) (lf 9731907717)) (node (lf 7315365933) (lf 1135017070347386952) (lf 7315365933) (lf 7315365933)) (node (lf 6912860233) (lf 9371729710346070769708) (lf 6912860233) (lf 6912860233)) (lf 8121098345)) (node (node (lf 96217938911367) (lf 3195149) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325524299827) (lf 9150512881256066826256) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101190289) (lf 9371864819434403758126) (lf 15101190289) (lf 15101190289)) (lf 140203907735783)) (node (node (lf 3959676955) (lf 3195205) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026781) (lf 1117004865827602456) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564384969) (lf 9371864826031473524794) (lf 14564384969) (lf 14564384969)) (lf 13724936103172250566708)) (node (node (lf 35736342700049) (lf 3277175) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691405471) (lf 9150503880653881835548) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517664) (lf 9372081008709192351820) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 136905641238745))) (node (node (node (lf 24740957921293) (lf 70927023743073) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1080943082922508304) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 8265006130714777223212) (lf 13490495625) (lf 13490495625)) (lf 16846266603)) (node (node (lf 9731956877) (lf 3227925) (lf 9731956877) (lf 9731956877)) (node (lf 34638307680295) (lf 1080949679992307736) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069697294480) (lf 8855274923874838855732) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 9372022478413690945710)) (node (node (lf 88521223397517) (lf 3178841) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472891) (lf 1144050653250650136) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056413) (lf 7896134310629814681664) (lf 2056413) (lf 2056413)) (lf 66528440377399)) (node (node (lf 1008894837821505680) (lf 89620666875928) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551768223) (lf 9298239962830412316700) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (lf 17114816699))))) (node (node (node (node (node (lf 155653) (lf 70926889492541) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 105564055535640) (lf 1351843) (lf 1351843)) (node (lf 9371810785588483047582) (lf 6420241643651337650206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942187) (lf 1163278) (lf 942187) (lf 942187))) (node (node (lf 81000833945388945089052676) (lf 70926889590849) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 7379400270195359711248) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 9371864818334892130348) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 11879456911) (lf 3424537) (lf 11879456911) (lf 11879456911)) (node (lf 12819308727) (lf 837756396002066456) (lf 12819308727) (lf 12819308727)) (node (lf 1728659) (lf 7600959377255090946100) (lf 1728659) (lf 1728659)) (lf 13577380161132323242088)) (node (node (lf 121508719763613) (lf 3342681) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 7600770212876601507868) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826971) (lf 9371873836529263165504) (lf 1826971) (lf 1826971)) (lf 69826975031351))) (node (node (node (lf 1597579) (lf 9445872513900345131228) (lf 1597579) (lf 1597579)) (node (lf 860217) (lf 1080971124630487086) (lf 860217) (lf 860217)) (node (lf 141300197728433) (lf 7084387480700872769566) (lf 141300197728433) (lf 141300197728433)) (lf 8929278100447367282850)) (node (node (lf 6346382602072256233604) (lf 141304358969569) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 7527055287578597376016) (lf 12953460911) (lf 12953460911)) (node (lf 13758931085) (lf 9371756733043346669614) (lf 13758931085) (lf 13758931085)) (lf 139104127639725)) (node (node (lf 3556974611) (lf 3195179) (lf 3556974611) (lf 3556974611)) (node (lf 12953526455) (lf 1135002771930857496) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856315822162) (lf 9150666023434607001652) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16175177905)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (node (lf 9298010295745849426076) (lf 8264925057125391384604) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810637) (lf 7896134315027861192776) (lf 1810637) (lf 1810637)) (lf 140204310323415))) (node (node (node (lf 122887) (lf 141304358985919) (lf 122887) (lf 122887)) (node (lf 8560118009300832780424) (lf 1008913531800387648) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 11953940561512800755716) (lf 9150666011339979096094) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1892455)) (node (node (lf 81605370723245044590043146) (lf 3195139) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11289920815357093109778) (lf 8855301925681393827856) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14966972559) (lf 7600923345159537033262) (lf 14966972559) (lf 14966972559)) (lf 69826572574799)) (node (node (lf 14429905055) (lf 3309885) (lf 14429905055) (lf 14429905055)) (node (lf 103916399648923) (lf 1080969471201902616) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 9372080996614564446262) (lf 66526963769417) (lf 66526963769417)) (lf 16577880243)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638307647519) (lf 8855301932278463594524) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101321375) (lf 9298122895628379537484) (lf 15101321375) (lf 15101321375)) (lf 136905775554793))) (node (node (node (lf 1006739467) (lf 9445881521099197104318) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1080987066810892384) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839118343) (lf 9371765739143089799212) (lf 5839118343) (lf 5839118343)) (lf 16175145189)) (node (node (lf 7600842271574581174410) (lf 3162383) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702591025331) (lf 9371954874934276915216) (lf 134702591025331) (lf 134702591025331)) (node (lf 16175079629) (lf 8855446057362144362542) (lf 16175079629) (lf 16175079629)) (lf 140203773485231)) (node (node (lf 12550660251) (lf 3162439) (lf 12550660251) (lf 12550660251)) (node (lf 68723570810925) (lf 1135020364117164056) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272265) (lf 9371954898024021098554) (lf 15101272265) (lf 15101272265)) (lf 139104933028021)) (node (node (lf 87046201075363972919820312) (lf 3187075) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691307167) (lf 8855364982673246896156) (lf 106115691307167) (lf 106115691307167)) (node (lf 141302345490649) (lf 9298239990318203011150) (lf 141302345490649) (lf 141302345490649)) (lf 9445854497302812229816)))) (node (node (node (node (lf 1161938600137375748) (lf 139105067245805) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12148121765) (lf 123156241842200) (lf 12148121765) (lf 12148121765)) (node (lf 70922862583869) (lf 8855211861385427648542) (lf 70922862583869) (lf 70922862583869)) (node (lf 1990885) (lf 1556542) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136398098436) (lf 70926621089889) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131404458746023) (lf 9297861653864642740240) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 8855446056262632734764) (lf 1679437) (lf 1679437)) (lf 62129722662989)) (node (node (lf 11879456909) (lf 3522847) (lf 11879456909) (lf 11879456909)) (node (lf 12819292339) (lf 1080950779503951896) (lf 12819292339) (lf 12819292339)) (node (lf 14832836805) (lf 9150503893848021368884) (lf 14832836805) (lf 14832836805)) (lf 13577380161132188991536)) (node (node (lf 990895282853224602) (lf 3375457) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472885) (lf 6715389547731715719196) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056395) (lf 8855446067257749012544) (lf 2056395) (lf 2056395)) (lf 113038991888536552793096246))) (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 1080971125033140276) (lf 1515687) (lf 1515687)) (node (lf 9445602264933595545776) (lf 8265006123018195828766) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7852564549)) (node (node (lf 7527046286980775231620) (lf 141304224751857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 9297942718657935556624) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 8855256906177794457646) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605)) (node (node (lf 3557007365) (lf 3326251) (lf 3557007365) (lf 3557007365)) (node (lf 16711688377) (lf 1080962874132037656) (lf 16711688377) (lf 16711688377)) (node (lf 14967054551) (lf 9372062981116543303732) (lf 14967054551) (lf 14967054551)) (lf 1990771)) (node (node (lf 10671579279) (lf 3260781) (lf 10671579279) (lf 10671579279)) (node (lf 35738356244527) (lf 6715425576528734748700) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 9371909869724328706120) (lf 14832738461) (lf 14832738461)) (lf 9372063017957968232630))) (node (node (node (lf 1171591) (lf 141304358887647) (lf 1171591) (lf 1171591)) (node (lf 1342104577880981514) (lf 1135014321366990912) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 125907840344261) (lf 6715398563727063498796) (lf 125907840344261) (lf 125907840344261)) (lf 16040927463)) (node (node (lf 87420906365063) (lf 3260675) (lf 87420906365063) (lf 87420906365063)) (node (lf 6863008549520194945170) (lf 8855337954478412857360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101190349) (lf 9150449847353957941294) (lf 15101190349) (lf 15101190349)) (lf 110621361578709332567834670)) (node (node (lf 117659959279762) (lf 3244351) (lf 117659959279762) (lf 117659959279762)) (node (lf 855787295844221082) (lf 963880277192015896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900407449987498056) (lf 9371810782835944980538) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2007157)) (node (node (lf 53330676293663) (lf 3277173) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251527134608856891438) (lf 8855337961075482624028) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 17114587343) (lf 9298167931624653324364) (lf 17114587343) (lf 17114587343)) (lf 141303956299993))) (node (node (node (lf 10403029131) (lf 70927023841401) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 1117024659922944112) (lf 130304812884109) (lf 130304812884109)) (node (lf 1468229559387750406) (lf 9150422824656682041388) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 16712016073)) (node (node (lf 18143082831885) (lf 3293455) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702859493557) (lf 9372062961325334003728) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101141137) (lf 9150666020136072118318) (lf 15101141137) (lf 15101141137)) (lf 131407143362735)) (node (node (lf 1286173) (lf 3293511) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687708) (lf 1080987063388209176) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1117015867454570696) (lf 9372062984415078187066) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16980549861)) (node (node (lf 88521357631633) (lf 3506559) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551866551) (lf 9298122869240100470812) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821469) (lf 9372026971011221946454) (lf 17248821469) (lf 17248821469)) (lf 8523833403)))) (node (node (node (node (lf 1335429) (lf 141304224719069) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 837764099630121004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421881) (lf 8264925058224903012382) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990887) (lf 1949806) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 116061638510497148659695680) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731410598) (lf 8855148803294062952464) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12249052438445024641036) (lf 9150666019036560490540) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68726792429645)) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 16577388723) (lf 927836086473162776) (lf 16577388723) (lf 16577388723)) (node (lf 1098999269854691524) (lf 9298086853637220974644) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 132507192107185)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 7895981168451274506268) (lf 103915996946589) (lf 103915996946589)) (node (lf 1810525) (lf 9150666030031676768320) (lf 1810525) (lf 1810525)) (lf 136905775538391))) (node (node (node (lf 9463472261) (lf 70927023792191) (lf 9463472261) (lf 9463472261)) (node (lf 1515685) (lf 1008908582051905594) (lf 1515685) (lf 1515685)) (node (lf 9445602263833815416992) (lf 8855337962174994251806) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638241477)) (node (node (lf 43431850270727) (lf 9482770506747171700960) (lf 43431850270727) (lf 43431850270727)) (node (lf 16174686353) (lf 7896017190651223769104) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 7379535394676855488558) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116)) (node (node (lf 1243022086067339268) (lf 3277107) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 4228358203) (lf 1008906378532012056) (lf 4228358203) (lf 4228358203)) (node (lf 1108007568621101266) (lf 8855301946572114755638) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 8255332403)) (node (node (lf 14966579343) (lf 3211631) (lf 14966579343) (lf 14966579343)) (node (lf 69823350956087) (lf 9371756723147742019612) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523620447) (lf 9150666034429723279432) (lf 8523620447) (lf 8523620447)) (lf 2039929))) (node (node (node (lf 4899086345) (lf 140204578824383) (lf 4899086345) (lf 4899086345)) (node (lf 1342130966965370890) (lf 1080973874818842696) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 13758931077) (lf 7600842279266732589100) (lf 13758931077) (lf 13758931077)) (lf 16577781927)) (node (node (lf 96217938911371) (lf 3326211) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929061901273685835922) (lf 9371864802941729341456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16174932169) (lf 9371846805035894243374) (lf 16174932169) (lf 16174932169)) (lf 110621361574202983892762670)) (node (node (lf 5972959257) (lf 3350935) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078618) (lf 1144024264971190296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103972048137830297584074776) (lf 7896125300132025040954) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 13724936103172250681396)) (node (node (lf 35736342732817) (lf 3211639) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251522628260181950494) (lf 7600977378459460927516) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 9372026965513663807564) (lf 1843297) (lf 1843297)) (lf 141303956283625))) (node (node (node (lf 1155085) (lf 70927023808625) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 864770297587499024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12101532535098123517960) (lf 7527136367765052981292) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 893035)) (node (node (lf 10035244966473436856328) (lf 3457297) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1098981675520925860) (lf 927827290380009496) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1008919579920498832) (lf 9372062977818008420398) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 8855513644349823500462)) (node (node (lf 33537319477261) (lf 3359055) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 1135039055815114776) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827037) (lf 9298059838636526469184) (lf 1827037) (lf 1827037)) (lf 2023543)) (node (node (lf 123705863938193) (lf 3277185) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015642808479) (lf 9298167905236374257692) (lf 105015642808479) (lf 105015642808479)) (node (lf 141302345441441) (lf 9372026976508780085344) (lf 141302345441441) (lf 141302345441441)) (lf 16980598971)))) (node (node (node (node (lf 1335431) (lf 139104664527069) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 837765199141748782) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 9371729702649489375262) (lf 141300197744817) (lf 141300197744817)) (lf 1925315)) (node (node (lf 95118293049477) (lf 141304359002361) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 7084324422609508073488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 9372062976718496792620) (lf 130305886871749) (lf 130305886871749)) (lf 110016382146554406048989228)) (node (node (lf 1728659) (lf 3375401) (lf 1728659) (lf 1728659)) (node (lf 16577388711) (lf 864786790262095896) (lf 16577388711) (lf 16577388711)) (node (lf 134155184259268) (lf 8855446060660679245876) (lf 134155184259268) (lf 134155184259268)) (lf 16175194289)) (node (node (lf 10551960982613777399822) (lf 3228003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7084401006900703232156) (lf 9371720694350722990108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843421) (lf 9372062987713613070400) (lf 1843421) (lf 1843421)) (lf 140204444672183))) (node (node (node (lf 13221798021) (lf 115457138711704186097745982) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 1116999922454822970) (lf 1450121) (lf 1450121)) (node (lf 1613893) (lf 8265069173412979130398) (lf 1613893) (lf 1613893)) (lf 16443547845)) (node (node (lf 43433863667727) (lf 9482770504547611443392) (lf 43433863667727) (lf 43433863667727)) (node (lf 63225610018867) (lf 7084387473004291375120) (lf 63225610018867) (lf 63225610018867)) (node (lf 12322920488879339945998) (lf 9150422825756193669166) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298226494919463764140)) (node (node (lf 14429708435) (lf 3178813) (lf 14429708435) (lf 14429708435)) (node (lf 8254873651) (lf 1116994970222805016) (lf 8254873651) (lf 8254873651)) (node (lf 53332287348761) (lf 8855446061760190873654) (lf 53332287348761) (lf 53332287348761)) (lf 16443662547)) (node (node (lf 18144022470681) (lf 3309935) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576148527) (lf 9297996768450533867548) (lf 34638576148527) (lf 34638576148527)) (node (lf 6375989279) (lf 8855365009061525962828) (lf 6375989279) (lf 6375989279)) (lf 70926621122649))) (node (node (node (lf 13490004101) (lf 140203773386943) (lf 13490004101) (lf 13490004101)) (node (lf 7315234829) (lf 1144024269602144328) (lf 7315234829) (lf 7315234829)) (node (lf 5302198279) (lf 6715425585324827770924) (lf 5302198279) (lf 5302198279)) (lf 7584161865)) (node (node (lf 113811198828687) (lf 3244301) (lf 113811198828687) (lf 113811198828687)) (node (lf 3557187621) (lf 9298086833846011674640) (lf 3557187621) (lf 3557187621)) (node (lf 16174932113) (lf 8265069182209072152622) (lf 16174932113) (lf 16174932113)) (lf 140203907735759)) (node (node (lf 10671595675) (lf 3227973) (lf 10671595675) (lf 10671595675)) (node (lf 33539064504365) (lf 963883575726948376) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711885015) (lf 9371873833230728282170) (lf 16711885015) (lf 16711885015)) (lf 16980549875)) (node (node (lf 53328528744465) (lf 3309943) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200686117051) (lf 9298077833243826683932) (lf 140200686117051) (lf 140200686117051)) (node (lf 12987084341976450695200) (lf 9150548944137946316878) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 136905641107641))) (node (node (node (lf 42333143965709) (lf 70927023743041) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243471) (lf 1116971880478343184) (lf 4228243471) (lf 4228243471)) (node (lf 15638143177) (lf 8855301941074556616748) (lf 15638143177) (lf 15638143177)) (lf 15906726091)) (node (node (lf 88520417992841) (lf 3277077) (lf 88520417992841) (lf 88520417992841)) (node (lf 65425170161715) (lf 1134992876326060056) (lf 65425170161715) (lf 65425170161715)) (node (lf 1080987069563076752) (lf 9150422829054728552500) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1974385)) (node (node (lf 103914654638235) (lf 3211609) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665325) (lf 1144052852273938456) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 8265069192104676802624) (lf 1810587) (lf 1810587)) (lf 69827109511255)) (node (node (lf 1008911880453079196) (lf 89620801110040) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084410014100092207262) (lf 9372026939125384740892) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876645) (lf 9372063014101892137072) (lf 876645) (lf 876645)) (lf 9372081034555501134010))))) (node (node (node (node (node (lf 90119) (lf 68727329366077) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 113260637044760) (lf 1368227) (lf 1368227)) (node (lf 9371806279240076607646) (lf 6715389548831227346974) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1594336947366314084) (lf 1310752) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 81000834017446539126980612) (lf 70926889525345) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 7600761199080276983824) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772278987) (lf 8855364991469339918380) (lf 15772278987) (lf 15772278987)) (lf 62129722712141)) (node (node (lf 9731940489) (lf 3473689) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 864777994168942616) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352197) (lf 8855337974269622157364) (lf 14564352197) (lf 14564352197)) (lf 13577312605488510992432)) (node (node (lf 121508719730829) (lf 3359067) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 8855148809891132719132) (lf 139100906021021) (lf 139100906021021)) (node (lf 1728715) (lf 8855401031261475225664) (lf 1728715) (lf 1728715)) (lf 113039213253971786519593046))) (node (node (node (lf 1335443) (lf 9445872513900345131196) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860477239304) (lf 837768497676632116) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 141300197728417) (lf 8855274911780210950174) (lf 141300197728417) (lf 141300197728417)) (lf 1876069)) (node (node (lf 7526974222789667537028) (lf 141304358969537) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 8264925050528321617936) (lf 11879702673) (lf 11879702673)) (node (lf 15906611405) (lf 7084369475098456277038) (lf 15906611405) (lf 15906611405)) (lf 139104396091621)) (node (node (lf 3557007379) (lf 3244331) (lf 3557007379) (lf 3557007379)) (node (lf 16711622839) (lf 1144009971319816216) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 9298239976024551850036) (lf 135804250415315) (lf 135804250415315)) (lf 17248952553)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808193998979228) (lf 8855220867485170778140) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2072797) (lf 8265069196502723313736) (lf 2072797) (lf 2072797)) (lf 140204310192311))) (node (node (node (lf 319495) (lf 141304358953199) (lf 319495) (lf 319495)) (node (lf 3959808045) (lf 1080969474624847936) (lf 3959808045) (lf 3959808045)) (node (lf 1459221259681832964) (lf 9298239963929923944478) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7986864231)) (node (node (lf 81605370723245044590043142) (lf 3219847) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11289920815357227327506) (lf 9150449830861283524624) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 16040714383) (lf 7896071250339426730030) (lf 16040714383) (lf 16040714383)) (lf 69826438324303)) (node (node (lf 14429905031) (lf 3326269) (lf 14429905031) (lf 14429905031)) (node (lf 138001394393267) (lf 1135012667535654936) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332287234073) (lf 8265006138411358617658) (lf 53332287234073) (lf 53332287234073)) (lf 16846315699)) (node (node (lf 53328528793625) (lf 3178869) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216672799) (lf 9298023790048298139676) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967038159) (lf 9371909871923351961676) (lf 14967038159) (lf 14967038159)) (lf 136905775554777))) (node (node (node (lf 106507) (lf 9445881518900173848766) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 1080987068958376032) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468229559387799624) (lf 7084387488397454164012) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 16712016101)) (node (node (lf 7600842271574581174406) (lf 3211535) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915996995749) (lf 9150666003643397701648) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101173905) (lf 9150593962542034059310) (lf 15101173905) (lf 15101173905)) (lf 131407411798191)) (node (node (lf 12550627475) (lf 3211591) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1144027563506122776) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711950553) (lf 9150666026733141884986) (lf 16711950553) (lf 16711950553)) (lf 16712114405)) (node (node (lf 87046201075363972919820304) (lf 3219847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117039) (lf 9150512887853136592924) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248821471) (lf 9372026966613175435342) (lf 17248821471) (lf 17248821471)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1106053) (lf 139105067245757) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 138549404860440) (lf 11611185285) (lf 11611185285)) (node (lf 70922862583841) (lf 9297933719155262193694) (lf 70922862583841) (lf 70922862583841)) (node (lf 1876163) (lf 1605700) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 70926621089857) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 6420178585559972954128) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 9150593961442522431532) (lf 42336231399437) (lf 42336231399437)) (lf 68727060930637)) (node (node (lf 10805715081) (lf 3178785) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322675) (lf 1116979577059786776) (lf 135802505322675) (lf 135802505322675)) (node (lf 16443482329) (lf 8265069185507607035956) (lf 16443482329) (lf 16443482329)) (lf 132507192107241)) (node (node (lf 8117414157133615939724) (lf 3440993) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 7084324429206577840156) (lf 106115557073053) (lf 106115557073053)) (node (lf 1663131) (lf 9150593972437638709312) (lf 1663131) (lf 1663131)) (lf 113039213253971785714155574))) (node (node (node (lf 106501) (lf 9445872510601273245884) (lf 106501) (lf 106501)) (node (lf 1368201) (lf 878307492667850806) (lf 1368201) (lf 1368201)) (node (lf 9445602264933595545760) (lf 8855301933377975222302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 107598678076773038304034852)) (node (node (lf 7527046286980976582788) (lf 141304224751841) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 9371729694952907980816) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 9297978763947629002798) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573)) (node (node (lf 10182836931263069306884) (lf 3162419) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1116998273120780468) (lf 1116991671687872536) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577667287) (lf 9372080995515052818484) (lf 16577667287) (lf 16577667287)) (lf 7986913395)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 7896017197248293535772) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353181) (lf 8855446071655795523656) (lf 16980353181) (lf 16980353181)) (lf 9150697582724241866934))) (node (node (node (lf 11208351879) (lf 141304358887615) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965370924) (lf 1144019869408149568) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 112713432342661) (lf 6862972516317008347180) (lf 112713432342661) (lf 112713432342661)) (lf 16577798375)) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061901273753084066) (lf 9298059812248247402512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16174932173) (lf 9298023799943902789678) (lf 16174932173) (lf 16174932173)) (lf 110620845065368920025317422)) (node (node (lf 117659959181446) (lf 3277119) (lf 117659959181446) (lf 117659959181446)) (node (lf 1126004373065261234) (lf 1008916274136809496) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12691792317210438467608) (lf 8855337977568157040698) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 66528306159669)) (node (node (lf 18143888220177) (lf 3309941) (lf 18143888220177) (lf 18143888220177)) (node (lf 96114251527134608856891422) (lf 9150485866255372320796) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 14966972575) (lf 9371954907919625748556) (lf 14966972575) (lf 14966972575)) (lf 141303956299961))) (node (node (node (lf 13624254603) (lf 70927023841393) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580074636) (lf 1144046257687216240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1468229559387799558) (lf 9297996777246626889772) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 9150666052579048063176)) (node (node (lf 10035172900632860393480) (lf 3326223) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702859460773) (lf 774704900767711256) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174882961) (lf 9298239972726016966702) (lf 16174882961) (lf 16174882961)) (lf 140203773255855)) (node (node (lf 1946378253) (lf 3342663) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899919622172) (lf 1135030259721961496) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 778333) (lf 9372080998813587701818) (lf 778333) (lf 778333)) (lf 16980549813)) (node (node (lf 123705863954589) (lf 3178881) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911243935) (lf 9371909845535072895004) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101304993) (lf 9372062999808240975958) (lf 15101304993) (lf 15101304993)) (lf 17114833147)))) (node (node (node (node (lf 1597573) (lf 141304224719037) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 878304193461829676) (lf 3691372583) (lf 3691372583)) (node (lf 106115691421857) (lf 8855220868584682405918) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892547) (lf 1998964) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 116061638510497148659564608) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071953480082833550) (lf 9150296708473952649232) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758980293) (lf 9298239971626505338924) (lf 13758980293) (lf 13758980293)) (lf 68726792233005)) (node (node (lf 417811) (lf 3293473) (lf 417811) (lf 417811)) (node (lf 12819292327) (lf 1116987273641295896) (lf 12819292327) (lf 12819292327)) (node (lf 120960776290500) (lf 8265105214304626065460) (lf 120960776290500) (lf 120960776290500)) (lf 16175194345)) (node (node (lf 34636831121423) (lf 3539297) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971885) (lf 8264916049926136627228) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321741) (lf 9298239982621621616704) (lf 6510321741) (lf 6510321741)) (lf 136905775538359))) (node (node (node (lf 13221568645) (lf 70927023726687) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 1080966176089964602) (lf 1351817) (lf 1351817)) (node (lf 1614019) (lf 9150485867354883948574) (lf 1614019) (lf 1614019)) (lf 16443613413)) (node (node (lf 25840603766799) (lf 9482770506747171700928) (lf 25840603766799) (lf 25840603766799)) (node (lf 8855301943827497320592) (lf 8855247882485865283600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731147) (lf 7600896323561772761134) (lf 7449731147) (lf 7449731147)) (lf 9298240007368016167084)) (node (node (lf 1243022086335774724) (lf 3309875) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 4094124083) (lf 864793387331960856) (lf 4094124083) (lf 4094124083)) (node (lf 1777753) (lf 9150449851752004452406) (lf 1777753) (lf 1777753)) (lf 7718199347)) (node (node (lf 14966841503) (lf 3244399) (lf 14966841503) (lf 14966841503)) (node (lf 35738356146207) (lf 7084387479601361141788) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510338079) (lf 9372026963314640552008) (lf 6510338079) (lf 6510338079)) (lf 70926621139061))) (node (node (node (lf 4899151881) (lf 140204310388959) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 1117002669690388552) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108016365787996326)) (node (node (lf 113810124955787) (lf 3350935) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 7896134284241535614992) (lf 1482805) (lf 1482805)) (node (lf 13893181585) (lf 7600977388355065577518) (lf 13893181585) (lf 13893181585)) (lf 140203907735787)) (node (node (lf 5973155865) (lf 3547567) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1008918473160097816) (lf 1548349) (lf 1548349)) (node (lf 12691900407449987383320) (lf 8855355991966666555450) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 13724918087124272316468)) (node (node (lf 53328528777233) (lf 3228023) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405495) (lf 8265060165114212745244) (lf 106115691405495) (lf 106115691405495)) (node (lf 70925010280481) (lf 9298276018015710412876) (lf 70925010280481) (lf 70925010280481)) (lf 141303956283609))) (node (node (node (lf 15944059559941) (lf 70927023808609) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763625100) (lf 927820693310210064) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564270277) (lf 7600923344060025405484) (lf 14564270277) (lf 14564270277)) (lf 909419)) (node (node (lf 88520417992845) (lf 3178773) (lf 88520417992845) (lf 88520417992845)) (node (lf 1499191) (lf 963856087935844376) (lf 1499191) (lf 1499191)) (node (lf 1080977173958426768) (lf 9372080992216517935150) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 9372026984762365821102)) (node (node (lf 4093878285) (lf 3342675) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187757) (lf 1144046255204073496) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810643) (lf 9371846814931498893376) (lf 1810643) (lf 1810643)) (lf 69827109511283)) (node (node (lf 123708011454621) (lf 89619861536784) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833775) (lf 9371954881531346681884) (lf 140200551833775) (lf 140200551833775)) (node (lf 17248821409) (lf 9372063005305799114848) (lf 17248821409) (lf 17248821409)) (lf 17114816755)))) (node (node (node (node (lf 1597575) (lf 139104664527037) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744801) (lf 7084360459103108497438) (lf 141300197744801) (lf 141300197744801)) (lf 1925283)) (node (node (lf 112710479093893) (lf 141304359002353) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 8855211853688846254096) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 6862999539014284247086) (lf 112713566560397) (lf 112713566560397)) (lf 110016824881924623630434348)) (node (node (lf 12013756563) (lf 3424553) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 927837185984806936) (lf 3825655833) (lf 3825655833)) (node (lf 134155184308420) (lf 9150593965840568942644) (lf 134155184308420) (lf 134155184308420)) (lf 16175177961)) (node (node (lf 10805829787) (lf 3260771) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401697964) (lf 6862972507520915324956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305037) (lf 9372081002112122585152) (lf 15101305037) (lf 15101305037)) (lf 136905775440087))) (node (node (node (lf 882795696314450053) (lf 115457138711701987074490430) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1908913) (lf 1135009371618508858) (lf 1908913) (lf 1908913)) (node (lf 55530505183301) (lf 8855364983772758523934) (lf 55530505183301) (lf 55530505183301)) (lf 16443547813)) (node (node (lf 81604190059559036492267526) (lf 9482761497348356702400) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 63225878454323) (lf 8855274904083629555728) (lf 63225878454323) (lf 63225878454323)) (node (lf 16040714443) (lf 9297996778346138517550) (lf 16040714443) (lf 16040714443)) (lf 9298240007367613317292)) (node (node (lf 14429905043) (lf 3195197) (lf 14429905043) (lf 14429905043)) (node (lf 105016045559987) (lf 900825483422728216) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882121) (lf 9298167919530025418806) (lf 66526426882121) (lf 66526426882121)) (lf 16443662515)) (node (node (lf 18144022470673) (lf 3342703) (lf 18144022470673) (lf 18144022470673)) (node (lf 34638576148511) (lf 9371783744745506291740) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321431) (lf 9298086866831360507980) (lf 15101321431) (lf 15101321431)) (lf 113643749955258445145505848))) (node (node (node (lf 13490069641) (lf 9445881521099734106334) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723149) (lf 1117004868713644108) (lf 59927477723149) (lf 59927477723149)) (node (lf 6912925769) (lf 7084360466799689891884) (lf 6912925769) (lf 6912925769)) (lf 8121032777)) (node (node (lf 6420178585566483398790) (lf 3260685) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852171315) (lf 9298122862643030704144) (lf 7852171315) (lf 7852171315)) (node (lf 15101173961) (lf 8855364992568851546158) (lf 15101173961) (lf 15101173961)) (lf 140203907735727)) (node (node (lf 10537361555) (lf 3260741) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 1008919572671741976) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509769) (lf 8855401027962940342330) (lf 123709622509769) (lf 123709622509769)) (lf 139104664576181)) (node (node (lf 53330676293657) (lf 3342711) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372719) (lf 9371864809538799108124) (lf 106115691372719) (lf 106115691372719)) (node (lf 12987084341976450662432) (lf 8855446074954330406990) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 141303956054201))) (node (node (node (lf 42334217707533) (lf 70927023611969) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 6346382602065745772560) (lf 7449600047) (lf 7449600047)) (node (lf 14564270217) (lf 9150449846254446313516) (lf 14564270217) (lf 14564270217)) (lf 16846282987)) (node (node (lf 9731956873) (lf 3293461) (lf 9731956873) (lf 9731956873)) (node (lf 11437512781245968695334) (lf 1144000075715018776) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1522279351986053138) (lf 9150449850652492824628) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 70926084202605)) (node (node (lf 103914386186381) (lf 3227993) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 6420178592157042720796) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827027) (lf 8855365002464456196160) (lf 1827027) (lf 1827027)) (lf 69827109511223)) (node (node (lf 8265006124671624773776) (lf 95668450738200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548590) (lf 9298275991627431346204) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 942181) (lf 9372081028500401651824) (lf 942181) (lf 942181)) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p486114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641b186250b8635445e783f307da0fc40fa8c3708232b6c3748b0e87ef386c447887d1c16104c703840d1c1a056c5398d2d06b20d8c6b68c0102c207bc0fa8c4b09a62b6c0ccc3eb06a6046c168415b9c36104c703840d1c1a10442e184d309da28ec6898ab900a62a5c61183f70b7a02e40ad8198952f06a41fd8e050176328251dc5c31c36104c703840d1c1a0d641b183f714760fcc1f88c41152e306451ec0e50176381251dcbbb03de30a21fbc19515b60fdc1f88a3b147a18943758b0f829a1e9442f4adb832a03947028b0f15b602f45554b0f816e02e46704a7d9c36223c43e840d1c1a2d445978b7b06b22cf426984ed07e60fc40728b6314fa2c3c05c8e04833303cc0cc88f113d6242a0a6c14d00360542056c0ad1c0524be49789e512793dce70686f10dee19347b94daf90e221bc6d74f77832a06cc0d28e051c0e019407680c09eeb087432b4f738de2194c14382449ee317f47b7c06704a53db617e87889ed70aac21a4f6987d20f8c0a44e2987b63832090c11f0242164a002c0050e620b7c7144f6784121cfc3124f6581863d8e47388c7124a094249cc8d712713d8610386249ebf256c7aec9e712f93d6e20c8e0c909f213c70a4f599d9a25624e5c8cb13961d627abc9ab1eab27644e54f5391ae23ba7a8cf390ead3b0e49788c31d853d3e46788ea9e533ca4163449f893e380a7a6ce031c0a01ac0524f4b8de23852760cec1125d3d2646589cb0ea13d1e49788c31e8b271c3ab4f4384a624b646b892c9e8334f43ce8df09e7f24944f389b48fcb082470447e18fc2090c3f24f27868620447934f3d81c2381279dc7511e73257c4dd89cc9d9b230c49747458e8a3b3279bc9d912653cd64758f339376253a798c0031e5f19d412d82529ddf3bbc4e94f2d919e26b2794cf2904a53cae46789289e5324cc4ec89269e4f1d0433d87fc9e4b09741284e758cee39d2729c2091ca53c8e19b82529e33097434e4e299c523c641614f218cea09741294f1f84fe095278ec7390f861eaa78dc80705b61d6278cc9351376267a78bc27d019103de07b8e049e2b201412d86a09e271bec26786f29e2318b42204f0f8e5e1ee43c34e878e5e3a1a781c64900023c0c23740e7898e1c640734f0d8cee0942073c6510df10396072801901cd23864c588e09e1719dc12c82509e13248c4f289a69307234c4c14f0784fe383245dc8bb1c353c1645e8e1a9e071b2c75ecebd12d13c0600f899a9dff27944b24efd8566091277dc7131c251f1e3e38e109df327944724ef78502030a77ac6290c0d213e4278e0c9de718e47094ef192da181c46989a09ddf230c776c9c70ea13bae324846a9dd326f4773c4bb1d913b9621b849f00de122a771c8e91dc327644b44edf81861b4476ec8ed131626f276dc7451c113b6634e869904ae1ffc1d34ed78bae155a76ac8e70976030a75dc4370e5a1cc475d4ecf80063b3a769c33104a93b463a28ea90f653b3e33b82549d9b0c3c3d94ecb90623b2632486d49d773aec70b4ec78f663862762c21f04893b0e4e387589d8327944e34ebf93ae3af64ec89b69d7718f43124eb985ae0b0a75bc72f0eb13a563288e949d6b19d43034eb38f6a148421b84570ac6154c7084eb18006095c13682530cea384a757c72f0c523ab6463899b0c0d3aae25d8e149d5319142354ea7821612940534ea593ce24c2751c2531d43236474fc9e512453a761408c509d333a644954e9b866e39d274cc0c31d2f234c4764e9590b21bea749c2810d9d39fe08b82d91cfd3a4608b82d906660b12747c27d1d1b01a40644e8b8bfe17ec29187909d1324944f388e69d0f1ee43c64e8584ae0942741c9e712493a062ff8331067e382416f82c49bc717fc1d383a305ae0cc419f8de29cff17fc73ec337058904e609c80050265107e20f8e068f9b1f3470c4e7b8cf21c4435b4e79809a38126f1c2c51c11235646b88d497cb2f945f3888117d137862378ddf8a4215b26bfcd7f1bbe37844478d7c9bbf22344498d809aff378c6ef88911afd39de1668e089ceb09641294e6d9cda3852739c259010539c64ed8e6f937625aa202c4051c1939b633c87110ded17d62fa8e069cd711ac734c925003f279c4b3401d803e00743288e52895f12bc7014e6785ca0bac1224c5d8f6e1e1a626c02f0019301e6268c5d180e0edc1ba8c629ccb17f412b826d04a6019c7014e63881a200c1b54e6186720b1a72fc01f001e11dc25184569cbb00c471d849312c6022c471c8d711c5396e32884c70e261bd272cc6370e42204c35b4e5782e204c272ac5f7084e080a729c7450c4939463ff86a09c9f12ac39084f89c9b1ce431b86249c9725642204e49805a111a723c5591c21391633b86069c8700ec0b88e028f171e2c301878e9c831ffc3a887550c520b8440dce131036382a71fc04508d538f623884771c22192c022852308d938ee01884930c56111271cc5fb0c021a8271bc5ff0c0a1a8271ac30d0236054a719c67704fe0cd412c824e9c631d1410482d506261d1416a82d306060b9c1224e2f81f613e2716c6771c5709fc36a4e298e62181a713c04d0206068c0704e2586620ccc704831502360b52711c27f066a093a046c25f02ee022604480030119031e07580fb021638147038283032e03160628007018d388624684931c3f13e470ec0fb1c05) (ReplayFast.packedGroup 6 0x1dc470982d30cea2dee7048b598e66181a5a8c6270c16182470b86430e5e391470a87130de12cf62b28480851b214c28f860d0c1618241468e190f521eac51c821907d61bc427c8e2f054e0a6a146c28d10a6147c01d860b0c12004c0078b3b14be28e43b686f1116a38544198e1a96772cb470683eb029d2cb63058609107620d4516ce15145a386a146c33110a6147c13d803b1c1e189c0168471088e256446189490cd2182c3048039006a2cb437882a914721c4c321877115b2383414683eb07b20cbc1224ad98026003c56c8b2f832a052a51cc03b002214042ad85170b5228e2596c51f0c1a182401d80111c2a2cb470c87a90f5614042ad821907d6145c2d480ab054e03ec14d4b2d90a6147c13d803b1c1e189c0168471088e256446189b312ca25240088647161e14042ad8a5f0a2e18dc3b685a91c2602ac33984ef0d9a22d437f8e1a961f191c198827b08e200440078ab91c0a03ec070819515b20fbe1f78e0c95b3004c00783d5159b0bdc0a74ab9897638fa54bc8330da929ce1ec8e0c90a700d401d866914b2383c313802d08e2111c4ac88c312ca23044298a730ad2298625a84c714aa3812429c035007612d428f827b1c1e189c0168471088e256446189b31332385433b88531c323b2c3348a590c1a182453985690f51214e33b84b50c4e191c36a86cf1c8a20c441986fd0e5e29cc70d8e170ad215943b688b48a3f00ec7078627005a11c42238959118626cc4cc8965118219a4306860b0c1200d4008800f0a3e298452c8a730ad21ea470c88530c96135435586f30f06391470a4a7d86020c441224a738cd21202536c6470da9298628f860b0022182401d86fb1c2a295c280855b14be145c70886370eda1d9c2d4859d1c2602ac27780fb021622d47028e071c360a0437f85d719c9295e01d8e0f0c4e00b4238844712b2230c4b288c10cd200e401a80130022003c240856914d9147e008803b1c1e189c0168471088e25644618965118219a401c80350026003c28f86430ece295c5308a6d94da381407d80e294db182c304804500d2295400684bb022e3854704814f0dea0c04188871d0489298652b803b0cd200e428f86430ee21db430580111c2619d47078627005a11c422389591186248c30485010ab6145c2d480ab09de03ec37a8e051c2a01a4140825504a20cc412d83a51c15295e334803b006a295c52cc55b0901295e01d86690072147c3218767002220c47078627005a11c42238959118626cc4b288c1001e214e23884d714ad15de70c88531c19147e4188a588a37147c2bb851a94bf14042ad851a94b300ec7078627005a11c42238959118626cc4b288c10cd2182c30480350022003c240855b0ad2159452f84d709de03ec37a8a591c09297e52b80e309f238143898a599d56295252bc4b514aa381426380df1c2a192471681b31c1929563068609008a01a4235800d0c96045c529ce191c120c543d74a3d8cd219ac35c4a3b8b4e16a435d8a3989de02aa31cc03b0c72115a35fc069050219dc76f41939c1609b47014189832615f40c446bb8d7e182c35d40db8026008405240d581b60354015404d809a01ac01542cd861a0b323d8c6130c361ea23d6c7ad0c2a1ec2516c7190de1229e31584931e311aae25a846708d2192402286a59c2a131c70244978ba217240a64411890a17342c943ed8af615d4432865110c50f2619688a708590ee639f877286b30d641dc8bab076e2e221dcc3b907762dfa1accbc917420f245c04209886e125c260848a83330c3c167415b8412047c0b082d2812f18ac709862d1c2e207c40986a50d661aac406881d087a189c04b8e1b1c16104c703840d1c1a1dbc3b1875d02b6066443e888f1bb2297c6868a610b860d641b186251ab22f6c1f983ed07e207d42088c3a8333386c0ad8e0b081a38346858b591ba20d641b188791aae2f646ea83f307da06642a58a2b9c2215640a6415b82b637444488dc882b7223c4498dca812f18ac709862d1c2e204c70d881f1c16104c703840d1c1a1a94355880d103a10f42048627087e1dbc3b1875d02b628ac43e888f112637dc68f835906c6358c04b8bf29457382c2098e07081a383420483f71456224468e835906c6358404b8bf09457382c2048d2506b20d8c6b38bf9012f0fcc0b08201012e06421fbc35b1bfa21fc6f8435b912221e46fa415b9c16386c1fb815b14560d641b1835b033235ac43c8d669457349443c8d288333386c70584131c0e07bc0cc435b97fa21e45fc41999c16056c70d84131c0e103470681f502c20d6c6228db50332134c56d419994da06621adc87916ee36dc2b28e110a8637b4280851682b7386c2098e07081a38340ad8a2b06b60fcc1f88c21186a305c1b184d3170e30fc0fa8a3d15290d6e51681ef14722ec41ad8cfa94730d641b18bb8945b30841ac8c269457386c2098e07081a383451d8a530aca38443dd84ed1c3202dc1f88a3906b228ac5968a2d0a8618943d28d18947328dc51c8b3b0c4a150c3d28d5e816f06540728e05016e2aa405e8ad8816f02e405b8cde94a70654683835906c6353c5e683f103ea334c0728acd016e381251dc1950b86386c2068e0d09a6294c6838a5506b218946a786e907da2c3a0adcb7302b636d21fbce1b1c16104c703840d1c1a21f44478a7d07ee342452c8a571b72)) (q (ReplayFast.packedGroup 6 0x192425d8283018e3b7436748539c0e175c43b8e110ada2c445be85cb07d205940dc46a789e6077c33286a70976385438c87131c36384c321877110a62e6c5ff8bf510ee22446018bc70dbe2cec123827d177a0f74706485390a6220c5cb869717ad214e5cc869717b51a9e5f38be317aa2e4c5f486971106147e70987211c35077e332876d0d4e190a0ecc28d001e00ec01c80130ece199c28d86430aba159c25584f309ea1a9c39087130e4a024407d810b1c3638547028e07097607645f18be915ea077c0e3887117862e144298bea83b3381c70d851f16be2d940ec81c110e22d045858b6710a70cb41f484328a3f381c0e98129037a07446878c3d1afa0cac0a783e108650756146803b0072024c050851f09ee1994321876700760a3428f80390126028427b86650c861dc43b684f506c602744298a5714b222cc2fb88a91af6381c5f081d515ad296604980a109ee0abc27a809d0076004c008800f1c361cac52c8be710da22145f58bc30dbe038c5d18e0504fa3da47064a599c36383c52c8e1108e634140948b4a94b317cc7038a59039e04a45594a598022003c5b18a7710da22140df8b6716822c2c36f83e901c62c7c706827d1c09295e5f48d1502522d92454c60d0c1222a42f887a91c22148c70c485380760a3428f8039012602840078011005a383c313860904ae384c27b86650c861dc43b682af09ea0d8c04e860d002a004c138867510a611cc22c8e110bc617cc2f88e071c361cac52c8a5701c60a4436f8e0d0f52386441a8bef039e2daa52bce0514ae249c46588c9170e045c704814b05a60d1419f81b894b32ad4544812914f1214e70986750076383c016844712b2230c460892310a638145c38a571562049c54248539c2619d4008800f01c6214c13d872b049e22cc19883a094af01a405d825090a700540098011001e038c148827b1c1a297c127451f8142024c35484f686c714041b1855909e90d8e28b859d09e90a3601d80350cd2296414680a1012600ec28f8e0f0c4e00b4238844712b2230c4d989650cd218343048039006a00440078a571c2a0d8c59e84f90dfa1aa41578e130c861cac55c86490ce61db470280e301c209ec36688310f5222e470c83e5165a38321b1ca571c2a0a3412b803b0a3e383c313802d08e2111c4ae88cb1356256446189b3124619a43068039002a004c1b18e130c8619cc3b6877109aa134c4298bb91c3622fc1bb841905a638347048bbb84fe0ce41274bb98ce612d428f860d0c121bfc32486cb106220cc5a8c7a91c31214e7098e1504ae189c70588531472386a429c03910a528e633986ff100a1a6a429c8bf055609c21b1ca571c2a0a3404e80930076147c7078627005a11c4223895f119e27344ae88cb128225644618999129200e400a80130c6e09b413286a90d5e385c28d8e0b0aca0b841b18e1b116a173442988bf116a183430487af1082212c51c832503f610aa1b1ce0b1c2e189c306860910060d8c3ac82f50e5e0c8c56cc7af1c3129862be858b0a39295e01d8a570a3e383c313802d08e2111c4ac88c312ca23042388a6087b70b64162436386c63484695888d09aa349a1b1c86b06ae095c16c8e0905a20b4c1988ad902e604a41b18e07168e07ec15583db064a10b256ccbf517fe22441b74a5795b2295a59dcb25194604a45d44ad9851a02840498035007619a459e84f90d52384c12b8e0f0c4e00b4238844712b2230c491827b15b20cc4587c675049d2b6601d851f051a028404980350cd22cf427c86df0072383c313802d08e2111c4ac88c3133200540098b50851b00ec7078627005a11c422389591186252449186690c1a182c3048039002a004c14685a5013e12ac26584e11c26190c3b68771165e2c3c37886f504f62b6416983a51c12382c33a833704b6093a56cc27b10620cc41f88ad91c192c3e146803b0b4a2cbc5878e14965f14042ad8516961f00ec3348039051a12ac32187710eda384c27084cb09be025428f8e0f0c4e00b4238844712b2230c4d9899912ca25243068609002a004c008800f14ae2ae43248e0501c22cbc3d48b511c322cec5874b2f832a09ec3398015002620c41fd86cd1c1a1bfc70d88bf08120f4452fc331067228ee1698e089473065470a883105ee0fe4706886504fe22fc20483d291cb191c72248539c32191c3978e44851b00ec146851f8ad21d9c28d428d851a003c01a803b0cd2214c59e851f1c1e189c0168471088e2564461896511ca00e40088a390c86297c51d851d0afe16245978e2f01f61b7c39080e107f62192597c27b0026003c70280451572385438984f901d601a459780be9573192455c4a398c6e384c146800f006a00ec304866910a62cf428f827b1c1e189c0168471088e256446189230c1a004433a8bb906621fec1f8825500d2381471780fb05521b7c51c80e1052a174410c87af10d12ee631b8e130cea1dc44188035007619a44298b3d0a3e09ec7078627005a11c42238959118626cc460860d002a004c1698e09022e2e1c7028e2f0dfa1b7c70a8bb18c921b325c3c04500d20032146c035007619a44298b3d1c1e189c0168471088e256c463897d12b2230c4cc8039002a004c1468b510a42156c52f8a391c221db427c88b50216386c70385d716ff05542a74b518cd2189c30686090f5238643258b510c6e) (q (ReplayFast.packedGroup 6 0x384428b8e0708e616242c5850102aa153c2918e190f5e0c5418d8e0906aa383419c8b3881c30f5c31b8e130cea00b401d8e0f0c4e0a340078095002e0e944ac88c31366004437e87191c2a192407080e31c0a12ec74940e18076383c313828d0c12003c00b87191c2a19240168095074a256446189991c8a1ca437e83d70c6e384c33a89b303be0764008827b0d9e1b3425d88311c0a03840ea84e511720f947068295165a08641b1cf1d1c310756418802d0076383c313828d0c12025400b83a512b6231c4be81d903aa183400880ab09ea0d8c0f785d50be21ea44548e071c2238640aa84730eee15521d2c449088e123423984f5013f17c4708401787ae077c04a81d903aa0a34007803b007200d401680150026004400b84f5013e126c31387710c6e384c70d84fb09ea1234707844912ba232c4d58a7912b2230c4b288c10b4a1bf4319860d0c121bc428487b3074a0b444558e08874b386c31983dd0d46382c1d383a5064a05940fd84328f6718dc31986271c26386c2468a790e561bf430586090f661a8c70583a7074a0c9452c82450ff6086478946a38c6e384c313880504b61a8a53cc2b30e3a0e9c70a8e0b100a0c2a3d9c60d05a2382470986090e5629e42c98a891c32214429787b295132664313864b0e663ad2455c117029206b44554a798a5a15b253bc3a71c151bc627a85a509f6386c7078e110a2e11cc2c4858b0a021bc42eb8e071c4e381455c8e150e3a053c1018a5987ba0c942168245074a0c441aa46f19b6236cc3dd88851c3235c43d78309063a3bf200bce1b07ae1dc40ef809503aa003c01d80130b3a005c70885170afe14042fc86f11c1a06940a546f18c4e00ec70784731c9225644618965129200447138e05157238540088e271c0a182c3048013001e053c0a582f7032a07bc0f980ab074e139470586f104fa103441883d2802f167470d83d70c6e384c3b8863303be02540ec81d5051a003c313803b1c1e00e401a802d002614242f985590bc6005c27b848d013e126c224895912ba230c4658949135629642c9814b02ca0e947058a5f8cea3c5252cc013001e053c0a582f714b20f741f083f5056d29660ca85911c0e18343058011001e38340dc840f01c609ec1e983cb10620cc43fe4017807200d400884e5002e02aa455cb871c09005e00880170c16122c7038e1b1c2618343048013001e053c0a5815d0b260634455872b07ba38340dc840f01c60a3c36f82450f520c9470c8b2d1b3e35e434b8c829157004400782b305520e7c071834303710f5e04a828d0076146c45585f107ad22ae01d803909f613d433284ab0c850f5e70d803b0a36385c0ef809503b20a34304800f0c1a00e401a8013002216742f985590bc6147470385890b160f5c33286430e261c9470a814f02960f7470681b910ca103c41c80e30f52086470c82450f6e0c946ce43dd862e0c1412243d789ee027c2558e1310020f5c1ee845917a22b3c0e78b5287bb2b745f281cf16c90f5e56f8bed039e2da2185c6730dfe1a620efc095051a00ec01c85a70eda077c28d851d09ee13ec2f885890956209204ac1d903aa0a34313860d007600e401a802d002a004c0488095021a03ec0858e051c0e01141eb859d09e20f743ff876d1c2e146c28e85e30be216242c58e1b1052209431888ab14b20b5c1c0806914be382471882e305aa386412287b7061638340dc8863032e2cb46254a5f8e621c8608b872094b30e741988a59067e295c7044a599c0e381470681b9081e065c5838c1f02522e0252bc731022e0b7c3ac8ec1058922ae3ff86270c1a0e341bd885385a638243d5c0690e62045c16f87218eb21afe00689c70d4f279446043dd8b3a381c702860b0c12383c35d83dd0d4e382c35f85e70be2106470885171c1a11cc0aa858b032e06e458446bf8d76384c7028e1b0d7e385425d86ff1b7a321c34b8de48d7f182c30486f10dea0f9c219822d05251a9e35d8e1302e61a9c70d880517f62e6c3498bdc8d4f17c44558e110de211cc70a84bb17950f767098e0f07ba0e9c70581730d4e386c2f88e1108e62e445e8869117991a9e4028413178d0f767098e050ee2385c28d86430be208c41218e1b05ea0bcc40083a3067e0a4c706827d081e333a1ebc28d01f63814022810b1c0e025404880eb03b2075401d803909e61bf40ef86a702e6382c1ee86370e421c4c70d8e1509760f5c1d383a30d7e38342078d7d1b06220c6c046bf8c1a182419f82f30d7e0c8c418883307b31eac70c43d7851a025427983dd0e26385401d86370a361c840858e07002a00e40ea81d9012203ec70286a702e6382c0ef8665021a183401a801307ae0e94194824508660bcc18582d487af03ec70284bb0c920114086828d0c1200e401a8015001e15b4290846f12d2232c47480c71c1a10541ec83d71d890f760858e07002200e401d828d002e07540ec8091012a03ec70286a702e6382c27981df0cca182c245810d1c1e384c3218771074a0e9c52b8e1b0e56214c1ee8433045a29640e98883162e1a5c5ad4a599c0a38340cb8a591c2211cc0aa8b4e94b33834702850f0a1215b452c85c90dbe1fec2c9816504fa305252cc60b0c120a4c37d43dd8c1618241ec83dd0df5214e4298d2102522dba429ce070382074c4298b7894af1bf407d8e050e32106470a8e0d0ce6) (ReplayFast.packedGroup 6 0x99427e809501561aec2f8851d0ffe16244148399070e214a0eac57503a91ebe08b873105be0b0a3d4c8d712011d9e1688013001e053a297c2d705be0e9a168c03b012218dc280851d0b4e12c40ef8017051a004416886a909ba0252168c8cf0d75024600b86270c1a182401d8e0f007200b43b382d10c963864048852f0f5d024600b82d10c963864313803b1c1e00b4048852f8a421dc423984c78a5e3842048c01701220b443258e19098e3814261803900761d9c25a828d0c1a182401a80110f521bbc42388591c3638344618e110ada167426d84cd0be623ac70348c38c4e00ec707802d08e6111c4ac88c31182259452a4771888e1ecc3554665862a3822168c6651c320b4401d8e0f002e02440168627096a131c7028045115211cc70884c300721d9c146860d0c1200d400887710b3a136c26685f303be17c470387a91c361bbc42c8e0d11d7103c47581b9062a0c2418e858b02ba0594704851d015618cc122827d06720aac65948eb8026003c0a547718076383c0168627008a22a42398e110a5e15b2332c2d1002e024431384b5098e38140228e130c1a005400986650a4211bc4b388c7124a266c33a806916b2181c704872f061a385c706877104fa3b4c16946658cca00ec7078017012200b431384b5098e381402288a908e6384401c8767051a15b2467c093014213f2332c77505a200ec7078017012200b431384b5098e381402288a908e63844261860b0c12004c00784d90be6077c2f8814b032a19944a788cf11d622d4379827b1d1922d61fc88630b2206e2332c2f70c16182433283f507f21bca332c1951c36381c3ba860b0c1238340dc8835081e16441e9886304f61bca168c03b0026003c16881df029d0b46016803b0c1a189c146801700721d9c04888b51c1e12d42638e05008a22a42398e11002a004c47684fd0cca190c3b882d11c12045c6ef846f12ce231c4628b8691db00b401d8627051a005c01c87670122383c25a84c71c0a011445484731c2212342248959118625946f048d392b2112245ac03b1c1e005c048802d0c4e12d42638e05008a22a42398e1100721d9c3068609002a004c00780eb116a386429787ae916b384c25a80450cea01a445a899b118e239c4b380c108de065420c48b58c4e18343038b590e5e382470b877105a11066290815281c321ec43a8dcb0d26323a048c0e1007602440ef85211c2a005c25a828d0c4e383c01c802d002a004c007864903b211cc708852f1c32052420c846f008a381407d81b31c1a20ec45a848d0892256446188cb936638b245ace130ce6189c30684fd115619943658643136a1dc446382d113362dea20cc0910076383c0168627002e12d42908e150c9207642398e110a5e386407081df0a02384c339828d0c1a00e400a801312ca259c46188c712b2266c2248b59091a382416887710c86147433286f101f613f20ecc4470f66119a070c03b0122077c00b85c70a020a3401c80350022076428d85170c6612a420c809509fa0abc0708534883303ec37841d9812214042908e15002e12d401d8039006a19240ec810d01f6381437880450a3a11bc319896907ba232c70688e9018d076670a80910c9214bc70c81450076077c00b85c70a021484709867300721d9c25a828d0c4e383c01a802d0022003c0ec848d0b4a126c26784490a3a13244ac876d01be230c13d89b30d9e1b5437f883107af22d470d41d98c9219cc31384fd115619940ec86cb107620cc7068e1b0e520f720ecc9b5136e231c465899b12d22d642378e09008a0c441808e05048a0aa406f40919c263854339803900761d9c00b828d0c4e18343048e0f005a004c007864901220f5c4d989b51372230c46388cf12b2266c4a78449088e12342398e1103b2173420c8e0916b238643d782f7063638344188e150026003c2b6814b0be617c40ca8e071c36103c45ec27f07a510663b38419029e0c542b685f110cd076670988ab0ce61d9c313860d0c121ea470c8b591c121064706883b0ada13646fe81d91bd91066186814e87af024470a8609001e19247098673007200ec3b38017096a183400983d71c0a106436a88310f52386441d8e0d0366052a20cc00f1c2a004413d80df03663c1a1ebce15050200ec707828d005a189c00b84b51c2a192402288a908e6384405886f10122384c33980390ece1b3c36a86fd0dfe22ac4188e1b0936133445a84c90eda0752048ce150c1219247098673007200ec3b38017096a189c30684d109ba03ec26d8e050de20a0452c87a91c32024436786d50dfe20ec70d8e0d116a22f43b684190a3a16244164091812603ec7028091001e26d44de88c711a6266c47680c707ae38340ca8e3516f5296670a809301f638141408017001e1bc4086809109a2192425a803b007200d400988310b9a1b5426489bd0b0e234c28e88ed0c66031c1eb8e0d032a0f740a947678ece199c32148ab8dfa1bfc27e85f11c3522a6223846b0f673bfc4ac4777900e295a378c5750af21322351cecd11ed15662b68e108aab01a412843d7802202ac14080eb01890d2e704834b1c190e9e1688e0883bf167428085590a2d07663bc860683ab15fc28e40e186120c7412240958b5216940554017805a00ec7078627051a182404a8017074a256c463897d03b2183407084f709f616942ea85f10bee)))) (q (q (ReplayFast.packedGroup 6 0x20b634283570e9a20b2259c43d00ea1a1425941f583ea381a067c0cf1c0903360668e04822702c403a81bb022503f670380fd1c09043e0878e068137026c701410b9c0e042c7014b119c3a3812083c1071c0503fe07f8e04880310047064407880e38320c7c07506ae06ec0c7435186ae0ea41a8435587520ae41aa434d85720ea41ab834c832301d41ab8190831b0d5c0dd818c8e971dd415c874d0e951a0e34286c10d051ba63748e148dbb1b7470a46ef8dde385206ec0dd1c091b863708e148ddb1bb470a44c98d8202c426440d181a2381206bc0d71c09034e0698e048983130470244c5898a3812071c0e31c090b5616a8e08859f0b3c704440388063832584ce1b1cda384a379c6f31c291bde37b8e148df71bec70a46f98df23852072c0e51c09031e0638e028ad315a470847638ec6385a285ce170a16383a28bc537087a145a3aec75d1c2d1db63b68e168a1f385c2878e108a27385c2898e0e8a0f38442838e0e8a1b38442868e0e8a3714dc3a6843d0a3514763a6843d0a3914563a6843d0a6e1452229c4531c1d142670b85091c211dbe3b78e1688a3114470745119c2e38442888e0e8f5b1eb470c47a78f4e38623cbc7971c311e763ce8e1886130c2470c43f987f23832183ce19060e3832182c3051c190c36706830d1c110c6670c83191c190fd61fa8e0c87d70fac70643df87be383245bc8b71c352b7e7208e1a8353383470381a91c090a467068e1505223812027c04f1c0901260248e0485e30ae41ab82f085e71d3415c82f284df01d41ab826e807f10f403a803e8853386c2148e06883b386c20e8e0c8e531ca470d47239c361c8c70944239c16108c70342899c2a0a2470241019c0e040470242879c1a0a1c70a471d8e3a3852392c7251c25042670381091c0504460888e06820b041470240f99c0603e470244259c361094705410d821a380a142ce0d050a381245cc8b91c351dce3b98e1695bb386c70a8e7b1c250e8e1d18e0a87430e84705439f873e382a35bc6b71c251af635e8e1295af382c6f18e0c8d671acc70942619c16098470142699c1609a470942639c26098c70542659c26099470142679c16099c701426b9c0609ac70941938326384a138c68506ae09c23afc75f1c2d0b9e70482e71c150ba67058e1705d23822568ce171cce38223b5c76b1c2d0e061c08e0a872f0e5c70543998732382a1c5c38b1c150bd61ab874d05e90dfe1bf8e0a872b0e5470543898712382a1bec37d1c150b261648e088837381c20d8e0c81ef381c07b8e0283db07b470341819c16380c0c08e068bdf17bc70345f79c3617dc70345f39c0e17cc70841039c0e040c7024acf9c0e389c7024ab59c16386c72a8e068fcf14dc3a687750fcd2ace70c8e0b1c623822321c74d0d0a10f432144818a6e10f424045198e9a14dc28c445788ae383a327c64f1c31194670a86511c31195632a8e188ca7194c70a47399c2e1ce470c46658cca3862558cedb1c31216670c8e0d10b2385200ece151c32007470444c7898e386218dce0d063638623e3ce170f8e38621a2ce0b068a3822171ce0b05c63822180c3011c110c3e70c8e0d061e382219fce0b1c120cfc706411b82363822544ce0d1c6a382237ac6f51c291ad635a8e128d771aec70946b98d72384a53cce1f1c0929667108e048897112c70744ad9c1e12b4701449f893e383a24ece0f093a384a251ce0f0946384a047c08f1c0512c670184b11c25129e2538e128933126470940a38146380a358c6b11c251ab63568e128143028470144a19c261284701449b8936380a255ce130956380a257ce0f095e384a226c44d1c1d129670784a51c0509e6342807506ae09e213bc68500ea0d5c13b427580ea1a141ab827490cf21ac36087750752219a32bc6c10eea195a480cef31c1d00de01b8e0e889f113c707445588aa383a476ce431c1d18f670b863d1c1d10de21b8e0e91d7383c7088e5f1c25235e7098e051c32396c70a48cf9c4a3862169c73f002a004c198833505a60ba470548c78c8e22aa461cad116aa073c5e948ab907638b23b3c8071d6d17c623985230ee10c5627e84f908e212d445440fb907603ec70282830c9612ec36a8edd018d0c4e10c8294851b1bf42f888ab09e612d4063426d8c8e20ec36640df84f6025606f8e04812301a417b840d04fa093449288c712960f3441a83151c31005e01d802d0022183414680910c6e18c470b851b0ece0bdc255801701f609b4055816d0e26382418980950e4a14742c58852862700b417b816d0e26382401c803514f90c0e18183130489214e25588c30d751c4e08b82df0f5e1aa6351813685a3279447b426d895618dc70b809d04da099435486af1c1613f42f885f31c36381c401841302e62f1c1928434802f00ec048863703aa005c70282d109921bc42c3851c85a31d9c01d80910c6e146c70b828d00721c4c42982d1013a233c13686af0be217cc7058e1b1c0e0b844018173176615b619182f485a3024438984ab05a21d9c17b803b0c6e146c70b8631002e0a34313860d0c16182435d87ff0b4e14742c5856d1c121cc416f8ec30f5d15b601c80351186136c2b68327048a0c4c10c87e3113a1bca461c0150026004427e80ab0be606341cc838705a5214e1468045012212ac01d86370a36385c313860d005a00540098011021a) (q (ReplayFast.packedGroup 6 0x385a5dcce091ca638621b1ce1706c6386a5d1cf131c29039e70d8e191c2a039c7024b979c1a384c7058f271c3104860908e088e8b386470687451c112e167078ee51c052dee7598e0e96f3381c7078ea71c052da67068e191d2a38525afcebb1c1d2d6e76c8e0a96ab38247688e188bf3380c7588e0a83df07bc70341f183e2381a0d2ce07034a38320d9ce0d036638120d1ce070346381229bc86b037614dc2fc486390d61dd41d488628bdb17b470d45eb8bd638420fcc1f91c0d22864508e1a90c321ac36083a90eea2182434c6c107521dd4434486590d61b041d4886490bf21ac360877510bd0fce1f98e0c835b06b470241af835e38320d8ce0d036238120cfc19f1c0d068670381a11c09211670d88451c19210670c88411c35210e70d88431c29214670a88511c31215670a88551c1901b60368e0280e701cc702407180e23812037c06f1c050d1e70583471c110d2670683491c110d0670683411c150d0e70683431c151b7e36f8e148dd71bac70a43fb87f638321f8c3f11c19036606c8e048197032c70245318a6238623d2c7a51c31149e70885271c311e8e3d18e188f371e6c70c45618ac238422afc55f1c2114a62948e108a6b14dc3ba853487ff0ffc70647eb8a6e1d3443587ea8fc721ac3ba874d0fc51fa643587750a6e1fa2452c8a51c3522be4578e1a916322c470d479f8f3e38623d0c7a11c311e663cc8e188fc314dc3a6877510d61f823cac7951c311e4e3c98e188acf159c708456b8ad638422aec55d1c21158e2b18e108e771cec70b473d8e7a385a3b2c7651c2d1f7e70d87df1c211f4e70887d31c311f3e70c87cf1c350bb670582ed1c2d0b9670b82e51c111f6670b87d91c351f2670c87c91c2d1f7670b87dd1c210bbe70b82ef1c150bae70482eb1c2d00e601c8e02807b00f4707429587521b0414a4293875202c4149429b8d8202c41d4829a852f1b04058829685331b041d480b1053105ee703817b1c0505f6705817d1c0d0e0e1c18e0a830b382c0c28e068307381c0c18e02830f382c0c38e0282ff382c0bf8e02913b227470d489f913e386a405ce1b1016384a414c86b0e9a0d5c414480f9c16203c70b48099c36202470b480d9c2e2034709481d9c26207470b4387870e382a40bce0b1c36205c70b48219c2e208470548239c16208c709439b8736382a40fce0b1c26207c70b48119c1620447094385870a382a057c0af1c0502ae0558e02814b029470140a98152380a1cece171c363964709411f823e38220dcc39d1c15062e0dd80b1075206e203ac0750376062a0c4c07506ae06ec0c443118622382218bc3171c190c7618e8e18851f38541478e048fa338443e88e188fab386c3ea8e168fb738443ed8e168f8b385c3e28e18806b00d470145658aca38422adc55b1c2111fe23f8e1088fb11f4708447b88f6383a5a9ce3d1c1d1d267098e171c9a38623a1c7431c311d063a08e188e8f1d1c704473f8e923822395ce170e7e3822165c2cb1c111b6e36d8e148e1f38543878e128d0b21ac36086850e551c7e38f8e128e2f1c5c70a47618ec2385a3b4c7691c2d18ce3198e168c7f18fc70b46379c2e18dc70946af8d5e384a318c6311c2518ee31d8e128c83190470746358c6a383a053c0a71c05026604c8e02895312a4701409d813a380a049c0931c0500ee707803b1c0501ae702806b1c0519363268e148e37385438d8e1a8e2b385438a8e12909f213c70d44bf897e385236cc6d91c291b5e36b8e1486a73bec70a429d875202c4360829c85730ae41ab8352869f0ae41ab83a9069d2d3e7068e811c150a2e706828b1c0911e623c8e0e88ef384423b8e0e84e701d43428272904b21ac342874d1049209e43583570e9a1a1441346e78dce3852372c6e51c291b8e3718e148d031a0470a467d8cfa384a33dc67b1c2519fe33f8e148cf3385433c8e129697382c7328e12886b21ac1ab81bb08690f861f08e0c871f0e3c70543918722382a1bbc3771c1510ce43581bb075210ca1c6c38d1c150dd61ba8e0a87d30fa4706442d90d60ea41ab842c83e707cc70343e387c6383220ace0b082a38321bdc37b1c1510ae0dd83a906ae10aa217c86b03760ea41ab842e886321ac1d48357037610c21c9c3931c1507de0fb8e06882f382c70384171c19108670d84211c150de61bc8e0a87cb0f9470648b39166386a1f3c3e71c1907f60fe8e068403080470341ff83fe381a101c2031c0d07ee0fd8e06917f22fc70d48479c3638544238e189033384c40c8e1a9147228c70d45f59c3617d470848ad915a386a213ce1b1c0e109c70547278e4e386a3e1ce1b1c321f0c70b48139c36384c4098e168faf386c70887d71c2d205670d88151c2d1f2e70d87cb1c31212e7068e1b109638623e6ce1b0f9a3842388ce1b1c2a1c44709441f9c36107c7064b3d9c363d6c705481b9036386a59cce131c06393c70d47199c361c6470a409f813e386a1fec3fd1c192c5e6038e0a81d303a4702452b9c3214ac70848499c36212470c484d9c36213470a48579c2a215c70c452d8a5a38420dbc1b71c19069e0d38e06836b06d470245338a66386242ece1510ba383242dce0d10b638622f4c5e91c0d06ae70381ab1c09130e2618e148bcf179c70d45e59c36179470845e38bc63842417c86b0e9a0d5c342882e905721ac34283571055) (ReplayFast.packedGroup 6 0x241e6408907171d1cf639e852492f300ec026490b801e0064052490797ae317a458c8b111e331fc2a58b128ebf1d7c31248b590ee1b7464147098042052a383c98b135d161e63b8b1309ce02cc45a84e709d231f40818c7718f62c4c05985470976051c44685868e0b31cc45a8c768daf1bf438c851f0ce61a744d3865993ca266432486068b7b133426785bd090a140c2c945bd98fa31ec3f887f71902221c45d45258e76164a0fac77305ae04da059cc7318f6123426584e309c231dc54e8c7d03ba014c101816d02ae16cc6398477016627144c885df111a2f9a059c2a111ea270c07980f5016612ec0188e5d01161c1c46e865913b22574222419b8dae18920abc57102ae149447a89c5120e088463d85bf11e227ac4ba890b18fa14040ef819b089631cc2a58c7f037a32042fb886f0a6a1e6c641419b8b3a15c428085190b7e31f463a8bd9037a1dbc63f8c5f0a9604a46398b8f03ea07bc54e8c090bee134c43a8c77190616f405c84830fde066c43284bc8ae3033463c853d0a82150c63d8c7318fe19b42b88bd9037a22bc3b185050fc21fac184814e8ae331e429e8c7b0a82137c639452598fa14042b88bd90b4e06f428c8c7f0ede152c2a48c5f18e631ec0948b8f03ea07bc54e8c09054203cc26985248ae3169428b8519089631cc2a3854b18f631fc3b58c5f02522e3c0fa81ef153a302415084cd01e6149605c8c76844305642a385490a7a31cc63f8c790a0206f45ec85a5165e112a0dec5a70df1051e63d85b31626051c38c8c7d08ee177c4c889c5138606f4271810b18ea124c0f6c70504461c220decc7b0b66177c4c889c5138623d4589814708ee11c438c8c7d153a080c150805302da1c2407980f5016639720a3c71918fa31ec639865d00ae151c2ef898f1322278c4e2890513861c2c11081588287140429a41418ad231ca066c1bd18f603345ed8147028605040d381a518f2318c2d8831f03da31cc02b8159120624244f5895712f2265c2ef85db0ae216642928c81106a320c5f4c7ef10c507b60a3814118c60c7c0a18c7917b603340de8c7b08ee2fa40ac8053153a07b408584e309de2e3c63a8c7d17b205dc2b4849318fe223440d4be98b62240c48489eb12ae25e44cb85db0ae214943c08be78ad231fa5f2c8c500192f8e38c84fa97c32f8c00645b78f7e263c4f189e08b0f157463f4147837a03340fe816d0402042c0818c7b181216dc5ed814718f216a45f0847100ae11642ac8c7709a2137463a8c7d17b2165c32e87630bb6263c4c889e3138a24144b889c302b211d411081bb0a3a124c383858709912f86081810b00ca31cc23b856909c613bc26b8e5d18fe31d463e8c770cb6165c44684bb0bb61c144c889c51385051e06681bd040231ec60485b717b6051c631831f17c12f8e00f88c497c315742ad8c7f18e6015c0ac890912ae265c2ef85db111a165c63e84e918e92f6e06681bd18f6151c2a4853d18e631fc63c80590cda1404240844b028608040fe84ef0b522f6437cc5190ec503360de8c7b038e3024066853d17b503360de8c7b038e30240e98b8f02ba077454e80cd0b5a1bde03a80988ac71be430986f6819b06f463d81c71812074c5c7815d03ba2a74066801b1432158c63b84d709ba173c63e818b0b52050c0a08c790ab2318c5ec876317c221ec64183f30fde319c414839918be0aec1664be18f9a22743c28c8297b331f463a8c810d1e1aea2b1c1bd18f6071c60481d3171e05740ee8a9d019a12d45ec856309e612ec38c4563819a13bc25d8bdd19063c143e6856318f21e140a08c6297bb21340c5884e97b306f463d81dd153a2f64277856918fa223463f4bd9837a31ec0e38c0918e6050c45ac45918f106f60de8c7917b2136c27688b497b32f6454e81bd18f200640078bdd015203b473c4bdd89be133445ac8b518e506f672385bf17b2003c50d8e79028630240cb81c3037a2a745c785a30a6e136c27684e718ee31cc25d8473109e115c304860b14592f665ee8bd91cf12f765ee8c7909da17cc2a08c7297bb003c50d85bf1c8e140429a8e7909b613b427384f118ee31cc25d84730a96194422b8c7f0c161e6c7a54bd9953a006400785f317b231dc05c8c0903de2e3c052807d18ea137c639854117b7050c63c4bd98be617bc0078a1b099a134c63984730a82115c63c85010a3218f25ebc36714ed2f562a38b1294fb31f4309860910961e6437f8c7f0d7222342668c7a94c305841c385af031922d622c8c7690d70e645c74853931625823a6c73916a11b0618d814c8adb06cc64183fb1d3a213a21ec2af055622fa1d4c74d087a2982169ce1705a6382207dc0fb1c050c0e70c83031c110c4e36083a906250a3670d8e11051a380a1abc3570e9a15b2048c0911c11005e00b8e028eeb29f470441d59c12384470988531c0506ee3a6843d03a902c643581bb0eea02c445a46f18d8202c4378415b82b63822166ce0d059a38220ccce191c1a066470447b18f623862104ce050412383a1f6c86b07520fb251eca3d1c252f4e7bb8e0c97a321ac0dd83571ed518e67078e030c72384a1eec3dd1c19035606a8e04809b38140268e02979f1b043ba8f748773385c1dc8e0881b7036c70143a5874a386a0efc43d03bd2cbe21e8b2e87930d5c1d483c8979b3dcc70a4bc79e8238625dece091ece))) (q (ReplayFast.packedGroup 6 0x17c6398b130a8e1572111c10301c903c64968250815f27944cc860680bf03d463b8c8300be1b1463e85030a3e0a7c63d84e118ea165c27780af153a16ec58981dd0bba08044c889c511ea125441d851518fe152419084770b6e124c25d822301e1145628f88ad19022a7458981dd0f9a1f0c29e880718f20614112450381ea31dc641805f0d8a31f42778a9d053e31ec41c8be70402125625d81a880bf0a7c63d8c8300be21ec438887718fa320463f84e109de02bc24a8b1289cb1b6407244958b5e15a429e8c790a021be202fc471053e017c1f7c0b316250a860b0835083db180c3a8405f81ea1c6414f84f900be042c63a8c7d18f631dc64185bb0b2e17744c889c5138607b424984771e0a22ec589853d18f214040de405f853e31ec1f78b8f00be057415043ef853e31ec0e98b1280bf0a7c63d805f054330240e38b1280bf03d438c829f09f2017c2b182a718ea3c1433688bb18f631dc64185bb019e044c150899513da0fbc0c5857f037a15a21f7c0f518ee16ec1f7883d0fda319a150c4830b2e264c4b985d90902125214fc0f518ee320c2dd829f0bee179c27284df09d613b463a8bd918fa2a740578483115e1b141508c7f0ac6196c38589c113d625d44f484bd017230240ae818b07ea2f6c41f44e5853e027c64180f518ee31cc27286c5116231f2272cc73053e17b42f385f7013e03d450d87190ac6088420884730a0214d43288f4b0d0219fc2c984e517b2115c28c8817007623b40c48b8e89cb046407a8a191436139c2528455153a03b406a8e7900e23cf214fc29f18fa13ac2728e470821139614f8c7d09ca13c405785a309d631cc54e8c8301ea31dc2818833082216fc29b81ef16263024066854b01723cf463f80210f420522057ca9d015e31d2281c29f18fa13ac63984e506a623c46398473082216fc50d85030c7a1d8c22b859d0a021dac00780130a6e14d448387a103de0522281c8011902168441285890379104607a8704853f320c4378c8110ea31fc3b180f50dfa31dc64186c510de32042d0887518fe0a7c2b587e10ca23d2c3f988250cf10a7e07a85670e0a08962808518844318243058f4a82a31ba4371862481eb03d41128c7d0442054463d85f3099a136c2e08e470ace2f6454e8b1318fe03340e781c310ea2e3c6048c8302ba1fbc14f83f918c610441f9814f0ede319c08d82bb18bd104607a822518fa08840a88c7b0ace31fc43a8c8309b62a742f98b13038630242e081cf171e05742668bd90fde0a7c1fc8c630b3a391c3db8829070e0e646338c5f10b229f456c82bb15610a7e432818b0d49054607a822518fa2234443887b18fe32046418763053e054419387e30f39054611080f5044a31f44468c7f162603344438c810b4e1d8c43d8c830fde20942ae85691436053c0a8801302c61414208851d1202115a14fc22101ea089463e888d18fe2c4c06688871902169c3b1887b19061fbc412855d0b9a286450d87d10cce198c42f88630cf2189435c85030b7a1d2c0d78a888443088463f8515053e31ea28ac22118fe089426684d317b231cc0de850118f2150458940af971e01f4055c0ab002202ba110c515162505064d1860681eb089463e8b13028231fc28a809f18f63c142e680f518e6015c11084d1090a2a740ee854484432c4c0a08c7f0a2a027c07a8c73044a3c142e6883118f613f411081c703a630245c780d102ba062c2b6422180ae027c63d83210ade263c4f18905044103d6589814118fe145404f8c7b044a31f432d84cb09ae11dc63a8a9d05420774029856f1322271447a89c301ea124c38645158a92152c63d84d318e505061128141053e31ec26688af17b10a7e58982251432286c2ea85470a7a31cc0598c7909ae2f642e385010b4e2a743b185350a2a07743ca879f08a20804101862502ba121c3f985928283050404f8c7b1626089463e8057053e13442428a9d03ba08042e785458a8a15be2f0856f0bbd1516150865d1322271447a89c301e61324385429f98fa19743e687d70e5e027c63d87b518ea2f642cb87ff113a320c2da85d9131e26444f189c512e2270c23a843f0c961d444e389e51332181c34386c303d9089626e84d509b22a746398c7b0a8a089438c88a319062c4c0ee854704021f3441d81a4844b15142678c7509b231ec2cb84dd153a13546398055044a2f5414f85cd18f62a7458981dd04022fb46318bf30f3631e42d888b50bb624264848957132d2fce43381a907f63a725f6c3f910ce1e7245ac31f02b10a7e26c8c7b044a137454e8c8310722c4c0ee81a50401089626c8c7b09aa31cc26784dd06a61b8436e8bd5153a31d463d8c8318a216d414f859718e601545f385db116a263c11289e3120a05645894be783ba2c4a45ac59700aa176c4c7899113c627144b888f508ea124c07a454589b231ec63f8545116a1c622dbc5b70bb12f6e3bf8c6297af31fc63d86fd190621dc28f88b90ce618a43ff869a8d2b1edc397851f0ce63bd22a2c4d518e631fc26c8c7b0a8a13745eb85c717b6131c34a877f17cd1a56323851f0ce613642678c7509ba1bf425a8c830d96227c4db8c8113b21a544ce86070ef62f9e6318c7b153a051458981dd04012f6e43b8883190632043f7885f098d2f5e26c8c7b09aa31cc63f85450ab126be46d89e71221113e2278211007d) (q (ReplayFast.packedGroup 6 0x27943978af891cb20ec32388e517aa38b2670c9e5136622aa66fc96311c6021a669c9d913ae1e22651c02b01ae052a650c8130d752a260d98a88908b21143fe4c8785ae0ee24e9c9e513a5320e0ca83ce98ff27944cc8e4498f73ccc4dc4c79882e07e23b6c00d0eda231263bc3cf129327944a44c759d3e1f02639c67b1159318e03581b102fe0d040b54c5f90661b2a622c7fb10d131060108094987f19cc13d86cf00ce0974078c0f1137d30f60178c3b82aa395a61bc2d91cf930d659e88ba9853068c0a54c278c7a04742898c2382322f9c2924c21882e0802604c677180f0a041284bf9866e2fce4938f3705892fb619c8355053233025f3c67b0b252f7620f8f0491ff23fc46e4bdb883e08025ecc2a704012f5e49889e7136a38b25eac9b7172f27644ce493385fa1ccc46389b713b224cc73048ef91de25544df8e2c971f204c0cd4b439eaa26da589c9db137626e47164af99332239253ec0650109286e20f88b891b7279c46d4a1982320474292867f0b2527b639982fd0e970ce43a586d693d30ff4377840093c33a7c4e349c5861a270e08d89c18e561f9433a85db06620cd41748a3a935b05940c549a3834a05324cbc17303c1265619882d49327144c2c94991903e066a292c027023204742928624931f207c3b9498d8e7a18924bac81f0d6d12c640e84b1033525ce3f282d705c20cfc73b434b8fca0d2c3a382d492e319b419387e692bb046c0a7492385be1762484c817084e22fa483c2511e121a6a482c6790e9123fe4ec895d088523d6033827f02ae3cfc34a48f1822e0b1a44ec739106220e444e428790b219e43a48205048a1c5414386f291db20c45a848cd93ca248c12e86750672094a458c9e5136522be03580f702f6029a456c50f114b14242c948a38672355a450c9e7124a01a419c8586913f1ce43e1884716a122763e18b5090d7095c054483f84fa0d3c50e483d903e1aea3f9c26704c20c0a3f6c19701da03123e8c0631e2d1f0633b87bf80ce3a6a3d0c20504891dde26981fa8edb279c4738ef68e97249c79b82c68e1b15dc5cb470b80d602a2382c81b15b91be62d485188def098c13482448dd301a413e824c8db70ce436bc6750bb51b4e01787128da3019c0ab46c78a7633e2362c5cd15621f945dc81510d871fe443246a790020c2a34ac6d10c021b4a343c1650b35199e132826b0489198e0c980ac8cbf27644ae84408cbb06cc0a9465b85be2ac429745e18e6217822f3c72d1562178616f87568bbf064c35d45dd9eba23e22edc06904fa09522ecc0330c5a3d4422345c182e22be22dec9d912b916ee2198b428b731a8c16245b78f7a1d5a2dac6290eed16ce019862d026a111c2d8c3ef11f9166e3fd83548b33105c0d481fc8b2f1d042bb8ec68b2b0cc42c3c677050209522b8c00d0d4e25622b7ce9f12b115b613d833104ae093a2b5c60d1d8d151e49a8e608a8b1ce43e18ad88a2b262c47f4503919a003225ec20d05e5125642087411d8d120e198840088eb01c42c944118c5a00cc3d78f59088d0fbe4dd895e86430604055429f83261af20e9c021014d066e31b86b482b31f3442587ac82af19dc13f833904a9051e73c8709159d033633687ea816719e433d886480a7022402f8a1914362c4c05985c900a603342638e470aba31ec63f888d11061edc63e8c810eda1d743f7885f0db6066a066cc730a02017c2e4854b0199014e059850100be1724589855b00a631ec2a480cd98fe14d43cd40538166156c066805f0b922c4c044853709d613b454e805302ad02ce5898c79082202cc29e8c7b09d615c2059cb13082211c407a8c7718f216e404485690aca02cc63f8c7b18ea2234190859718fa13bc54e81dd00a6176c484815881df00840a940cd8112017c2ce85a90b4e31ec6408907110631fc3cd87e10ed5022602f80891142227463d8c7f019a152458940cd80be022444f88a101ea074c279847718ee31d4241889d18fe2c4c1908c7d0cb603bc4c789e313c21efc3e0898d13d625d40668c7b0b661fbc2d3855b18f21e0463183a90a3a06ec282814b07f221a40a38bdd0979074e02f8089113a31fc5898321113e31f432d80ef131e278c4f087c112e2228405985ab08e2015c2ac84750a021472077cb1301ea31dc02f8089114231ec2d9856f0bb207740e381d30b2a165c54e8c09171e31d40ae86f681132c4c14f809f18f603d463b85b3190216642ec8991138a23d44c789e313c225c404488bf0a3e1c6463f832101de11c432f80570f821efc23a872f0c5212ec36b848d09262c4427a40ef98f603d463b8c73016611dc2778c75092612ec54e81dd00a603ba14fc08918fe2c4c2a5854918e631ec26f84eb17b1022602f88a3114a2f641f7805f11462f6424688a518f61ed441880f518ee11c427d80eb08b2116c63c85c90f36050c3eb872f1626161c3c381d313b62e3c4dd809911be022202fc05f18e603d463b845b0a06125414f8c7b00be31cc589854701ea31dc64185bb0aba31fc78288b90cbe0c8438c851f0ffe1b1c28a8bd70c52269c4d689e5137626644a186950c0e16dc3a7859b18be0dcc4354515853e140c24a8c7b00be31cc58985470aba22e42d38c7f0642197c40b875d0ede1f0462f89e102520b644f18b8f02b6263c0c6856e8a07017c208449599060a7c63d887718fe) (ReplayFast.packedGroup 6 0x156c2b484d50066007c32484b508e204cc4b0846b115225a42fe89d9136e267436a84c5098218ac39587e51366066c3b7880d02420e9c13f830e9367184c56c8e2d061d2586020895d8cca2572099c01f096a11c409986730dfe2014315896082671424287855b09aa007c31b84c5098235640994933823624ca4cec83110720c3c3d649618c9220cc36589b7136627644f28969133a27bc2358467008214845448607081a1de444a495f861e0d2416a48af8812080a410c9b706332e5c30341a1936e1b2a099c8330d6a19ec262885f023639e45448bd502960cd41a8827f01ba330200fc1a1003e205c16c8809102a11c425a84d30996135418c8549022e130426284d70c92208428584530b26328c03882d9022e22bc053815502e605740af813311ee27944b286ab0a4224ce73c814a904312d423880330c56145c59788a9088e1414020895f137623f409a870782aa30a200fc471096a134c26584d5063206842a48673022e1924383873911ea0b6400f470788e212d426984cb09aa0c640d085490ce6135c41087070c7a23d43e188bf12121dcc0aa838b071202ac0b88af315f61a3c57e48f58c921ccc29182b908ce25ac4dd89db11ea1ed43c38831107630d247ac3d7117e20c459e82fd1d15232e47e8134904311c425a84d30996135418c81a10a92045c26b864905b2208431e801f0f860f5c45f8773109610241948d6d066600bc0bb825f026e0da447d89d91281007e19b801e904311c425a84d30996135418c81a10e0f15243398649006618ac15c84470f8625641eb89e51062232c4254549822e192431b88130d6a1aec30d854905b20cdc00f87c3117e1dcc1948dca803f1ccc29182c508ce007c49845498a921f0c45f83890ee5152632487330a4624cc2338b3d12d622fc45d89bb0f6a20c44ed87868a7b18ac71d849304be258438386a08573148c5ac8f0108cd068618c84c1098a135426b84cb09a612d42388d5705721bfc07785490a7a208440784530a16164c038888311ea33f42eb81a102fa07ea47ac391073623d42eb817117e123d60d081fe910705fc053453d88e2134c26584d709aa0c6415c8649096a355c39c86730dfe1524077863d022e114c28585131a2e00bc44187730f6a2b8c6118cfd10e2175c36589b713b225a447d86ab0a7a04c40b688f514ed2b8e25a8117005e355c26084c50c922b8c2eb81a3178e21c436589b713b225a447d86ab0a7a04c40b681ff11eb23d420b4bc79ba62ba4623807d17f60e3c1c1817d1b2e35a42c9887f075e15dc6ff4ae39be634746e48ae300fa2fc41c783831b1a358443982bb178e37d2441c76b1bbe308c67e888315ce374403f8c949a2f01ac053818102aa2db62eb8b6c99fb32346e4807f15c5308e6e98ae900fe325a2a4c4b51aae03bc37f8673100a0b6429d85130ec61dbc4158d251a3a1fbc43b8d288a770b6408b86491be6349c3b58dfb0a76152443b84671e0604d4168c2d112c903be37f86730c9200cc315844703b222a44ac8521008227944d986cb0d9e20e413d81b3063603bc04a46c78c5638ec24989610e0e1a6215cc3190982131426a84d70996134c08b8c23101a207c40e87630ede0b6415c84530a16164c3638ca3805e31d60bb813718ea23da363c071066e22bc05385d702c233e215cc2d90a2e2cbc2c58ca3066e0ae43638cfc9947346468b888d1a35308e31b8471096a0c646ab87390982131426a84d70996134c35a86bb0c26187430f867b1846064c13185c11cf2309c229850b0a2611d401545c19b66377c3b9866d0902016402e8ca30b5235ec6f185c103f5378e0d184330365328e28b8b2f0a0a328a06bc0d70055377e1c483951af5308e31b86b50cf6187c30e86130d761ce46ef84530a16144c2c980711cf2308c0154de1835a05226efcd811b66372c3b9866d090208dc02c805d04de01ac01580a70a0a16a428b4dcb841a0bc26d9c241048612026d8c14906260c6a6c0c23d047e12026bec1a303fd35ee10185c182aa175c2e04d6785ee0c6c41c840d06660f326abc6490e661eec41985230f0e39c423343198982131418c8d67102a20242ad85091aad35c641886d49adb0bc410682110e15359e23b84d30996135418c83230c5619cc3eb84c1098a192423883d70ab6143c2848033088e25644f28bd51332164c5ac884086471f5c31b88130d6a1aec45f861b0ee6083419482f107110c662b48477096a11c419183190ab61bfc31586730c9200cc223895913ca26cc36588311072357e18d87ac8633156c191847f08fa130426284d50996143c28483191ab320346abc59317ab39e40d6811902950c6631b87390d6a1aec3b986130cf61ec41068ad910ca0c6418382f10ded0c8e23b8649096a1d742ad83228ebb20cc339862b0dfe2d64201cbd50d950c8e26a84cb0646186c3ae4323906611fc23e84c1098a135426584d3096a0c8c406881f0ede217c16c8d2d1a5222346914323822e18dc35a86bb0ee619ec639885f126606c419182ed07120df437b828b08050c8e10682f1064605326a8c18103f1353e0d980949a5722c44d346698cd2193c3124d2184f60ff2689c2f70f6a1e22687c2d902ee04da686c1b30291342e40987d707ad342640983d69a0f064c41e4d0585ee05324cdc9e7133639123aec75d033533ee31e8bbc95f3))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc00f89310ca210dc48282d919c228a2498c01f0cf20f6c5978045096a11c4325873308d6259c4f388c5126222ac31e84af1a3a0a7e40f829e9c130f6c28848ab822e22aa703c25b00d219d47914d098e2234225c7c679171d0f6e597847107b6381c00f84cb09aa26421edcb2f08e20f6c703c62b022e00cc2238e0592b2380e4f288c1170d379620683cc87b72cbc00f867909aa132c31b86b900d2095c02284b508e20cdc4948ddf022e0f6a4ccc679099636044cc826f046e12026efc6050c0639ac1294929926224d44f389bb12ce24a4235860104a5374e3288dd185ee37262638ad8907f21641ec42878ca21ce419b86790c6e18941028207048a0a1c151883e9af7171c2e68b509ad3279c290896708d1264633c89908cdb19b43f44d61906221f41fb4d5988260dca692c0ed0105347608b8c369a370ba44d44d198042052223ac625005619fc23a4d1780e205aa67ec7f51055338600f86790ede13540cd4ca390b21bca650c85905221bca64ac5ab1055313632880270052241261ac25d1edd25e621b8978985310241004c23906a1e22603c1771cb92fee406881d0b252fc635c82ad04dd2f763da87d7106a1e2a2fac7910f1a20c441a87b50e2217d46844b9782362db673c830d1a192cbe00f86a4947b19d403383391e512636011802500e2263246fc9bb11bd266611f823904de28f24cac2070ca6087a4b4c9e513323ad20ccce7903660a4404a40599e62111200fc471003e132c26a8059165e2ae44b489d9136e23a44b389e7124a011432484b5132a1cac3f280690cee0a042c3825101921b541988257078606643b786ba965f2ae44b489d9136e259c4f389250c9212d4597899582361cac3f280691382161c1868994965f01a433b828104a21b5412b8833194123d626387ac8f1f19cc37f8c5e8a930cc429dc0690b0d04ce3dd88330f1d0166238801f1572259c4f38925118a25944f288f709aa135c26584d3008a12d42a4873900b218f423b8117026622ac5978673172e05b429d818102aa04e416b88f50f86205c3b948f582aa1bfc5b6453b9572259c4f38925008a231408b813311562cbc3398b9702da25a44ec89b711d224c44b289e5127a23dc32482d904b604dc09c800302aa14ec3e188f505060ccc06486d5078e0b025e3c84b1abd14ee16c86730c921bfc40286cb0a760dcc418876307ed2e5e05380ab00c6095c6034b2f80d2341c544c3370b0d23d64258bdc8d8b1bfc365454988e2007c55c896713ce24c426a84cb09a6192425a805908ee355c2a48673057239fc36248ab80ca3132362cd57102e23d2099c02d00760194006405988e2007c55c896713ce231402c40d784ae0cdc33b825280b3045c0198b86803f0164339801f0e561f9432484b508e2035c290846712ce279c49281330d8a10dc332811b1cf20e9c16a82e90662114c026802b04be018c12946c5896a11c4290862b00660762099c13301ad03be3f283a705aa0b5c198837081af007c07780d700b218ac077801f0c9212d4238803312c222a20a1c62b136504ce2e38143026515b607b80a681df12d423886490266148c233896913b226dc00f80ee80b3016440986370266007c3958649096a11c426984cb09aa13140cd86bb0c2619c412b856d0a42119c4b389e7124a050c3e1877307ae0ba4711884a8adb15b433285448adb1924291846712d227644db80ef91562a2202cc01f0e56192425a8471172e135c26284c100b21484233896913b226dc2b686730dfe1b2c0778839061e144c285811b0696257c2c9456d896a11c432480590a42119c4b389e7124a007c3958b970fca15b421b84530cca046c73c83a705aa013401582e90662018c73a456d896a11c432480590a42119c4b389e7124a25944f28959003e1cac0998b9709aa135c26587e51b02199408d8e79074e0b540198b2f05d60ba43b784470af615f435d85fd0ada09bc1a8806b1a9d170608d814880b3007c5cb805901af10dc22987e50cca046c73c80d702a501665cb84d7096a11c407781331b02007c3958b970982131426a84d70996134c3f286370d8a066c35d80590c3a17040c946c58e561f943b7880d103a048433283a680b318dc6c0872b0fca066c35d861d0cf61b143368481046e016402e826f00d6029c01585a902411b1630e86130f622b64362830e96b319945ac4b978266007c32484b508e21eec419852308ce25ac4dd89db0f160bdc262814316b3046c571ce79029d26ce01985f08267156c099495f8fca257a099c01f02662b8c4d9864909a6132c26b84d508ee18ac4b08afd80660c524d9c7d70e56192425a84710c6e204c2ad85110aca00cc4b0846b12ca25a44f289d912b226dc221848d09aa1ad41eb883113652bce1878158951339e45444ae38ab62b8c23b862b003e192425a8471006622a4223804112b2338454444038ef21df4201860695c7132c00f872b02661f5c31b88130aca1dcc17582e509ae135426284c108fa11fc35d8d0b0d6a10f433d8c73048a21a403881b1009e0a2c04a4133803e1cac3f28649096a11c409982e9135219cc37f8ae30d9620cc41c833f03312b8e3f28649136e26d44ec89e712d2249423584670082001c290811b151228ec1988f1e935318dc40f85690ee504ce099851091ab2354006499d93ce26a2099c4cb0a1e) (ReplayFast.packedGroup 6 0x1da421b863d12ca24140a8867104ba046c33282d51d8e0cc429082531cd211a23b4c01d050e1cac597801f08e2132c26a876913220ba471d89591d3e25523b4cb2f003a019423881770ed2097c72e4769896a0a1c00f8b2f003a05ec26584d50eee18dc33c87688eef1944022872b08e21f1c45588c50dc624f44ac8e3b0c6e295433c86b9189a05dc20686b504ae1ffc0b446e39dfe11a42908a5282f700745978045050e1cac3f2801f08e212d4325846b12ce3a0c26b84c3097e132c26a84d30dc610dc31e815102f61ddc174895590d6207608d89248eef00bc4b389211d06236c032872b04be05dc04180ed0236025c3bb88bb1382107a3bbc1770e561ffc40a816908123c14101876502b6064204bc805012d05ee4b389210e5619e45c7817b13211b8e26a84cb003e1b8c25a8471165e0114325846b12ce24ec00e8e3b0c6e19e44c8876993321ae2048c08301220212371c4b508e22cbc022864b08d6259c49d8921003a0a1c395801f08ee130c25f84cb09aa38ec5c789910c6e19e40bdc6b50d721ffc40e880d04ae04840bb809781de025c0b4c36f06e60cc416b8924812f1034186409184ae123435c401d850e1cac597801f0122194426b84c3097e132c00e803b0a262594373867f0a16164c0368883023e029c19a827d02f605840ae81971821007600f80910ca2025c143872b08e218ac01987710a42046c3328ad91d8e0e9c3718769003a053a048c091012e2cbc02282870e561f9400f8471096a148c23489671dfe3a0c4bd8777086e18f401d851302a2135c25284c3097e1354269850b0a6a05a43b5811b138a0e9a0b4c72b12aa0f5c3b788090242164c492816102d2029a4aac7bb0a9a37ac43d8dee90d70cc436b833e8eef02440a180968123144425a84710eee2cbc00f82870f8e231439586511af6025c019809109ae12fc265886a92a725544a9494792aa251a48cc955123100364c5800c922f262c48b496d931625b2303c9bb0c0d140e4dd850292ff26ec4dc48c993b223224bbc9d912fd23ee4ec88fa92b727644eb495793ce2f9249fc9e7139124ee4f3895a9243279c49f48f993ce23e2460c9e51181246e4ab891a921b255c486422793c6089a48fc9eb127518be4d2862e8c0f267c303491d9342181a2b9c9890ae513fe4bb84fe844f247c113491b9242089a468c91d044d082e48d820a801b234400648c991920032460c8c10019309e12b819300ce17f4128498793d6261c2b9428d8dfe0a32292c0290a4928660148a1897bb30fc1484a3d84ba28f24c6c07313190ae632582b8970f359c3324b798cfa31ca596c029184d2bf65ee87c68267191c09940d781ae064a4e0c6db1381179e2f387388fa31f4403541478346051a058c5d101610a7e31b829e94ab1cac68d478f8c8e1e3a441c06d110525ce16f89728d4f18a4353489d90762272482c65112090b3608d82cc947700ec5bc48d78cf2235a073c84701cd28a633b8e22889f0174227495f90622cb2453c675114d0d6e447835a91572ac4455411f823e257a4b2c43719f5227e328889e85ab1f9416a49318fca39da167c7e5059d0e9e3f283a6841301cc1044639886e18e2169c33905a5115e21b8456842b081410a421f840e087a245c439091524963f28a3a91d7240447548c58ca2131c44f486b8e561f1c45588c5008a21ac492892713ce27644b388c908d2148452a486b84fa19d403489c104a2004c010886a918b0ba439587e50ee6143c284880f0b2604841a28a3a8123025c00f82870e561ddc3e388ab0ca22cbc25a8471008a096c19a86d7012224946b48ad891571944187883e8eef025c59780450c96134c26584d709aa11dc3158afc8be31f9451d83a706620bdc1e643db8ff6218a04bc287003e19e431b83db09aa12c404b8651177210dc21d8516812f007c25f84c3050e19e426a84b10996066c40681210c6e1ae439587e5012e10dc67d847908f6194c3b7866706020e9a04bc471096a2cbc022864b08d6259c4f388c512ca27944bd893d07b6007c2658b8f0f76148c33c84d503361ffc31b86b904ae0a7c01985f1170e154c04b8123024a0dca1edc2870e5618dc00f86790fca132c26a84c3097e11f423f86b9033612c4132826b101a04843ba876f074d0a1e5978045003e12d423882871c120f6c45588c51192279c4ec8967124e11a423585210a46191439c8a290db6216476343db9c120a1c1ed863d086e2cbc022801f096a11c401d851309a6132c26b84d5098612fc08b850b12621ce4328806912d61ddc42881510b26008c441477788e212d451480450076045c034896b07b23b1c290846912ca259c4f289e712f624945bd86db02aa06040d287769453045c514896713ce249436d831a94530bdc022846b0636180c3a5496b85b2096c19b89291bbe0b12498c4710c961ccc2918b530a6a25944b3896b13ca279c4dd897b124a276c7038931102e28a4418884f05fa1e42514c73311760f5c59e87b505fa1e32498c7bb0a9a1e1c2eb887f106a21ec20b8d86850f0f6c31e8437165e007c33c89310ca224141028a290996135423c847b13221ae40cd826f101a08ec1434a2987b610dc00f89310ca2241400a85130046382433c863d095e142c14f8b8f09a628a426b84d5098612fc2eb80a7033605ec4068592971f1c445c74a2987b6)) (q (ReplayFast.packedGroup 6 0xd0c4224f85806223227c1cb1100d639e40d98f3c9f0314840a74f4d96223d327bfc4c7029d35ee493892b1d3e16f447089a71af53df607b81f89ef739e40714d7b9e0e35ea7bcc0eb01c93dde3c4878705ee06cc7bac52102993dce0cb80be9ed7192433b8f5d0c0e002c49a82c49ed3123407580aa9dab01144cd82811da93b163288ec49de303ac0768ef098471edc6114f67863639e40d9802b02a601c429985929ebf11cc2234acd8a422b327aec6490cee399c0ab4f5b8bee13ea7acce7d124d3d46323883b04fe3c3c78d82509e831bf413d89069e671bf47324f318cee18dc41d827f04aa249c4ad81330f16204c3da87729e53021c793cea104a13c8e18682d49d631ee4397892505aa0b5c17b87571d623a1a78fce7d11d13c763a388629e3724b44ef4f198df6328c1494e779d3e274c3c6878b0c0a20c441d88351cee095278bc84d0b253c5631487bd1e2720043a84f098c52200437f869a9e0f11cc71d4f038a463a1a780c33100ce3c8277ec9db07de112277dc62912d223644d38d7b84ba19d403386290062124c45380870d421bf407588011af5012602480609def29dc20483ca9deb204c1dc4ef38f7a1d6a5dcc651177120b62d3882c9de317cc27d4ee58932122a76fc48d01153b6e3e6809f0ab13b6607580be977319e45dc49e793ce249a769c959088d3b4625d88aa9d97040c0fd4ec590b219e41a98f4a9d77194442c867905221bea745c47312ce39bc49d89db088e110c745848d10763aea761c5830b0a0d4275dc835171d3a8e03386751d46022a75ac1a302913ace31680310892258c1f788e3139a1d5c3a8836506ce022a758c93f13a93aae31684491e721d62754c8330f0d3a9e73f808a9d3b39f44d54e9b815e19dc1a94e95928e2742746c8e313a13a06032833504b209f40418ea1049939fe46e8e7d8b7a112273dc8e112892fa6041825717d139de13d8b0897d30d4c0428091091a088470484f30d76170c5f4476989761da42374e75813e39b628f84fa9cd738dc7044e67925a0502732c48d09ed397e48084a308ad396e07580829cb33d7c2a94e5788de3b8c0604e55909e1c642b14e538cca3b1a670c66519c1393e24684f49c9b042c0554e49900e1d42722c0af138d390e07580c293eb25fc4fa4e41898e2f1a71fc5f309e938f6037848a9c6f12342244e358dfa17542794e318f6e1d44717c969138d389e3a88e25938e388e32589689c270a0412b80690cee384a710c3ef139a16f44d588071c6e1d623d9c7b308d92f8e2fb8be29c3f3b8c55c4e1d831639e270dcb1106a6386625584f69c2f19e43288711108e3d2a70acf2b0a75384e18c892704a138464cd89d49c1f19e4388884f1e9538360358f3c905f20bc2374e0b9de211ba704c51f013e13ca6f5c29101c9377e236882f92da273a413c82f0af6209a6c3c7191af7027c27d4d698522213c584470f8cf21c3c7a5866f10621ed43c34d67893e2e1430584569a370a9c14d4cfb908e28b238dc71b05121bd2670c2d7074d328e37d82a91e953286257863898e71cc416d8e7c8a87194465040cd8a8612d4238801f019a2d540228b970d4a2d5408d80410c5a00c422389591dfe19242338521137618b4626c72f11c92d5601880670dc718b422389591dfe11ac3258ab10c0619143f2896311aa1b8c08a87b50cca196c2ec454388e2007c31680cd0062111c1f789cd12c61ea425a8b550a861dc25aac62d0062111c4b187a9022e0b7c09b817108220bdc4ac8eff16aa01140d18c3f829a14842638be58c96119a5aac62d0062111c4b187a9022e0b7c09b817108220bdc4ac8eff08d22304290806515c52cbe2908ae383460532549c4c70cca0532462c06501da2312529ced3124927ae076818b032e2a4a4f3c5bd088d278e32889e293cb211c37949d987ba05224d0c73105b62682068c93d06d1033600f862d08e2034401989b30ee2111c290895912c60fbc77f87a9139a150c08d80cd0cca27622a1c11705be17842a1813493c709ec13e8ca2819b2ac432886a5008a007c6d9862d08e212d43b884470a4225643328eff16aa2b64066884692c314844b049d78e623c6a143c7ff1175034600f862d08e212d41438033088e25641f78eff139a034426389d70fca2ac408d86650a5e276432889c915b220043da875a93b32ae457149d78c5a00cc22383ef139a256476688b10e62045c16f84110bc20b143ac82f70f6a20043d68bc71062211c1de86490ce61b524e4c8470f9a2d42068c471003e18b4019844712b23bfc4b18287096a034402288a908d23aa43018521138a1f94558811b0cca2b6429787b50bb1271608b806911a9034614384c71cf203444ae49bb8cca053a068ce7908e2007c3168033088e258c3d489591d9a1cc408b82df08220b1409b82f7066e05b40c9814d029e034406d49b98c02176a4d2ce8f1d1209324d0c8030ea524a602280691251267e778846a933319443a0885116a124a612b89289317181c49a4287803e18b423884b50c960a1c01988a9008a2e5c352801f0c5a11c40198447096a25644c4c8b1118d255633a8eac918b065c0604777909e0f5a3b4c99b12cd0a1e00f872f0c9618b423884b505be104401985d90f0207620bdc6b90d6a095c3ff8370803f11c425a8287003e2cbc3f2872b008a0074032817b0ca2) (q (ReplayFast.packedGroup 6 0x840728d0520030c6c0a44f7d83023df27ffc00f002203a27f3cfe71f053ff6187833f1fc13fee17782149ff31ea40a04ff784c21c2a7f9c03b1fe53fd601987129fe7129427b84570c6a1a127f8c33f1fdf0ba47f6c72b12493f9e0ce802f02e23f9c73c831b03663f9433a825d00ce3fb407580e509223cf413d82910042094432e892712563a7c26385bd11c2269c783808b1e1218f424684569fdb019c0d9831b1cf2020c46c88db1d3e2444128825304f60cc407483fd0042102432e81eb0bae131a7f5c7c715b13fa613d82910ce60974033800d125609427f3c171005e06743258d05036619d412e806701ca03ac04188d911ba238474f88fb04a60cc46d48f230e5a1cac314891c9b5305c401781170e662474314862b1b4f14440aa81309a0b09ec14888330dfe243612e883780ce03c22b9c25d09d3019c46088d9010506760ce81a9082e13a43868e7902063cf4010807300e2197429985310b2606142f781fe89ff0c6c26389a28923003c0088f3c891f11cc682419d89d20cf40ce8f82867b0cfc19dcab11e4506760b8802f09d20c6c0d98fe51cf2045c09888f912fa0cf40ce833b1e790cf60178067022e13a418d81b31fca05c409888f7118222c473c8ebb0cee1924290846108ca19745e58021023201d407488230b4609ec6d48da710e21b520cec02f02e213a408b831b03663f9409888f912fa39e475d819d01d20cee010801102a6397c26385d708e6153a0cec02f02e2019c08b831b03663f9409888fd11be03ac0418257010a23e44be891111ee230474f88b10f5239e433b864904f60954198833d0676067472f801302a6131c2eb854f0aa207ac22e88790da90676246811702e219dc3248491091e13fc0ce86d50d9a117437e883d05be16ca0cec1b3106220dc2008573081224340ce81e089ff045c39b84fe9fcb0554263814c9fc32ac416a4c5d867e2ac416744e989d231747ecc1031bd53dde19f830d07f9317627482910c9639e40d980e901ca018c010806b01d6317475cc521029531760b88f7711b2274c75c833f061a3c8c203872d0e5620c462e4eb982e23ddc46c89d30e663ae441887911fab0bdc0a44f77805e19e4041808504ae12341a986f50c121ae275cc3530ac513a62748b96979f1edc397878689d313a45e78521028d2f3e325883309d2105c0d48e79179e207c3998eb90f220bdc0a48021159d3ae63258e791fae019c33b8733022e276c4ea8f2b0c0e3a9456781030042039413d8c2704aa0cc40a4839f05ee3ae2682c5f304012f3e39984e91066192c3db8bcf0f0e1e2429082f713452f3e33b89db0c0e18b439dcacf0022397a274cf7709d21aa63f2833f05d20b32274cf8310661cec2908677036639e439981171eee18dc40f864b1fb200bc0338171179e1aa430d84e9126a3f8c17b82c705860cc416b850f02962f5403a802107420f7c07446a98e66045c7ba82f70f121ed43b982d70d520b0a39dc64b10663e0c0d987330cee019c39d8bcf1a0a1e427bcc6fd091a20f25e7c833036639e439981171eee18dc40f864b1fb2276c4ea84e91d4a184c30d814b029a2f540108fe105ee03a42ba82c307be0fac03a82d707411cee33b87331eee192c7ec883300ce39e40d9852d1faa1e1c3c887b505ee19845e7861b0e76052401081191dca22b2274c171005e25fc79588df0c0e3de42744bcf8a5a18dc5e781488cc305c40178733022e18dc40f86150ee60b5c09b88f711fa3a7c05788df1ef219827eac171005e1ccc31b881f1066192c4ed89d512fe3cac46f86071d4a3de43308fd50c3613a635b86bd0dfa1b3413d84e89fab14b473c8733022e18dc7f0814905ee3f541614fe18c6e2f3e013802902322de431246618c261adc35e8661179e13a627480e49eef20cc3db8b970e5e192c7f08f769fc706cc0a64fe185be045c397864b13ba275428a899b0c5a32847efc02f02e204da7ecc8330a46175c3dd81551fa615444bd89d31d5204cc3968fd89fa73f4c78740f18cee03c43664fdd8c0e276a7edc62b0a213f6639982e905ee0cfc1674f2382363c8a7eac2d71fa93f5e03580f71e793f562ae87729fa727744c1855080b318ac02c8a5e9bd706a46f54fd1895602aa02cc62b134e26ac74f85bd00b13f3e2d0882a885f10bc11d84309f9b096c51c48a1957222844b34fcb8392070c5a04fc98c56111a7e3ce1512693f065fd8fc10b2539c62378e710f0d3ee63998fb89f8b170c29b43278fd20c9c0a44fbd8c961ccc19982fd1f793f0e3ff88be9f83129c0cd4d2580ca05d46924ea98f763aa276ec06905021b3c76e80c89f7f1bfc3664fbd90763ee63c889db13aa39bc7528fb8907f194418d883e9f773cac1f78443088e12345a586bc8cbb39e418d865c9f730b1c7dbc00908d93de612b8c27010609ec7bc4fb590960d8a7d9c415064e10027d8c8df01093ebe2d588249f5b1cc478a4f7380ca03b47b94fab8c5220043de8eec9f5314842374fa790621eb27d2c493006211227d1c045097611ba7d0c06511813e7e194842c9f3b12ac7044f9b96221c2a79ac0c91bcb3cd41e8452b90723792293c5270a56164a7ccc1b301d13e5e00689369f2b03ac27b480b906220cc40587fc9f2718b47c8c47311513e3e3168f5e9f1b19dc3678f8b92aa26d27c4c0af11a53e1e2528456908b) (ReplayFast.packedGroup 6 0xce408b84550e620b7c16289351e5639e4488806b00762c4425280e30e1609ec12b8b0e922300fc16f8731022e0ce416289370a2a3f7a387c4c7139112560aa813488ab005421b803f0cf23284480802f02e2397c2518353002600dc01e84f713221ad435c80eb020a206c1cd838507220e5c818840f00ce24c45e18bc1124a2ee4048877508b6116430a872d11b2274c38740fb86720b1200ac03f0c9239e400a81a31fae03ec31e84550ce62b3c0088b91084e403207dc0151cf2068c7eb80fb0c9200fc22a86730c522b3c0818063004209fc12e8251124e3a7c18c89a70e5a1cc478486650bee109c16a83a706fe07fa22ac73b002b03ec24a81e1002a14420f0c7390cca2e0a00ac155092a18f47c38171005e03ec39c80150c9200fc08b8b91102e1f0c098877311ee23e416b82ef05da3b3448881e100262e4a1e1c8411092164a0f0c5130c9218f47c38b9102aa05c40178b93006e1154816811702e220c40f082c105ee0f1c1da8afb1c6a07920f0c3c3076207940f085d501d613d257dc1711cf20d8c0a4864f0caa06b412280750e522bea5c9d02708ad2e4641c89138dfe243224ac01501f639e421b891300d600ec6b38b11094a3e1c44180e31e7a13d427b80a70c1218440da80d50b460aa480a811d02763fcc24a8592922719cc324803f02e2244c2638ce10cca2ac408d82d5074e09741bf837d17262e5422c8b9099c318a433981170e620b7c0a08319127226dc76d87af058a20e437f83bd0d99244e0b8802f0c52055448987e50cca2ac408d902905aa23dc4ddce9f1e01244e08b873105be05043d4812e802b03ec01f8ca1005e05c400a87390a22055472f84a300263f4c811840f205e244c47d81310272045c6704015994205c401780fb1cf200fc72f84a300263f4c2078015098e26ec818c1170e620b7c2dcc3390b7204da00ac01500260554811902911f22444817c1eb03ca03ac0ca8490a05304c409c81171fcf199432d4fd3805e206c28f84f70d7609fc33b806701d63f9a07dce790c9200fc41d80fb03463f5c7e98103121a3d6e37e86ff1eb5402e75c846e9fa71cec07dc03f201619cc7e99029007603ec2528f870e1613d427b863504c21a1404f471385fa1c4a7e9d00b0ce600fc41d864902aa148c81480fb094a3e1c27a863d0baa3f4a814d00b007e20ec3248171205240b6017867304fe019c12e890d04a21bf449584f72057238472d5029805e05c4813c48d204b19cc13f806704ba032a750cea10115402e01f883b1cf2192465089011cbe128c009900b1c12144420787b70e5e40943c38acd959a1e22812c9d313de276c795897f13aa20ec13f899b2032309c37e84f30d7617543ff8896a01705c4017883b0c92055429190231fa6207c099851f0d6a019c169861b203a402c1748f30826720ec3248fd30f7615444bd89d30f0e04cc396901ca04717542eb851f09e54086033825d120d3e1e01d8f86a03f109c0ca8200921b09fc486501d85ee0bf45c1501b84f60654074501984fe19dc1364edf81e224ac37e88e11dbe13da80ac06b12f204f479e500b822e1ccc17e81310f22274c47b4fd38f723f4a5c1c11b05d20e9a01fc03f1f052da63158033074a25644b4872f0e623ff256bc6291f1a1cb4398900e841f206c0c9819d8956016e28f86ba807f067459e8b69007e083c0d4805b02da040c330c5f703fd083e01f900a81973c9c045405b892618ac02d403f96d200fc249862b02e2016e017806704ba3a9a01fcb69033a2cf440d81b30196124402d803f0a3e083c10886bb14ee0e7c253834100e9032e0178b6902e206746b486770c922b5c0d98e79167a032c3304ad78c4e183431b900f05be1cc408b8a859ff204da330c51f02e23cf40388e7509f611cc2f68075150a2e0c0e48bc08197067440d80671ad219dc0b8802f167a03ac28f80cb0cc22364041808504ae123435d466196d206740d98e7901d201c459e8f77020a03fc28f8d690c92019c33b81711d3e2b5c12b826904a60cc41fe82f706360f747fa87d50cc219ba56bcecd022e147c40d8b3d0d76129c273807511762b5c42590118e6602ba065c0eb1cf2019c0b8802f04f6032c80a848d202140560338171005e021479488d904ae3a7c35b86bb04aa187430f84a7066200ac1d1811900e9404e08b81309b531adc682c48d04ae022a5b4c19d167a06cc80986751b522da480a900c96d306cc313860b0c1a18f480787311a0a1924325829116d1341633a825d00ce0c644938d049b53404c33a825d00ce06cc0178171200636a280bcea1010536a60ce8da90c92192c14880e69b5305c4809867504ba019c0d9802f033a2cf46d48083011603ac24680e508ae09ec313860d0c7a094480787311ccd36a633a825d00ce236446e88e11d3e23ec128825304f60cc47bb83fd1b520c6a809c19d1036404c39d501580222b3a809cd690cee019c0d9802f02e2397c7ff849104f603ac28f84a320231aec7f3c2571fcd403e19f8f22a01b0974033802f08ae123408180e504f6094449585f711c207fc0b6808aa0170674736c5f7020639b2804c8fd04ae401e46f8082a00b3a7c12a4f2980ce3ca2801c4911ffe03ac13d8fe79e4e020a7ecc6130c12147c25186b4833b3f9c0ce8fd89a0b094413d8222833b06743248fe7035239e47eb8acf0206)))) (q (q (ReplayFast.packedGroup 6 0x3ab447280af13aa25645e78459088d07d6433858310c1018600a80610b721f646d381f5113e2c4438c81df09f507d63ec81f5187923b60c081fa83eb1f646d381f50b72194401f833900d6005431580610e722c444768e650dfa3772732c06b162213ec27b85eb0bc6126c452c7c71cf2131c79e8999035a22926eec7390f8e103c32883391cf2131c0718f3d13322d4456c8289035a0d5436f830908663522476caf7081e00cc23981550bae111c73c89591276038c4a4897d04f6155c2a783d10f6a14844764da78fb2369c61e4049806a01226d3c03f0fb201ac00a80610b7207d46d38b1115ee1f0c40b86730c9218ac019827f1bba027c27d86fd0e52399441886cd136e16f41d24e659cf2131c07183130f59377619c862b022e00cc2398155088e25644b18e9f129225a43d4824f026204d412b816d05ae0af477b4da783ea19cc3ec803f0dfe2c446d38c3c9ba739f44db4da9832a07fa6d3c8390c9201ac2078af717270ce413f87138e260f4257bc1951cf23cf23ecc1f50b72018408b8015007e1f6419c89c915ee205c3e1889f108e109c0ef88b895ef0974249862b00ce19d412989271d3e16f47c289a71c763c1c45386a108ba11843e384c7110237724e4c25d092600cc0b88ea28fb307d400a803f0fb219242498033204a2e44081816d084e262e2fb8d7c8fb307d400a8493006600fc0b890248fab131c76d471398f61b322d8cf070b6204c222ac6730dfe20e434e8d2b0d9907d603081f508aa19e4255829e8d130bb43b9445583ea064c22a818101ee3f4222ac03f03ea09fc0c98061103e16e400a83390cee115458884ab033a0a7c05584f51072103c33d838b06fe3534329c5c310c91156324881f0c6e1ce401987730f6a1f1c3e1847302aa175c41c855712f6260445883ef0d9a3de422141f580c216e43298689002a00cc08b8637103e00fc19c845503ea2b3a344c023004a241222ac679103e18dc39c811711ee23f476684550f8e374c3b982d70581194e033803f0672018440f86370b72045c00a80330c92055c33b827f124e3a0c79b88fb0b7a3e144da81f50ca617fc0818e6d10721b54366845d0dfa399422246538b721924030881f0c6e1ce408b8015006600fc16282d70ee61f1c3e18473020620e42218f330d9907d639c8171026205543e381f48b73045c00a803f0c9616e4315864d8e660ce433a85f593162bea2dcc5b90c96018401f8637103e30f40c9806b05fa1ccc08b833915f624d4752897f13aa252c73c85f50e0a103c41a83cd20360f3a2fac193107609fc80c8789079a223c0ce45b9807e0bf43998117147a00fc00a80610b72207c31b82fd0e66192c08b80330672019c57d89351d4a3cac28189d502ae19e45c985f508c23eea2dcc171103e18dc08b80330672019c57d89351e56237c0ab867906a636a44c84455806611cc7dd43bd86722bea030c061187a00fc00a862d0e620b7c03083bd0b72045c16f8455098e1cc431683391ed6295c32888011392211c30d8a2c8b73045c0c980fb006624d449b83ef0a2a112409b848d02da2c44055445588e605542d943bd85be1cc400a862d006600fc32582fd0f5e24d47668ea507de181c4e389d508921d647818c23091a1a247044061802a00fc030832702e2146c2638146864f0b7c3988117006616e2030c731002a18b4019803f0c960bf438987af02e224d475283ef13aa112461184931cd9005622a8da715ee0ef40f08af7077a0ba43958455007e018473c811b0346407475c89251e02249c4ad801501fa144200acaf7077a0ba4395801502360e9c22a81a300c219d431e8427102e40341dc87d51e8503f641a87bb0f15018657b83bd05d21cac31e801508aa19e440f89650772194c32685111cf2046c0d18327074e1c143ec8f430dee03f403043bd95ee11541de8e790236068c33281489de718a44008ef29fa710dc4808bb8877b2bdc0338455007e192c3978e790236068c75c8fd304ba19d43148eaf172a0c644ea892704a20f041de87909fa7115439d4f43806e00f47ff82890ee93c7678e8f4a9c6b274c4bd4af788aa2bdc6d3c06b19c3060451d4c3d9cf2068c7eb4af7802a115457b8c3d0ca21ce40d18e790c7a10dc567810300420044011807301ca189428585130db211d42f484fa987b2bdc01f80150672045c22a864b0e660bf457d8ea513aa28f440f85111727148c3c687910f6a1eec41884270e2222da57bc03f0672045c22a873105be0b1449a8f2b00ce3c8439d49118cea094a22acb930c7a3e1c5c9891103c22444033845504ba05c40178b9305d21cac31e811b124a0e9c19883451e023a8c495848d11c2115c04185130a2203ac03a81550a4612440a28af6972724445c98bc38fca046c4bc4b9388aa0054488803f02e209745c9865115622f0c08d8665098e0b541d389c906fa0dfc1c0880117352f0e0b887e502aa2f0c61e8139022a3f9a5e1cab111ee3a7c08d8f011783199416a4b9380ce097431486750c961cbc4aa8141172a27544f888e3125a2e4c78183bd04a12e5633a80671e8605025c9c72f0c96097401786290cea019c0a0808b010624b424680eb04a213dc6c383c1075a1bf440087b711292446488863d1f0e244401f8339022e1154017817104ba19d40338253124e23ec6d34afb8e660bf41634911807e) (q (ReplayFast.packedGroup 6 0x237c09b800b0105033e0fe80cf04052e5619482f493e723ec4e440fd802a0b840b980fd08162e54019862d13e6201c6c281eb066a16d45f84d85802a096c4f94d598b4606324f9c9f306a635645888e189ab3005407e89f3066a2e54019840b02e60b841938bf11006385c7328e7501d62d325f8c62d06da25042de8f551f1e1d643ad872d0e5e1ed432886651b9127ce5ca862d002a03f420582e10c922fc4588827f095613d427b85d50dfa147c41c8803113227bc4f988b11eaa1b34302875897e300546ac80fc972b005407e840b02e60b845f8880704b60dcc49e8e9f1d9a2e546bdc25b12230cd4033891083d719cc0b9837312862514796891714721a8434d848d0dfa13dc27980eb0baa027c0aa81ea97e303f400a8ca11202128c72f803d1ab219e41a98bf109ed3566205817305c203425d9c51f0d690346719833504b23a7c0684b959786045c6394b4d866a019c12c80831cf60da207ec01502e60b8407e80330c5a272447e88fb07de25042248f8f091a3e0c24982591c12200c6ac49c9826e045408b8b6c81fb06cc73c801502e60b844e4829101d203947ff806300d603ac01782590106237c4a18e5501fa397a4e4c1b3002a05cc17086490cee3e0c017818904b2265472f88071392046c186834b105a2e6c5d9820d04ed272631482590e620cdc5ca499580ce400a07ec8071ab101861b8892f0589005603080fd002a0782147c28f009e2652489c0331ebd16e633988391f7d0e9671b84f4807f20e43248912802b00fc03080fd1562005473c811b0cca0b541d38331068e0d141bf837d074a27242dc43a580c203f401f8015187a35ec1d245b980d62c440558f3d093612a40da85b892c300cc7c784490be6393a01fc0fd007e0d4c32886791e96214442b87d900c22ac473c811b0cca0b541d3834507020df435d84a70b73164c298814e807f018407e81e1007e018413f867701fa2ac400a80330c5a39e408d866505aa0e9c198834707020df41ba89611d6a39e47c085b892c3147c0ce86bb00ce12347ac82548b73103c2dc851b098d16e641c8d8b037621921d2cab10236199461e8f0105a904ce019862d115225840ec40fd81fa0e94099810317c504ce03083a501fa04cc00a8d850e560ba473c811b124a0e9c19889c900d62c446c38f3d08e6148c0aa814516990e9607e83a50a42148c04f85b91c631f5c2ac45b9874a148c2dc4afd8eae0f563da8558874b00fc07e83d50bee040c27d86fd203226dc2de83a487ab00fc00a813301fa20ec0308d850e560ba440b901d1cf2046c1d3892504fe0c441988347139201ac5888af701c63cf41ea8295036a05144a684250e5221a45b5895b116e055457e4d85802a39942dc43a581fa0054099862b00660e942248493162116e6397801501fa04cc315864b00663bec4b48b1112b20e9207ec1330c96018400a803f106a16e439582e9203a38c407e8ddd0236103c1d38925060239fc4ac8d8481ff03fc08287749b0b39e431580330892111c246849308b201ac58880e31e7a13dc14486df1bc6361207ec061002a192c09985b90e5603f41748e77020617cc08d81a3124a08041bc81fa9cef0184718803f002a192c09988350b721cac80e82e90c5600cc207811b074e24941808e7711a639fe1988e9f12923c041e7806b16222bda73bce79091a124c0358b1101c63cf427b82891bc6051436f8d8a9c63005409986ff007e018432585b901fa18ac0198e31020617cc80c84f51cd726dc2468e7c9c631bfc41a840f02360ba4395827f203231ec2f84be984fe33446cc82a9052903f603080150c9604cc01f85b90e5618ac01984730a46111c80e895913a603f22dcc62b0e5e200471841338c96018400a8033007e04cc2dc881b17d21cac1748b8f0c6e0ee42468add0f6a1f5c0c984730a46019c221811b203a256449283311ced2fa62dc81330cf20054019803f0c5a39b47328d871c1203ac588848d02e2019c73f8be89ccb00cc23987b90a463e3c0aa8e589b5b183c6d3c017009916e60998061002a00fc41a85b91b4e37741a98103132213ec25385f30bd2077c23985171b5a16244314ddd9cf2046c0d18eb89b4f01842dc872b0c6e0ba440f81330cf20054019835313221adc24684ab04ae05c4033811b0116249446c88dd06622cbe74f85bd10cf3dc422445b98266192c00a8033007e18b42dc886713b60fbc224848d06a6040c27b48678e5e20d46118bcf05ee2cba2dcc7b70e5e00fc41a81330cf2192c03087e5002a103c1a985b918462f3c17b85211cf2046c0a981b510ce0e9c29782d50bb20d1c1ba845910c63612433c6151e3916e609983530e5e0054316867900c200cc4ed89d507de24fc22487570ea2123408d82d70ffe1ad427b860d0c6218ec07f81050eea0e9a099c0610c960054019803f0266206c2dc872b05d218dc1dc87d708e6148c08d901d124a3a2c198846d000e3cc22dcc677006618b439780af12b23e3c7354133807e018432580150b720ba440f8637077204cc433855d028d219e0998061007e005432585b905d21cac291811b187a4074492806710c30cc47984133802a00fc3ec80610c9616e43958637103e0ba41dc81330aba39e408d8bd5124a052c1a381b511591f6633e80731dc904ce01f81550a46175c09945b98cee20ec019862d0e5e) (ReplayFast.packedGroup 6 0x189c304860b0c1a184418c8b5f201d3eee39883189f3303ac7bccb0f002a12ec022802f00ca3e6420b81a51f7e3eec2f981fd02da3de27dfc31b067a045c4648099124e09ec2ca83fc9f77005425d80450c92148c23789671d063c2a7ccc015005e2c3c0b88f7985023de27c0c8310d953de603286730976011432480c311ce3a5c46d89bd0106021434986ce9df7045c4644b0f802a12ec0228649194200bc0328efb0946397c27a84f7001e004c01b803d0b3a1bf4392871f05020f7458785f3034a054c290822508de3fc44b38f6b822e255a587c06501da030c74b8677161d3bee00a8ca100ca12ec022864901d63dac72f88eb00260a0406188e91dc211bc77d81a51d713bee01b80eb005e2404089823f01a23bec08b861b201d3dde4748ee108dd3dc60758065005e0a0404c8115022e0c347bb8149054e086c14b4f6b81d600546508065097601143248e5f001e004c01b8f6b034a0a0406188e91dc2402a7b5c15502260a9c1408b1e9ebf3a7c7a1c67300d20a0412d82509dbf20cc0bb801500ca0a0412c8edf1c353c9e0bb8f2580ca096480b8e1a9df700dc2518efb02260ad415686b88643064c1904f1d8bee080277dc10f002600f477d4f0b80ca19cc1408f249df7069408889d89def13d4246862b0066234a772c48d01553aee315803308913a9e315849304be3a9a08fcab1023d3ad603288b31c353a8612c84e89d1700540328033050219dc7c28099136e3bc437e86490d9d39fe17483a09cdb1cc4006891c9c43239c4da8673002a030c36780eb1eb5386e03282811e1536c625d80149b0f095c0784d6985ae0b847f64d2b918223da5a6c2f705a92c3e4de86ce9167003449541a980d20262068c0690ed9026e17081368133030c46488e8811b019412b8083050219dc7934015802a39ec0d480d1002a0234035809b04b639e461e8855066a102c04c862b1622038c11489271d3e16f449e8913132a361c395811b012d02660468c3d002a01ac04d885508160cd473c81a904b603445e18099132a038c49e8e9f0451215673c82911f3108a613d8b0e8137023403581a9002a39e461e8b1101c63cf40d6809b091a13dc27a82a91ab202ac053803904e1026e046806b1cf22c4407181a901a209e43158c3d013619241148014813702347c140998c7a00ec22b8511013602640aa8aee88ab34ac2dc422984f6102c12d885508aa08ac114822d04e22d3242ac27b04b60a5422a82a505460222218c72b05a909e631e8f86811b06a40688015011a09e473c8431091a124c31e8457002200f42898511159e05540c488551e7a13dc27a81b50a6e1c62218c33504be00bc7514279811a00540d4825f005e034414881b30cea019c73280e5205624aa046c0150352097c0688e79011a10c424684930c7a115c008803d0a26144456781550816062442a80e31e7a13dc27a82a9036a14dc13c88b30111215612f8854886310c40464b4d88560222597c3d307a20bdc19882d4932b0b641998368811b06a4339801504be00bc06881b31cca265449588e1011a1234249863d08ad284e47b813092873a7c719485595de0ab413c4431802a00bc71041a9802a06a40bb8430835306a470d4431802a10c442a840b081a39b242ac015035210c419a83530cf20964033802f01a2215407584f7091a128c04588d9165e237242ac067005e020c5a688d911ba237c16c8e9f0b7a250c395811b02d23dc43ff819b091a1124251443183520d4c00a867904b239e4033802f0fb203446b482911d7606cc2b18fff01d2039442a885d1cbe01c407581031f82020c28488dd02aa175c239852312ee153a0d4c0d1002a1924218816d02ee05cc0358b11095639b427b80a70dfa003c248867701c606540d4827b081a20e416987128863192406880151cf236c40358b1109563e0c61e8f3d15ee13dc27a827f081606b437e87250a3e356441c84311cfe284c39c88cf0cee1c4a73fc83b081610c40fa8bc89b6300bc73c864901a2005433b825900ce39fc0d98e6512562384041808b01d612340728f3d09ee09ec14280210dfa147c07888331b61399603382590f7e3994129404f809e0a5273fc27f005e09640338e331c4224ac24688e1010603ac27b86fd0a3e20e40784e7b82ee05cc61e4e7782c23562732c3310e563c8a727c5a9031938de4a989629c4338cc03382591d41264e28589929c3300dc1224d7b927a0dc21d8c5230f1503f608d83a681a303f400a82e101a20ec40198c3d113718a4249825f1c4211221d8c01501a2201c07e82e10206096c1d88deb066a2f8c2068e63124227c46bd84a509ee13d437e85d50be61ef444d4d7b802a03f408183b11bd60cd4068825b05c22f8c731893d1d3e35ea1d8c0fd020603441d8806b00763e1c252863509ee13d405482af0d0a17da1d8c01501a2201c339862904b603f40818f5b0d3626c44a389a711620b840bb837106e638646e483b11761386600a8177005e26ac47d82e1139137261b883ad06e5258647d8136811b097c0bb802f011a022c075800b000e3fa407240d181fa034461e473b8f522742068c0fd0e7618b400a8e6d1006040c170817701a237ac4b08259081a258c4a3837281a305dc019810305c2372420680d09b9305dc0d4825901ca09ec33b806704a227ce4f989269b0b00bc4a0894311f6))) (q (ReplayFast.packedGroup 6 0x45401d8ecd07fe19e42ad8c3703260a7c37c80ac87ff3bfc0d0802107fe18a400e85e596a621521ffc11b0e66388a0d0c11b004e00ec65084570c4e1824305860d0c7a2d7c16f8e3f07fe04fc0d0883f1c4a1792057c64b015d17963ab89d70eb21edc3dc8b3d0ffe213c72388b8834332840f58673096a068426383d90cb23eac42541a18ce60b7c3238e450c8e19cc3ab89d70eb21edc3dc87ff167a391c45c88bf063220c437e81a087ff38fc08d803b08ae18f416f8609004e182c5af860d0c4e32845e5864b07fe07ac33984b5063219644db89c70f1e1d5c3dc809f15f90ffe08d82df1942046408e8115007625a44e3875713ae1d643db87b90ffe213c59e850d0cea22e445b88450c0e179449a8593058a0b0c6b3833105ee1b841ff4e3f823600ec22b863d0c12009c3058b5f0c6a189c65087b50bc2271c2ae8e231795157608a811b05be1ed42f089c71d9a0b0c17b82c5066204f42ae8e3118e638fc3cd84011f661fac59e4e3f8fc21f9c4278fb29c6319cc32c4bcb8236009c18d803b1796328422b86270c12182c306863d16be2b6476382df0f6a21643ab8da58c9219cc7224bcb823a046c0108115063600ec23886c1032a06cc0d28bcb1b4a194442c8ec70c361ce42b48e218a3216a405384ef09ae3d2a6d2c7b5008a11c425d8ab912ce25bc77f88f91ea625ec6d281590f86055416f84950272155c00181d70181369623884771913055476b4bcb86361eb4418885916d312ec5aac64915722a1e77089b705021b1633b86d4895b19cc362449f895a127c2c94a858c922ae44eccebd0da91e0e25d8ab91d7a1a52320c6470e663aa21aec437045e08c424042e38cf23d2a0d4c01500ca00bc25d804501a20a0c08b8f6b013226d40d48ef0853b0a74115829883531bf434a411f848a1dd417183a681a300543248045097607ac06881a90c561aa408f867309760114324828104b63d0c4938e9f1d063b8418c89a7136a11bc51c86d50a421e0c579411f802a07ac0d48649008a12ec31586a90ce6034408f835d021613fc2f98733015e3bda1aec6490c561aa4339803302e60f741ae8967136a11bc29086411043027c71846418ce61bfc3ae86cb06361f1c7d3435d82e60b6408b88f9026d06a6068811f03d600cc00a84bb008a192414081a90c8201a433b88210186032407584ab09ea13dc2f986fd02e6070c36789b7136a23ec741858704a20d7409c4821802a047c0d4806903d600cc320830d02360a044738e971d0626f47ce84bb0c9219dc2c386d5066220cc7f046418976011432484731f262ae439589671e463a0c2a441a9802a12ec0f580d1023e0a0419b82d9035200cc0228649095613dc37e8069022e3dac28189b5126a1b3c30282c48353045c0198015008a03ac0d440d183d6005425d864905021904068882102363fc456b86ff16d120863248045097618ac3548281006601a408b86730c923dac0068967136a247423786cf0e66148437f831b02b11aa60198f9081a3190400a828103d612ec32480d1201e046c19e8ff10e5a1aa43168677133639d44da8a9681a3005408f819300d20344320828103d600cc25d80450c92045c7b588c112ce239c47b846b019211cc25584f5015617cc0b681c3026103460f580d10029190600a81eb01d603422c5c61b0c260c6c2638fea87bb045c01982df0e622a12068c03309760114068800b022a045c7f8862d0b15047e0f580330c920f740d286411042047c27f85f304023b7c20f411f904205dc0f58015097611cc75a86a91796047c416c5a90321208632083dd034a005403281eb006612ec0228417091e2ae44b389571ed604545aa8ff08c8300540f5803301d63c9c32046a988e6148c6d285010a6a15d428b464187ba105c0d28015097601147b843dd802a07ac076817100663c9441086a9002a07ac25d83dd008a1902410c01501da07ac25d83dd00ca0114316858b0c83045c745458b8c92403c3968ed487bb05c42398bcb0b5201d42c5851683d720844ec83dd03d619042528e3e8c8307ac65086731f0e09e42528f5b0c4e0b8440384f504b617dc34d8f571de507ae65086730c82144417088070c52129427a825b013e104c0f5464182e632840aa8f8704f2129431382e1100e13dc12d81390dfa1a6c79688fc87bb276408589d9194219cc41080150976192454385110c523e1c083810d0c6a19041ee882d0e6239144eb482d900e046c1a5882d04b609c46444b0f822e39b2543c82102e6276465080150976011432481551f0e09e431382e1100e04e447b85151dfe273c237846b0a7e1d6a4ecc82113b20054140801504be2c3c54380ed00ca12ec02286491c423a0c70d4eb5805e011408b8eb4950f05dc00a8065005e12ec0228649150e020c0c488d9034a3bfc460846f022e1484186814c961f05dc58749d9802a3de47cc80ed0946397c0d289d89f3320840bb802f1e4a00524ecc4f7001e004c01b803d0e4a1c7c4ec4f79904205dc00a8b0f805e03ac7924821802a12ec3248b0f0ce63e647bc82811f0e09e425286270c1a13dc80786fd0e6220843674d51882e06946a84f799f322c3c00a802f00ca3de40768f5b050219cc00a84bb008a192471086cf136e3b8423785211ed60c344d14f99961e19cc00a84bb008a19240758f99050201a406188e91f0e) (q (ReplayFast.packedGroup 6 0x22743e18873194610cc50240d78a0205142e5853501ae175c50681cd8b3a14da06bc7e5040a186406b81cd06c60b7c1798a00839b1f940e6884a81af1f9431186190f9e035c1ec81cd86721a1c50141c1807610dc07d802b029227f40a581c1007614043f2853506360ce40cb8a031622029c05485a902c206341c141c18c3e18642ba85850a66171c2df85c9141a28442eb81c1039a28b44fd8a051076063459e438f830215b2095c16d02e615b207dc0fb025611da0f1c65115b1057e1068b94825703ec00e80210076078c05380a90df2007c22885a902be008400d811b025630f479e8155031a04ec1c1838f072a0e6c19c8b371662103c17e87c30e721dca095c11b0df2007c2388027022a10dc25e80450e72141429988a10ca2241442b8b511d8e01a419c86d70f6a0bdc09d89270ba63cdc4bb88c90baa0b0409585568a0b1be422880450236007c0af8471022a151c5c2867d0bca141403484bb12d5151e25e811b04ae16a40af816d08e2009c08a873d0a0a233c16c854709760a0c55c89671d4a248474882c1132a18141da8a848a8f194450c450583020e0c0cb815503160ce458244bd8236045417e8733060e151a0f1c5051622078c37c85190aea00ec01080ad0232046c00e82ad05be042c13e819702aa062c2fc84bd160517e60aa8197045a0a4c58041e382162c4408d80fb003a009c3ca811b003a2c440cb80eb01f611442828471022a00ec29185f903c6175c4f688188f2b065c0758471086e01142fc890504fa01a436d8e89017d17e655c8ee312e1078e0aa81e30a9d07a63d7873105be0efc16241e3930a24644be88f912f63b3474f811b004204543ca81e303d205b420780ad04ae064c33a83390bf22bec127813504fe0b7c3288847113e04fc1b1497189760a0c06246f98a0a1be207dc0fb0076141422b863d0c161824650801d004e008408a811b16be0b7c28c85a9015a029c2418339058a24d449b8f2b0a2a1b5c2fc849501ed03ee01d84570c7a182c304862719420074013811512e219cc08d8b5f05be19240a0893901f5265e4188ec692e300ec22b863d0c4e328400e811502360ce452b88010e1e192c326470f8c1a1824387485587060e54167480f831a042a3fec6a500291e8e13e85548f2b102c4cb46638cea09f40348f631d1d17963408b84890718a44eb8ec118e50c1e7378b5283432c4479e413d9afe212c78240d7860e212c3e783d8803b0684238813d1796035c2888483003a24d473785230f45007606b803b023604f45e587330342008408a801d186e064c05484ef1079007609e8bcb0906035c28881a1003a046c33986470e6611c429187a312ce3b8475689b70ce63e0c25d8dbb0d1a3a4a241c0d70a22068408d813d17961ccc2388021022a148c24189671dfe3a944bd8c3719c205542a9854f0f6a1eec2ea884f167a205c45c40d78342035c23b43ff8cea3aba06bc11b05be04f45e587330342047401081150f72035c291848312ce3a9449f82c50bc218a41ff448388e21aac2f240d7827a2f2c3dc811b0e66068408e864701ae05544d186470f720b7c39982f712e21ebc7668939138e277c3aa8789106214642ce87ff1066286a06bc03b05be008408a848307fe146416285a9126a24dc0568f2b0a2a035c0018134890719cc3148e450bc10ffe01d83370a32061c331413d87fe120c323811b0e6604fc09e8521034211c408e803b0f463bfc737897b13b611442ad85350b7e3aa42e485c71f0612ec3ca815516f62d9c599877f16c51e5620f855d82160802241c3ff027e04f429081a108e2047426386490f2a120c30986710aba0f6441887a31dc226dc5b4802100362c447c18095096a09ec36a47a38c922ae42338669896a3e0a2aec4830c16184c1ff84c7027e04f429081a108e2047408d80210f6a06f42ae85a90a3200747da876b0cd225ec77f8ab91f0519a6010801b0a9a32246708fd705b212ec68a887116a91576238803b014e2c4451d8ab902aa3bfc4bd8b7a8907046c08e81a107fe131c3ca813f004e120c3138609120218f45af86730cb2271c2f08f150f6a212c1ec4483823604740d083ff098e14cc3ca8437004e19a409f813d023218943d2879f0aba120c289455d88e2146400e8f83170a12ec55c859312ce3a0c2a48401080e1ff4152880f17f61dbc404868505b215723cac61b0c1a1e8c3ca87390a32120e2d4859d0b4e120a2aec6ff1a21120e010803b014e28ec27784d7162205541eb86b5097620045b243ff83420474010803b07fe131c42c86510906186c710873889070ffc3288533098e06842388119023a046c0138021007610dc41f848312ce3bfc49f897b1ace2dec31281550d0219fc51d85a90b25120e1ff883f034211e43288859098e04fc09e852108e2046c0138021086e1aac42a8ec5008a11b42fd855d0c4a28b431e88010fd6295c19684828abb14841ff81a108e200843558855008a11b430185fb1d8a11e42998119023a1a0433f85930aba144a6b3c6270c1a18f441f87b50bc10ffe0d083ff0ab52bf63ac89d70ffe2004422cb3d109e22e21ffc1a107fe25ec08d87330a4211c408e8021022a14d42ba885d0b7e171c28c885516a6259c7528c3719c205542a987bb167a205c38c88ba903319e43888b8f0d6a206428c43ff82361ccc0d0811d0042) (ReplayFast.packedGroup 6 0x2364278c72f0c52388a050c5f302e203b40178065008a0d4c05088d91182045408b8ff1061a1d14807872f12e6183435c86b7091a128c3ff8eaa814300bc0428091091a189c30686370d76403c16f87310ffe1c8204ec171005e104c0f381950d0e045c7504093881e065c0f3408f8bd6178c3088c890862024c034808e8127046c186834b0126164c03681af0692028404e816a8863126c25f86811c79028608d87e500da0d2401586211e45024e08d8529029d023e6448ca30066046c3f286110be6027c20781970126123425580a1011e18ac01586170c42359c13e8b2f1cfa2532049c5f3032e027c2078c89194600cc08d861104ae178c02284f1007200d4049809d0abe230c0c5827d15a228040c98261096a18ac33a84f715c21bf438b89070eea20042184ae190d60df41bb8927183e2e04093c12711912b462078ad09187184404e80110be6065c04f840f1912046c461816b068a2b460b9842f1701230e723855f0c2202740498c890be6011404f8197081e046c0a782f70cca02c441a88c317b6253c7a78e8f08b22fbc5b581cf15c1157e01a80391912046c30885f3013e157c23e84d309d6053c0a587750cca02c4151856289e3322408d85e30be613c42af84ed0296062c0ae806d014d13c66448ca302361f942f185f30ace391c0a7814b0622062c03683a902ba0594015872b014e249430b860f09e2041c086866f15a1328e08d87e50bc617cc21b803b0056391c0368ca299131844022809f022e251464483391d6a01a45e58d7f166e177c52b4eb592561b6a74cc4a501f5322630889450bd6178c6448021023204740348675000a2c3c32884c710b2165c76385930c36126c736c4bf091532263088c89128b045c12b85f3008a027c643819300d2104c0b9833705b22f2c4a28368991301a433a8c888c23178c2f9809f0f561844031802100da19d474c81171d6a32260028f7f161f011432587331cda2cdc3038c88800b011417b831b0c9639b46bf8b37000a2c3a75ac40f032e0ce40c586db04fa27b474184c71296054c17b83ca9d33184403680210bc617cc7238ca3829e052c0c5830c8c231eac2f585f3013e1844651811b0e563a647f88f2304b605cc4028cfd069206345cd4e998c22328c73a872b02361eac2f185f3013e3a6416a89ad02913a6641a8197081e046c17b8bdb1d17253c79589c09ceb1cac26387c70cca078a651c7ab1afe00cc3158ca30be6027c20781970be92d4674f86d68beb0ce408b867516a2192c39985f496a3011432884c70f8e1ce45a88dd110622f6c4a680691191328e0228ca30cea39b608b862b1cb201a45e54ca3898e1f1c6514e598c961ccc48e4d7f88ee09e2308c7ab008a027c2ef86291afe34cc21b84a5007638d407d8611005534ce39882df022e00cc6994d7f813e177c3d585eb0bc617cc02285d51afe38d4710c0330c52388433a8e49201e09f420786290cea3924807819700d227c44358347068a249c4958825031616f474b8c31089202fc1bc8f689c931cb455887b7015e3bb24f8c11b201e0b54332864b0f6e0ffc41a89f1112d39163968ab10eb2390605789c69c43104c0b982e117e2388471fc73f0a3938d623b8f869c430cc47104d7f82361f94307801700551eae2f585f3008a027c33c8c8709560d4c01986b90d76189c304860d0c6e1ffc3d58e3500d235fa71ac7ff0066104c0b9882905c22fc43fa8e21866a3c8a6bfc11b008a403c207819704fa359c597894d129e16f47a78919019202fc23884b51f29359e4188835098e394a699c7591a3301a435f4d158c9634463978c2299c3199455881e2994721646af434b861a0d2a644c9cd190e027c2888b370f6e3c4a643c56519412f6e13e83d2979700cc0064b95806601a47b545df8ffe200440183530956177a5c2c2a508652dee26984eb1e951d363e3874c96d30ce452b49a584ae01a40c9827d066a26923a2c8590ca222ac2b08744938b00cc3168447138a258a4cbc3d105ee265a5b1c47119412d5633a8a0511cd2cce3048b32966f18a47ed4b338c161bca53ec171005e29f2598c7cd1c812be63168af8960b159400a4b039d4a252c1e74b0186ee1ada50dc8b10d9528663978e22942324e4507c339140d283619c8a0b8e62281e16f8a02940b192c7574a03822e0b12500c2570cc6064a41bc6b50d7a1bf412b827f106d27fe48086b493fb001c0ab49fb8e86164a326c6290c9927de4808adc92e3102c0b9899492d71eb469d8d370efa34ca48cc62d114300cc223489d924a24c455882f70f72148c3258e871c6a154a40cc1310272045c64347a1806639642214795840e1e8239ec53b1e7e1b5237cc1a30d47346479e4687861a1702311c1a517b5187e13d82548bf301a433b8e9904a917963148e488b9701942e3c02f1ed516fe2d788248b371cbc41d87868adb105c20045478d4604e2282c6790dfa406225ec55305e7260c4e741c18f721caa06bc0d7007610dc07d802b0c22115c3f28207038206940cf81a3067209f450189ff069a0a4c0c08261015907063f28205029227f40a585010382007c2e382df0a6a280418482f28383281c61e80b9021627da06bc03b086e03ec015861108ae07043f286230c3e186406b814f1416148c18d83090672280c0b2859b06aa2d44508857b0b121fd428c8a0f003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c2f9809f000a17ac047821b09d6228c0c786bb0b1603b40e1819310062c922c5c005011e086c04f8aa9155a22044378aab155e15841f1814c831f001404788a300c617ac2f9809f10160e442c5818f01da05d454048a389be1334068480b80c617cc04f80050bd6023c10d84eb0f562a6c552880b10520e4c54080810155202e3f787f5155e101c3d8c83306351eae03185f30bd6178c002809f01da02e40e180ab072620a42c684c9163d13ae54780ed182e1bfc25584eb0b1602ac1c988290fde1fd433d87f1183a101c608880b066e0c3a2c5c19310522f443f787f5064a101a275cc1b0d76200c0c9421b89d6136406841638976338a047c09f000a20e42f9840f00c60a0c2f18e470f56162c0c5815d02c6086c0478b271756073c0948aaf194a0ac4194843284370a0c6688a8d1a36086410d814e8f57391c2b380630be6065c04f8005081e0a0c2f181f510ca16443f7818b0f560a7460947ab832e0a0c0478c19183622040a68c1706120acc219458b832e20e4207828318663074047cb85054a08b414d407386720ba2031c58b011e018c3e38acd1456001432485eb0bc6027c26385090d86228c03987aa8d871b0c3d848a3960a130425a80630a12023c2638e79013e00142c585f3081e2b345688a2b0c9217ac2f185d5114618dc35c8745035a053404a82a30625228e41c86ff095a26d44588e8313de226440281e1161e375443287fb11452c3e33986971775162e04780630f8e2b342f585e3098e19742c58709004213042454b03857e1962570c62d1c692b4627684db00292b3626f84cd00292a365a48acb039e2f22515c4eb09b200524f8c38d06f624924a2c7fb10c9245616b82e105be3172487c17306dd159600d8c4080c7023c002809f098e018c41c86c480c7023c2638e79000a19242f9809f0aca12d400a847109da11dc3168063029e246408d89590e6231fa031c4b51cf2192417b831b0cca103c121873100c6038c13d83d31336252a2b2c5651609018e0318f5c91871fbc4324565811e131c73c80050c9217ac2f185f3013e130426684db09a615943da8709081e230c48787ad02a621943fd87ef032a03743a082d504fe19dc5c98339110232fa487c08f0cca0bdc2f185eb098e13042b287b50e1200143248bd70f5d230e2f185eb011e131c3848e79000a192404f80130042046408e811b0b26230c17b813b0f5e025449a851d04f625fc2dc8e5e91871d0456c86090a3a115a384c65d0636046408e87ad0aee164a2b2c4cd09b2023c26385f30aca1b160d986c08acb0014324809f0baa103c2b286c51c5907a608b81e88d8b26d44588e8313de225c3ff88030d76095c0c9806704fe3c322b2c801095a27d444b408f800a027c32388330aca005425a808f0d8a1edc3978e7902362db45898acd179d1b16362894f11fa159400a84cd011e1cac26d84d90982001404f88330c8e17ac2f185f31cf2046c2848b6d03ea103c38487ab012a065413f8b2e8f5701ac0388b910e891c26207872b04f62cbc2f882d705ca0ba45c281731596070c09c46c5811e159400a84b5000a027c419864712fe046c7168b6c811f159400a84db099a136426084b5000a027c41986470bd6178c73c808f0a1214443ae87090e8a276c03881ad12fe025413d86c48e13001404f88330aca005404785090e66133426c84c1096a191c2f585e30eba1c243c8852117aa1d1631b859317f619ec35a470985ee0bf40d98a2a811f001404f88330e66191c3db808f179e1e2429082f705fa3f8a047c565002a39e426689d51d4a023c313862d08ae004c3d782f71c8e053a047c0050c8e2754399899a800b0014047430388e20052121ce79032a1c2457b41e3846a090c120823b15620c0c0f1472192ce24ec48c404981ee012238bc4710c2f12d400a461185b6398a2afc801013b18a43ac409385fa20d45818afa811f1a9458240058126001404e808f0143045c02280690db6249c4958f37179628346bf408f813a17cc04f8005081e024c218808f003617ac2f180450baa028412b867504b6139c2748345068e164c28485df1c42141a274c92505d2177c4f840a1832e103c13e86750f46139c741894b165e20d43288d66813b17cc04f8005081e024c04780510f56064c1328173085e09f419a8293174239dc65940058126023c00d809f000a0c3404e860d0e5638d42ef89730c5a391433a80a10f550276002900f1e460d2404e44e78e56177c3148e488143023c00d80050696024c2f5809f0cf212ac1a98193013a0d24791860d0e5620a435a409d8be605cc0028745011e006c1a58093086217ac2f1809f031a164c28485df0f6e20a42b38bfe800b024c00289450f5500162f5809300d210c42f18675000a2c3c32884c710b2165c763814d0e8606bc2c940938be605c404f85d5008a00bc04980a1082603b4032809d03ce06547508117061a28aa04ec02f09cd024e0768092811f17cc022809f0baa023c0768171013a024e049890f1df209f47b9409d8be6023c0b880ed005e0194022809f0baa028404e84e7922a237c73940a18142095c2f9817101da00bc022809f0abe13a433c8353022e1f9419f900f059a18341ca8389072e1ad42738a8b151a222454140a18abe19e4050455f8be605c4076802f00ca01142b9825d022a045c0418ff10e8a) (ReplayFast.packedGroup 6 0x252431285bd13de189c44b85d509f21234220844c80ab1e4c5268a4b02a20154066845080ab1e7469c86ef199e085c3c98a4d149605443138d891aea015417f8d91000a15045a342ff9aea1e7469c8d890a721f1c5a3831f116a240c52b891f05fd0fce3ce83e507e6068c61843f39a7206541e28ccf1cf2054c0108f3d07d3173443286ee817b1fec43185c30ba236441f482010ff6218c2e885c31b2202f41f4cc31038e2d1a05ec7fb10c617346c185d118620f940818111017a333c0a6821905250f962e488630f350f8e572889315d50f8673c8e0c809b065c0264365806218b422383ef139a24ec4be896311c61cbc29187b906c90d9e018844712c6238c0028e5d0116020c1a9848d01d60c521b2c3e10ea21d5c075836506ce020a1f0c7b90e5e153475985e50baa12341a984f887bf11f433743a98ca21c444f2434f8062226a1a6c7bd0fd6366c1558c9a867709ec33a855480b311c4246805909490876239877084371ffc40085f71175076e3528dea83ab123427c41d18ca219fc4288f1883930d342c8834e838b38ec2b78f00837f0cc4797833e831f200c3a889a10e5e22aa0bfc0330a05027e002841b0401023e0348c08811b10240fc4081822e0ef2031c6b90d7620a431b4005800a17cc031808f031e0204046847109a62ae44b78f530502011425d806910163f2c061408d800a023c451821b00c6178c2f981bf013e02340e4809f037e001404780d1031e228c10d80630bd6178c313860d0c6e07140c980ab02fe19dc055816d0c9213241ee848903aa02a20e2c063013e18dc3068627037e001404785f300ca03b480786490e623b52046c0d1011a064c0e241c9813e001404780d11146086c03185e30be618e4480808d81da05c4017808d038b1ae433e84c8813f06fc002809f0dfe0014047818f0102086c03185f3013e159c723821d039227e453d8ae7038a074443c8885152a2a2c5758ae907f20fcc1cc8abb157e0b3415d8ab68393076c0e48281161a2c8c5b983fb10f22dda10ecac5168a070c1408c2f19960fec1fa8d9910661eb20dfc005011e063c040821b0bd617cc04f8413037e087437f88051b2e20ac2c88b45039e35645e2421d843a0cec04785671c8e357a19dc21d000a018c2f981bf0502027c209808f031e02044198cd10ace391c5a48d9d1b16070c3c08c3307ea25aa10ec5f300c606fc0768c87000a023c451821b0bd6178c04f821d0c8e217c2c4858d0b221fbc3a286bb0c5a1cbc709421d843a023c14bc4c70d81087600280630be60a0404f8413011e063c04083f907f60fcc6538cb3066e159c7238ccd198e1e0419d41bf8be6027c2098005011e063c040821b0bc62b142b38a75158e21d44408acb15921fbc42f817315060c6c7f2815d1ab1063e27684db01a1020604f80050be6018c047821b1146063c1f283e9037e020471485eb05020a5c30a861b0c1a188410e8739177a20cc19b8cc0852f001403181bf0502027c2f9808f0436228c0c783e507d2020471482971066330419b8f22852f0f841f484c70f5a3b1c3e986090c262f4435c4081852e0ea41c98391015603b414080ab15022a6c0408aa487531aec0c9828101da2ab44378aae852f0a5c35d8193050203b4554429787260e4405580ed15a62a2c0408a9e837f00140318281000a027c37f808f031e0f841f483e5043617cc5548cf110662c8c0e78ba7098e1eb43e387ab104e0e4a0c7c005011e228c10d80630be6027c0c7827b07ce0f7c1d481bf0ce618a440086ff052e01a4810890704ae02ac1c9838b1bfe349c4198914852f20044138c4715d2070c5ba41bf831e0a940028063037e0a5a10ec60d0d6a1ae43f88829072106fe1d4818f054a023c1ef83e7000a228c10d85f3013e08c4116821d086a13ac0df860d0d6a0e4435c41bf813e063c15285f3045a10d410e82310752023c1ef83e7000a228c10d806307c60f6441987b715da312c07681bf032630042b0c3930d7513ae03185e3000a027c30d867d07c60f6441987b715da312c05c84c91bd10f8e04f85610fc63b1a1d4c18f054a023c00288a30436018c2f9809f075218dc14b822d086a207c41e819b0712186c2b387728753023c0c78a7307be0f9c13d8005011e1444315809f0dfe018c25d86491f1a1cb4791875d0f8e23d20c7c005011e086c03185f3013e0a040c786ff1552305c0e18b22831f00140318281031e023c451821b0be6027c1d484eb07c61ec45578cc101da0c3419b8d0689d718dc0318069000a0a0433b808f1146086c2f585e3080e20c4275858b04a2095c41e86bb0d720cdc406861b0cfa048416a458b80c601a40028281125624b474b89bf121e162c25d80450185243e0318005101701a414084bb008a03222c5c2810cee02e476444eb850219dc29d8c11154224b405c89bf1d910ea6002808f1146086c03185eb0be6027c198853b1d3e24f41d4837710790ea631b83a903361aec30d8bd106521f743b943a9866210243ff83a909d60dbc12c80ab02c20632275c16d02ea02aa1d4c40904ae243a0c7c00500c60a04002808f1146086c03185eb0be6027c0c784eb0b1603b43d583a9190d1eae40086ff19dd13ae2c8882907260e4405580ed02e22a020c7c09f000a17cc2f58063011e086c27588a3031e200437f8aa919de1eac4138390831f)) (q (ReplayFast.packedGroup 6 0x13f431c86c0824312ac2f540dd8d62098c392806304fe20e411f823b0e2a0f8c07582b7053a217c6cc8a511a9a293c4468887067236746cf88231022207c3f18ab1024203740d581dd169104860758c330396080206ec0dd0fb213ec27c812109560354227892490bf018c14e883904fe0f8c07587251126222c1fb8d6b1bfe0ebc40f8c490c7203744b547158d62098c39280630e2a174442f840f121e21e242fc0630e4a1ac413187150ba217343d881f504fe217c19c8cb3184a0a9c55e81cb121d217e5588bc08f6309fc00d80210f2e21e4609819701d11e5e010801b054e0a7479e47158166219448f880d0af61ace2c4851c8d631c940318839081a0cd425f82a705460a743588d4d1a92319c44382591a9612ac53c87ef098a2192358c40d10723b0c4a28d9900be221c12c8d9f0acf12ac3fa82a1015512fe19a840d04fe20e46688cb3047b3b0c4a24063847e08f411d822b0cf21c540318289020a1a9446b85630dea0394304858b10c61fec3f786b70d6a1bdc1558acd081a0cd46a48d47110e352a031c4bf081a09f403182b1021a0a9c156825918a1018e25f840d0ace0a9415180630956096402940638cf21c5448f8335081a1aec35c86370cce319c12c80ab0b5e018c3f782210d5a03344d080048ccf1aec3fa83510afa018a2b3c4bf066a103413e80690e2a19e411f823d047608ac2b382b7154632cc12b86670392093474f893d0d62330c03e836f0ffe200c0cd46b18e2a332c510823f04761acc3588ccf1772221c4408cc9199a1fa40024567897e0cd413e87150cf210bc155879704b22a6c62785670b2215f40b2816100c6301405c8c55099a07ea3cbc67909561ae4055860903ee217a25fc71504c612fc3cb84ab021a1aec15b839301551e5e25f867904c61c543cb8005101a146c48f4797854e098c38a8679095613e4356c4ab0f6112fe45182a5054e19e41318715101a09f448f803111ea033425a86ef097e130c376804512ea268400287b1094e1e5c1f180ed0d5a03d45278a511b32364c03d8887179221fc6cf46ad93ca224c4458a71193237fc537807b10221ab44d68bfc93cb29ac6498a691bea01ec4448bf71bf221fe0be88110d5a164c3a186248f2f19e443b89e510e60ed443f887d1a7a29946f98a670f2e1ab431249e5806219e440680f513ca29146c68ac310de01ec6c886ad20622ee24f2c87110f6291c5248ac51b2e03b403d88110d5a2f144d6c62502fa27ea43bcd6110ee365443d8d8e90ef21dc43a8d8c934308fc11d87bd0fd611cc6b98db910fa36d24bac8350c42192c7c9800491eb19e438a8263123e203413e88f51e96194441a86210a36001247ac67904c61c5440688a3054e08fc11d88f50fd600144b5c56909f523d647a88570456074445186eb0cf2098c38a880d123e18b401882a5054e09f44b587bd000a011427d84f908e2123424c84a7088a256477c8f73040209f40228ef91ee63b340cf84c70b2633843a18dd10f5d25ae47a86790e2a098c48f88a3054e203428d800509f611c42638ce112471cc4491491f8946240435c490f854a2f6247ac8a3054a0a9c33c82630e2a203411f823b0fc61edc47a890f10c617442e18200921f20342bd85890fde1adc28e890091eb03b42078ac6914719e41318715101a09f443c819711ea228c2b186f50c12194435b87b70fde3064481c5d110c5228e20780ed032e09f403487150cf212d445187ed008a19444748f4f0de6253c41883d106723f4c5588b2f022a3e1247ac40f032e09f4034823f04761f8c32880450de61bd441887930f3a12d479a8331067222d608d82d4915722ac664888d199522ae448888f19c9228e11f823b106a1f8c3db8aab19da33d415885cd199a218c44487ef19e521e60888423056d05d627e82b1022205d40cb818b1701217e3d886f4901b18dc4ba47f19b3a0a9467a4621847e08ec3f187b70c411ec627e86b9019a2402360c0cd08ed18e611f823b0f7a1fac310cdfd1bee33d444982a51b390f8e31082a7054a0aa41f18aca8c4333ac55782b5056233c44498cd08be708fc11d87eb0f7a2bb41538cf48bd71aec1c380aa8bc7001425184cd09be12ec2398daa8b9f1fec329458b8ba2173c2b1456f881a15bc2178cc9056e09f407c456f866a042411d8233095613f405586bb09f2007c0c182e110520bd43fa8cf88acf19e41a887f50ff62ccc35b45558fde20ac2ba88628a732ac40df82d489db28144b344eb87420e8c1778272891317fc74844518662113614085f8888312d474744359562199408d886b05a9106e0c081fe87f300cc16f873110023aaa1fac03b0e150fce00287d707890fa63988f5c87cb18a43988658878b2cf445f431f807603ec01542ff82aa035a10bc02f1e5107c64008b68817b068c54940578c6e0ba44c7405580ae360c05e84bb10ae01540cb89ad1861015602287fb07ca02f43ce883106620154075810b00ca09f405d8195029902ee6f280be80af02f43ce8d390f261fec1f28331149a292c2e688650dde05446678627078a085c6188165031601540f88d91168e135c6ba805705fd015656480bd0f3a34e43fd83f300aa0f1405c8ccf07d2360a02ac7fb017a0fcc56487930f320f946c4883106621ed45268a4b1862174443280551b06116405d8d75199e0f4437286df129a) (q (ReplayFast.packedGroup 6 0x2cc44788891126103420782a3047e08ec6748cf3000a1fa43ce8caf07660eac60d8cbf03de0df459d40b380c6103433a825704c2019c1288e9f134e0a8c15782ad155202cc0b18cef016e222c43185c319c9058e12b87ff07361a7c03e8ba6816f01cc0598063081a19d412b826100ce094474f89a7114e0abc1518a2514460ab46778801110a1ce431e8ced02a21e7405b8cad182e0eac65d816506aa0782059c40d05460abc03187fb0fee1fbc65d8cef0672200403ac2e9103901ce03186730dfe01d40398257055a0abc15180b3081a058c130894510ca09fc5c8806719761fe43f7864504a20ce43d589651d3e269c45340b380e60a8c15582af00c61bfc13f8cca80e701d403186ff035602cc03985d10b9a08ac141810501c908ae11582b1056602dc60b422b9996304c66282b501ca02e45514073816606ac03a81f500c61bfc4a288650fde09fc193822b10020f8c159839f00e632ca1f1ccbb06bf0ce40f0422b8456333a193c0630dfe12fc402822b856633ba0efc25d030102ce0d5807500c61024207840d022208ac0b1894510ca02cc3fc87ef02da09fc017825d17224094627835f18b1058e207840903ea160c2e885c30b9a07fc07282830396224444581df1836058c60c41df85060ecc56d879d097632a20e5c0e5154e305405c8cdc835701d415382a50396103c20681df00c601d415382a5055206ac0b6802f064e251443287f90fde0f8a27ac40f18d6325c1d7888b181a07bc64643e38dfe09745c8902518d6325c1afc64509260ce44008964864f0aa415385c30b9a409c27c41cb80c601d415382a5055206ac37f825d18f906ae37f822b158a0c9c1af81810356365c40081cb128a3524039839e839717442e18c2f039636320d5c1ab0fde363443281cb0ba230ba1afc8051b2e1fbc2d7882a864f08ac63e8bc512160c9c4a280b306be3522193c5d10b86173461781ff032e3832115c40f081a033c0efc0b301bb17442e181fe81672514432807f8fde0e8a03ac83900c61bfc03a80b3054e0a9415182a91baa2bac64c8d9900fe033c05540b380ea20e403186ff0166077c11580dd0156033c193828319e20acc668432787ea11cc6c08db7056635da115c83900c61bfc157827f19e1037606e80630dfe20e40ef827f18b601fc55741df820a0ad41418cf081bb01d441c827f19b502ce03a883900c61bfc00280b305660abc15a80dd03be32146e78cdb1af22b5403d825f075a222c5ef8d5b070e376a0efc0dd00c61bfc41c807501660ad40028673092611dc28884f5096a077c78489a70c92286a0efc25d00c5037603186ff107201d405982b5055e0acc11580dc82c716fc3b140dd81562fa4067c40f081a0602059c00519e20a0c08284fd0d8213e203ac27f1072018c37f807519e213842678163002901d641c80630dfe0a9c15282a305522bac64c8d99081e02cc56684df099a01d46f380cf01723122067c00503de2ff45bb807b0a8212940ef8dec816720e415280630dfe0aa46cc840d081e0a8c64c825d053a0604067407599aa0aa46db406380c61c9403a80050166098c06e85c310ca06ac2bd86bb0a6e2b3414e887881bb01d4031883901ba178c56640dd8166098c03a80050e4a018c13f8839047e08ec41e85f30fd61ef40758c9d1bb21fc403f840f064102ce03a872500c620e4206833501660a9c15282a3053a2b3435d80dd04b202ac0d58d4d05431fd415041ab8b86230a06ec05f0b9e319a059c33500ea018c13f8839097e0aac158842f0bd207dc7e88259189e251462d40758e4a018c13f883901660a9415582b100ea0f8c6758c5b19e2221c67b80dd066a09642b38cc081bb0a94211839303ae2eaa03ac0b305620aac152872500c609fc06e8423035608f403a8339064e315a0d5c945024217442e680e501da065c547407581660374211806303ea0ac415582a50e4a09fc11e833915620c9c55381ab094e12ac03d807517490c9e0fa8ab1064e1aec25384ab0ade01d61c5815b00e915be0b88ba7110e2ea2193c1f51562046c4f8423d997232ec550888703ae32fc1c98b9e81bb02cc15882ab054a1c94031827f066a037411e8c4f1976096444384ab015632fc27c84fd0b5e1fbc414801e81bb018c13f8c5704b215ba059c06310720374059840d066a364c11e8d4681670374392806304fe20e413181ab094612ac2c2829d01660f8c6c98df5192601ec20788891bf2207c31c8621064e02f2059c06304fe1c9406e82630b0a0a740d584ab094600c424688390bd612d426280b30c922034716862d1ba517ae031872501ba098c0d584a3094e17ac05988650d6620322f5c06304fe1c9406e82630b0a0a7415385d10b921e5c100840f185a2bdc00c814a8b0b332420788788357098c392806304fe20e435d81ab102221942e885cd09f204141538111032e305206ec72500c609fc35880dd066217ac0fa87fb128a16142e885cd06aa1c5427c8105054e04440cb840f18251c56131872500c609fc41c8677091a128c255803100ce0954493892d1d0616f44df894b0e2a224c5d84715956209fc3d885f105d218b422445eb81ba0cc435882630e4a018c13f88390cee0f8c075812100ce0954493892d0b7a26fc0d5848d094600c422485fb0c5a1b3440f8893110e367a0d5c3e301d6098c392883d09f2) (ReplayFast.packedGroup 6 0x2cc0178efa8167078433280a58fd60f6202cc71d05121a942b1402980b216740528029016601cc0a8827d02090166052802904f602cc02c807304fa048c08080e50e3a05440f982b682a31c7427c4123805209f405280b300e6058c38e810509f10296014827b016601cc38e81230b4a0292091c5810455029603180a5096600a4059827d01f3112c00a40a5805209ec059827d00d603e47bd4029816601640398063014a00a40b0812302a212a403f880504b605d20a8c06300e6016405980a500520584091807f100a097c0a88c588247042438e811109f201fc091880504be3162084c1090155058601480a500b2018c33a816702c212342d680cb100a05d662c87ef1055032e0b6818100ce00bc065416784b6077a0b0c029014a02cc02c816118a20ac415981f709f10586039840d00ff1c7443c4029814a02cc0398063054e0aa414486e50cea01a40ba840d02c20084014816d019e06140be825d005e0944493892b1dc22384045848d092613e427b848b16a6170c428811d0b2500a60b08175081a01cc144806900c619d437586e505520a9415380a50166016406d825d04a23a7c4d3807f0052072c0b383550235072e20683a30372072c314876e83971ffc33a806904ba094474f89a7124e3b8448386a1092613e427b8b5303b901fe3fd807e8053123401480270cea072c0b3835505960b243128a770c4e39420e5c48d074606e43ff85ab0d422094313875e82c305d4206806300e619d414482a5054e01640b086d713821e8c198825d019e02ac1d187ef1f5d05860ba8063124e16f40b0825d019e018c15380590156067e2468ebb0949058649588e102ea01cc14480690dd61b9415482a5054e0294059819f02c2170c0ff816d019e00bc0ea808a82c301640e7892b11c210340348863039607e40b0837f06aa2ac40ebc665074d072e03181cb03ae07e20eec40d111e17bc41281e10eca0ce463641d7881a05b406783990b7e00bc39c808b124a124c19c84370c7a285431241cb881a072a0e7c40d0ff61fbc0e5c3a309ea222463783af181d067e0ba840d05520a9405280590ba2067c43187fb0fde0e8c0f784f511262224648419f82ea1034039823f04760a2403480630cea1bac37282a9054e029402c885103960ce40cf8355142a31ac50b88931112223c6348c6f18da00143c987eb0ec218920e5c1951d3e269c4958e97156219940f082d5074e0114314880107020dfc3508b9b091a02ac03e80be82eb0a9402c805300e60a2415282a7014a0164031825b04ba060405580db094a080c31580051226256428d80b79d3e2702052c05900e6018c20780b7054e0a94154828902ea014c12d8197081e02cc02c80f502c613e427d84a5014a30b454881dd160d0296031862b032e103c02c80730ba2062c2c8806d02ca057443183a3014a20940168d810bea39d20bac25d01da2a7205bc40f00b201cc03180b718a21c7415b825d021902de20780b300b220c4039806305620acc05b817507da1bd430d867104ba019c54d825101da3a0c072894b032a0f4419c81ab82362cba0bac0b700c60acc15880b300b201cc0b184f909f605d411584b308ee175c12e8c5682eb058c2c085d10966072c2eb8476816f10bc158805901ea058c0ba890b01b602dc2e885c9029505d603180730cea0acc21782b106f20e2c11e833909ce207205bc2b1056610bc02c80f502c602dc06d81cf02ea221c0d541cf80b20ac42178063056603d40b187ef06f60e344128863047a1ce419c892483572ab40eb8ba882eb058c5538ba5039e2c820b1cfc5000903d62548187015502de5548ce503ba2c8a059c05900e61b7437780b3016e0adc07a8163084610242e684b510621a940348197008a3a3c79a8f4f06620ce44a781750e8e218c558417588120f4c17b8b2f059e0e2c06d416380e602cc377805900c6201412d833518b2313c3f7882b0afa0d4207ac05900e61bbc36e80b7056e102405985cd00c61a9407a8423100a097c62c87ef0246209c415801f0afa16ac2d7817481eb03b412e8a9a816f0164031810d04ba0ac407a840f022102ce039816280ef065c076818b152901660398063055a0abc03b80b3016e098413e83350d4a01620a8c7ef1929016627c805909f502ce03b80b305460aac15782ad00e6018c11f823b0466332c5108cc9143e22ac4438ccd199e1fbc0d5815109f216ac412876282a3130c0a888630f2506ae3b086430fd6209423b85ab09f902de039827d0d4a0ab4151827d016e01dc157807309f208ac2d281aa8457163434088630ca21bd20d5c2af00ee0ab403184f904fa0054259844a80ef02cc15182ab00e6018c03b80dd04c220140918ccf02c709f435241238fde3f3a06ec2a305560abc156807300c608cc13b86a504fa332c55184cd02c501de031867501660a8c15582ad04ae20c406e80690f4609f44938e83198a2a8c4a580b9016a0f44609833504c203b40f78ba1163a01dc09188c882c7330c347807d199e0e6c5d040dd8b860a8c15680e5000a07340d140b385460ab4039840f016609f435281a301c902de2e885cd01c902ce206840f05560ab405b87ef073602cc06e88628167103405b83850166223c44982a302c6339c65c879d075632aa0b1c40d016e0e143f780b3111e018c15185a1104a0d7c3b18cbc816f)))) (q (q (ReplayFast.packedGroup 6 0x333a052c4ab009e09f4039819706420cd40e7802901b60a64149865106a608c41168219085a02941e38d35145e34c443a8905039234dc55887eb1acd0296027827d00e606540cb84ab06420cd4034816704ae093474f89ef00520a4c116842d043208c414c865101b6073c0ea86ef1a9a29440e48905156202945494167805212ac027827d00e6065c1908195052608b4216829906a619e4022891f0d72199c2478637138a018a039c16706a619e432881cf009e12ac022807310623d2c25a84c3134a02ac48f86ad0b460334002853708e607dc0f78c2a80e7073c0ef83d1066201ca0efc04f008a059c4a789491e9e27bc22081d586a619e432881cf009e12ac01486f509ee13e406d8005037224141ae8292837300142ea85df0f7a225a0b3c04f107201a414180450976192447780c882c3387c064404f89562c440358161107209fc0e7816707ea095c0c98a2903aa3a0c027894b032a06e20b3c16703ab07540ca81610c9212d413f883900d62c4425586771c5a26dc4da89bf1dc23a0c4a981df066a28a4295825504ae0bdc00380a908de003c009841883bf06540b0806b162212ac01481930152003c009809503bb0c4c0a441d582c2192425a8b11039e09fc41c806b095638b463d81b8839f12ac207840d064106e61e88339066a2ac40c98b2f002602a20b3c161009e06540b386fd002a11c413f8839162212ac0dc8321081a00cc0e785fb088e256419a894907a1013e0358b110052068402780e4839f09fc0e5c677066a1c4a0dcc015095605840b3866b037215a42ad806b16222bdc207847104fe20e473c83e1036a1b0c019895d03960ce414f83d11c6e24620e5c11702e60ccc16c83d1026e14544a841b9802a01ac58880291cf2038c0bec481045e0a520bac5d7081e00a46d985ba82cf2c442558a79000a167461e85370b8a0f820b0c4ab06a61a9453c865105c601ac2ce8163159d01de03b81fa82a307f4100816d1cb5049e31b8739131d01f608d80fd1262186c306807c824b148c6f741238a421562084c27d06aa2872080cca100ca00bc3d781171f2d03760028cea81b7081c14940b59562394a03ec37b160101e63e9855880ef10b40c040738672018e55886651169017e33a827d04ba085a014c02900e6018c02c8077091a01e402f84b5099a011403e80b500ca19d413e825d1eca198c07681950846032c0ff40b5891a129405a8e8f032a065c211841a816b00cc3158f1e80fb01cc014805900ee018c402840d091a19d412d83350f463a7c49e89a706de297c31581770949017e039871d0052018c2b182a5054601f4206825b00bd01f603b807d00c601cc38e80290ac619d415182a500f2016406d862b094a097402f87a3081e02d449340db80ee01f426f80730e3a00a42b182a3054a01e402c806301b6017c12e819f12b23a7c36d811b020206040ff819501b90406039802900b2065c06ec06300e600a403b871d0ac60a9415180db00be09740cf85bd135619d424689591d3e01644e088010d321b5c19886db129209ec27384e910f62cba06dc02900e61c7403b807d09be0d6c20780630ac619d415182a500f2016405a89270dae1e8c198825d033e033c1f780db074606e44e689c10ffe0b5c3ad40b589be19d42b1827b091a16f40cf825d0196080a03ec0730052016438e856300d2018c33a82a3054a09ec03b8079091a13ec03e84a504ba00bc02f87a31e52103c206892712563a7c06588e1134e022c05a869d11121a8205ac0dd06623cdc02f85ff0c52038453b87ff0d3e21f46458c61016a049a070c2d714060ba206ec05f074606e43ff86a10d3e18a443e888f0eca327203ec0770b3e001403180730cea0a8c152848d005201643158033089225642de83ef1d3e26ac4e686d70db61e8c52f833104ba01fc0dc80cf00fa060203fc2d71de60ba203ec123000901e638e82a709a2158a03bc06300ee0ac4156810d0222103c12e805280ef01cc38e802900c608fc11d810100ee13f4066801f08ee1ef43f5807900fa35841fb88931bed01f603e807f01ba36741558c9c81bb0384155887680ff095c34980e11bb101f66f88d950bae108a03cc23b047e1fac3de806310021034413834d1bae1a4c6fd407780e60404261802900b2018c0028077081a201403c81970a6e10bc2be85a1031630c203cc40d00e600a402c8045096a018c2f7807900ca097c06e805f054a19d413e8f6518a601f40fb8b8a80f3018c402840d0cea09f412d83350f463a7c49e836f02da042415582a3196633f46674077820201dc03c818102a101e6039802900b209f403186750846001402284b50e3a019412e87a31eca198c49385bd1eaa3c1c0b080cb00f2232408b816700be01fc1dd83b30dce1bb464c8b1918ca2594444868d024a3adc332416780520a8c06e838307760ebc6604161832a018c12e802902c20a8c06e8359077601f466d416180be0eec642807d173901de00280730202130c01480590e3a018c0cb85370afa168c2d0818b02a203b44f580770d1e2a620a8c26101550406039802900b21c74031856302a213dc15282a3000a040405580cf0b46017c12d81810247065c29b81550b8a2c1a080c0730052016411f823b0e3a158c03480630cea11c415182a504ba017c3d1840d124e16f47708e3b16a601143288f4b0c36) (q (ReplayFast.packedGroup 6 0x37c0b383d1066200e403987b70e5e18a440082fd02360bdc49882d7030738943a941678c5220047a4894c81bf00e4039862910021cbc3db80779dde3452039c04f007201cc06f80770e5620d401482f702ca03f408d81ab100a10b416a80551b3a15546cd407781be01dc039804f007204ec4ed8f2b138504ee41a83b081bf01dc039883505fa0ec405bc33913aa3a94049c11715f501de03b8339009e01dc39980b7022e024a05bc005007206540cb810b03f605b40c08333100a3a4416c892f06d901de002804f0052037c05b8195032e042c0d58076816f02dc6bf804f106a00e45ed8045129e3cac034813b1381037e39580b71afe013c41a803903722f6c022894f1e56037c43582e9124a01a409dc033022a140a06fc04f016e00e40dc883517b6253c7958073100a037c09d8555186636743b28d0302ce33f408d8d6882cf00142ba857d0b5e062c085820282bb1fbc481413b809e00e4618813b1381037e40288351a76155469c40b7800a013c41a803900520bdc17e8165023614240d5872b100a10b416a83a703720cc416b80df086205740b9836d016e24f202ac76500aa367a039c04f106a00e401487bb00e61cac325816705ee05943bd80fd023606ac21682d705aa06e406f8431066220142848d7f0c5600140ae817306da25a449e415d900a042c101820102ba060c0d38cfd0b261fec6cf41678f7601cc002804f005206ac0b38195032e06e4085807682cf013c41a816717b506e60028195032e15720d5c72b05ca0c0407e416780e6046c01c8e8b009d0486002855881bf20d41418081137e254c0d540738e660bf40278835067209f41e6894d1e6e23c2027c04f067200e403980a58f6e1cbc40086291c4d01ce027872b0662046c492833505d1013e0358b11106a00e4039894d129e16f479b8f2b12fe013c13d80810d4a19d412a800b15f6000c00a84711f922f0a040c6470b71013e4a7897f0c96013a039ce7900e620d41e683d105ee0bf40ca8e790b8101ce588806b04f6038c13f86a4809f39e407184b5095a1a9201cc4ab009e20d40528073162201ac0b3812104ae1c2c01c800f05fa020408b8ea50126252c0ca80df07990486090816700e601ac58880a5009e20d40dc827f145224b474189bf1296231c25a81de837304840b3807300d62c44052804f106a12ac1a986a514f2175400287bb0396029c0b681b903be09ec7bd41df95ee0f420dcc3530cf212ac4a58949124227bc1b781b9039f1ffc0cd41cb802a11c4035800f0922038c291819504f615341e88953130900e609080731622029402784ab0e1602cc0098039039619e41a986670d720b5449283570c6d072e0398b1109561c2c009804f014a02cc055812102ce20d401481f504fe072c37e86bb05420b541898cc0839719dc13f804f0c8e004c007812102ce01cc0358b11014a20d40149019039626dc4da81951dc23a0c0d0809504aa12d41898007083211ba090c4ab00e62c440c980ab02da0fd4027812105fa02047fa8935053e20f44bf8504824301cc58884ab03261c2c00980ab02ce02940278835005202cc0e7812106f20dfc1a983a703ea09fc1898cd0839f20d4492839907161aec6a681f506a5059e0398b11014a013c255833106720cd40c983f50e1602cc055801305a624943db872f0c5a0b5c1cc87570d76271c058caf906a501ce052804f095609f4039833106720cd40c980b30176065c41a802902360b541808311052610cc66880b1182502ee255810b064102ce41a861b0c1a1cac35c86bd0f6e1bf41a987ff203227d444a407384fa02940278835095601cc17b82fd016607d405d819302ce186c30686b90dfa14ec79f901882cf046c16a80fd06ea0a74668416585fa1cac80e40bb809e02cc0fa807305fa0bdc13e80a5106a00a405d872b01fa0b94216829919a102ee02780a504fa01cc17b80b30c8e385441a894f13b60f445e780b9832a3dd2059c3530cf2013c03982fd02360bdc25580b30d761ae430682d501fa199c1c040b380d20d4c33c804f00e60bf417b827d014a12ac12b8193049a3a7c49e80b30d6a1ffc1b582d701fa0b8439540b38c1a18dc07e82d71cc501ce052804f106a09f41e6894f1e5614ec052804f106a09f41e6894f1e5612ac03986050bb50296207810b039d01ce03483530cf225344a7895b1e56176c126860104ae308c31b86b8809f013c13e807301d6042c207819701660ce40528045107201a405d40a581660294027804500e6042c0cb840f01d609f4328867906a60ce405c8d4900d202ec418887b1e96136c6a340b981660d4c33c804f008a12ac0e481931322247c2ef862d1a6502ce052804f008a01cc0858197081e03ac13e84ab005201a405f88e71e9e3a0c4a780b905320a4c328867906a608c41168ab100c6046c1988b2f049a20c46b382570cce02ca05cc1971826018c19881650a76062c1a9858a814b013c02280730216065c20780eb04fa00a42198329064a08b40ea802900d20a4c19c80bb106220e4328867906a61bca039c04f04fa12ac0148073032a065c1908335014a059c2168329065a0c940a684c703aa072458d8aa1193e32f42a580b905b632d400f8cb683ab2ac407e4167814a12ac027827d00e6065c1908335039e12fc50f8a21196619e41a989050392199c2ef8bb90d5e) (ReplayFast.packedGroup 6 0x6c12b804f1562077c02a8025022a005409683ef139a059403f81d682cb077c58880f500aa00540278ab1004a10c4014847d08fe2acc1a283470a4e05940f983a7051e0b9c12241f3809e1992096c4711141045631587e50dae249c2de8f5503c21994052865b098e1d6c3da8ce08037077c01c867500aa013c0ff862b0036045409686d71d3e269c35081f3091a0202096c03900aa07fc588806b002a11c410c812c822b006c55881f6803700cc00d81150042085c588801501c611c41148219806618ac4f34217808a01a445986d683ff013c55881df094a03ec0f9808103ef19940f841f3956219941d382d503e20dd41c08c8083e30e9c1be82d483db00ec2528ab1162201ac00a870b014e11ec23c87f310a9077e02a8025009e00e42068805066a096c0f681f100da077a096c2291ef501b612d83350cea249c74f85bd127a269c1b5836f025a05b40b9810b00da18ac223869b0d4211c4799406d894a03ec51d8d6900da0d420f8c25b0cea194433f88511e961bec37e827b049e3a7c49e89a706d61a6c170862b12c907b612d833505b20dac49e8e9f03bf01e41148b1100d63dea0e5c1f1007101363288741009901e633a825b0f4501560e58079004a1a9401c805505c23bcc0c5c67504fa01a419a9005138d015601286a50072072c402840d031601e40278045096a194401482790c5611cc05280330d5225643b886031d9a148474880b519c2018c3328831079201540ea41cb809e009435284b50072077c0cb81ed100218a402281ca83db0094352804f03be065c03c840f031600e413c84730c561ce4352827d008a12d432880a500661aa40f089590ee2180c19c81171d9a25242908997058d077e03c804f004a1a9402284b50072077c24684a503da11cc31581e11c961a940f7ce9f0db507b6239862b10021ef4788895907de3bfc4e681ed08d5077e0c0810b004a1a9413e818b009e011425a80390156095c50081950cea01a4128892712563cdc0ef81f883c719940ea41df86ee018c5068117179609e20e9c01303a5062e03c80250d4a011425a801f019a135c26584d308f2077c0c58181015628040ca81fa8317135c26580cd007601e400f84d308f2077c44184d5004a1a9402284c3096a00e40cb85d7031628046218c390d26302a0efc03904b610343de802905c2077c0558271046a083421687eb19fd077e400816d06e625047aa8ef280f31b0403c80eb096a0094352810b032e09f406288e71d06013c01c86d70db60cc40314079809e131c03c40a18c0238e434d848d0dfa13f203cc079000a009435280a1032a065c47640a180f200e459b804f004a1a9402284b501421f1c40081cb96d2018c7478e8910d5028635280a119c101e602780250d4a011425a803900f206e40cfc25b0cc505963e981e280f3001401480790859013642883d8804b013c01c80250c92013414185b9136e16f40b2801f04f202942638039009a192414185b9009e00944db85bd02ca007c13c80a50f8e04820b2c6490072013414185b9137a3a5c4db8ee10b7a009425d8ab9018e11c413c862b006611cc00283a4809b19240128839007201340b284b5003e12b413c89b70c5616f44894165809a39e40358b110c9200e40718acf04f605542dc89b70b7a067c06b80a58c56244a026c1651cf201ac5888649004a00e40028d7f0066029400f84f901c6067c13d804d12b102963158005014a39ac27e40738f8e01ca0b2c649009e009401c802914561a143e2866b04f2029431589b70b7a244c067c4c70ab101ce327863307bd009601c8673004a01cc4da899d04b63c22039c073004a00e431488390c9216e405284ad04f60a0c23884b5162201ac071800f1f9a1c2c4d5848d0cbe1292039c025007218a412b8a39134e3a7c5144025807219cc324802504ae3c2413f8454809b22c42dc40258c9201cc01c8025009a09fc2dc404d807226d44ce86a7091a12ec7cd40258c9201cc41c8039095a26f44da8e97133a031c353848d0e1602a405580450042008c01287d1009a0602039c64904fe00e4016803b00e61234009862910021bfc3398839009e16e44db89b5137e22c447d8fbb06323a0c4ce895313de2ac478482570102225444c8b2f0e9e10d458880ab02da06040e38138814b20e42dc84ad0506185a040c40f019e3932039c6291d3a1a9a027c039009e1024207840d019e042c03986ff0102059401d80a50c561edc3978801034f1d4457c89c682cb19cc13f90191e7e01d2052c6730c8e00ec315827f203226dc4da83191d062674399824f05d2095c7728b5a810301cc323804f075600e41d68081136e256c6888331081a029203ac6d7049e095c7a64073809e103403980cf081201d43ff816506620ce473f4165809e00e4204840f081a033c039816500ea22140d3813b13b63cac36b8166834f042c002820280eb013c207803900ea045c4f6816780d6037e3528ace80eb013c207840d019e01cc06f8075068e0ba441a81670bd2218c5be8d2f0252300a0b3c04f081e042c06788ae81bf013c20680cf081e042c039807502ca102401c83850156080c0028acd0f7604ec78d886a80eb103403a40a5867201d6395807480e7029401c404f809e09f401c804f00e6037c0b383bf0c52200439787b70ea22d444e34167807220d403987b70e5e))) (q (ReplayFast.packedGroup 6 0x1fe012804d0ca200e40f08739003600a403f862500ce0d5433a825d06721a04633825304e6249c10685bd0ee60e843e385a91e0e142c2c9407f887210ec21b85930926169452140398e72009400d8029081a074401c804f0cf20d4c02686b7040a09ba027c25f100a09d4640404d8cf224141a9843908763f0201cc40d0e72009400d883910ca293c467817703ae16a45e44025803600a42c185890b1a1d04026804f00fe103401288390c9205d401c8bfb0c6e074433d84bf066a0a540dc82070caa1d220ebc839081a006c0bb8191179225145db40cf800a033a0e8c029085a072c3e48772837320e4519894514a101560bb89948073015401c84b5134e22c42564175809a013c03f80250b1a16242bd85830c9220e400d806704fe00fc12c84a301e21bf43a240258036194433f88510d4a09640128f4b0df6244402a8675100a1bf413d892712ca408479b848880ff013c026857b0b06006c03f86510cfe21443528015004a3d2c37d806700aa097433a84ef04f618f42888251131a24ac5678917081e2bdc2eb817102aa079203fc04f0c9205d431e803f1072006c251807e82eb192441c804f03c2013400d803100ce00fc0ab8637124e24b403f85bd137e123471684b5002a11c4221404f809a006c02781750c5a06e20e5c0291f3d06e600d806704fe19dc1f4866500c60754198834705ae095412c8e9f127a398a027c067009d05d63248839003609fc01f84a3120201fc719833504b23a7c741893d1296398c3088b8705ae075203fc67b00fd013e328867f10a21a9401286fb1e96097431488010cea3d02026c741003600a4027843702ea194433f885103961bcc06d86250c6a18f4026802f0371013642886510cca075405a804d06561fac26341b9809e1d040ba867f086e1944014885103961bcc06d86250c7a09ec7a584b50036019402281b8839705d433f801b06a6074413e81ca83a319444b281cd805e045c19c8216839705d41a986fd003618a44008675204106e67b5811711ce0034064893703d105d600d8065008a20e414184bb02ea1bf434a89b51d0600bc7b5854900c505d625d85830b1a132432482831072006c032804502ea1bfc2dc8de7136a25142e3806282eb1d0433d84a313fe1fd43f788111aba298c467404f80360194022858d0b1215ec2c18031009e05d40e8848d037220e414184c90976072c37e8745039a3e4c55c800512de13e47a98e4283730744246804f02ea19ec00d8031008a1d042c685890af6160c014865110a200941a986f3096a1d147c981b883a3013c0ba867b003600c402287410b1a16242bd8583005207443288851004a0d4c37980db03ae11cc0dcc4c70371075e06684b508d6259c49d84450c4e18b43128bfb0e8a297452d84cd1b5d074600d80310b1a160c41c8283099212ec0e586fd039a2a1455c85fd12ce24ec22241cd8976160c2c684c9008a11c42398005035213ec03180eb08a1072e25d82831072006c03280450d2a1e0c4de847108e63a5c0d480c9032a2a4a0bac58d0af6160c00d8029092612cc0ba8283099212ec37f8cd71b7a0a6c118868482eb18ac00d849300621944428817508e6131c3a68999016a200439887b51e7611220bac8510ca2006c0228e3b12b23bfc74f846d0a421b6c05a404f803616342bd86450c9221440ba81cb092612cc02780b5039a38ec0f78958839b192422d847308be00146dd8cd91b8e3704370887b1b85072e32488510cfe19142fd801b00621d04014802506a61bcc0e581b983723b1a0e5c521043a131a0dcc31d0525013e32488510cfe191429084c708e63c1c4ac85bd1dfe26ac355804e82eb1924428867f0c02191400d827b17461bec37980cd0dfa0d4c26c81b908e6131c0ba41b98926368c6d088710d8d05d6324899900362144322867f04f61bcc1a98493174611cc22f87c71b8e20041e08dc50fea35520b2cf771d1d04b63e38558822b38cc05fcf3f1c5901fe4088836807f00fc00d40258ca2009202ac01508e238ec2de89ab0072194433f8851009f3d2c37e88a680731bfc453402586a62144171401b804a006c05f402580aa01fc58881ad07c1006e02a807f002a01ac588801b004a10c402786510072160c2bd867f10a22dec7a584e1159e39e4040862b039622940aa8174817f006c1aa807f00d62c4402a80250862013c01c83e1036a045424684a509520fe405f88a4822b01fc588805507c206d473c806b159e006c1aa8015004a10c401c80810c56072c45680bf80fe01ac02a8acf081e2c441f081b5002a006c19c80290bae36cc21981cd1a8d020617f847680ff006c08b80250672077c02a8431009e00e402280690dae249c4958f371796283421b84a5007618f428987390a1601fc0408195032e042c441859310ae14cc2f485d28103013c01280550036045c0228069067200e436b892b179610dc4938f37141a18f439c807f00761294285827908f211ec2898e8312963a5c0ef827d0862194401480bf01d6220c2c988570a663b1c17b8309063a0f2c1228267010101fe328867f1ec2074200dc1df004a013c03f83310036177c0f0407f809e018a00dc04f1562077c02a80390036095c03f84a501f607b4022827d00d21b5c493892b1eaa3a5c33283a705aa0b5c174837506fe3bcc0dc8ed9015501fe08d80390c56) (q (ReplayFast.packedGroup 6 0x36c0dc41d183ba19e402186a5002a075c003800906720d4c01c802515f6235c13d81d083bb0ce401c802503ba281a06ac0d50291077601c80430d4a0054238893507de24620ebc0390036077449a806703ad010e0228043126a006c032801b03af00bc08b850283732d2c3a841a9849a03e612b880c81c33f6c18c40bf88e22ae201cc3390071024e2388e3b08ed01fe00689dc809b00140fe8203032a3b62021c045008500e601c8937003601fc026400d808a003203fc065008a00bc08b800c807300e402680450086077c00d40438cf206a201cc01b107200e425a864900fd00e6026828300361b44493892d137e07cc7708839009a006c02180391571013600d80f9006201342468093107219243688927125a16f44df8e2d096a02fa049c0f9009a123400d80310d4a0054238809312b2110a049c0f901c20d4c33c80db101a095c00d806706723a7c766824d04f6024c46b41759c7625643158e3081c30ce40ba404d803603e40188025022e06e40b8833901b605d440f81e90c6e07bc02689270c363cdc47d813101c22bec0aa87c70ee506e6081811701f239e4012833901b605d40f781e9124e24b441c86490cee09fc79b89bf0daa0b1c25a82f70df105d600d806704ba19d40ff8253002a075c49340f9803610dc31e804300ce0ce412e867504a6249c79b88fb03fe00fc07c811715f61ce40ba865103da068c56780230c4a06e408184e481f3010c07c81ff807e1a920fbc4d109c600520f9c6490b71010e2518043126a3cac0f7c01b01b61b440f440438946045c00d802f004a3a440338339058e0b1417d82f905ba07a441c86490cee1b4413f8f5d124e24b446489bf00861b343818701123618ba0f4c3531321077619c8025140d0746251891f13fe11dc12b87ff0f7a09344938f5505be1d520d4c11704fa036c19c801b00ca01341a98025058a0b7c4c8880d0946095c7c289270499013632480db009905e601781171a1d013600d804d12b205be74f86d0809b0134079c0250036045c16f833917e61b42026c839003618dc40f883703ca1234018804d017f00e4221404d9072006c25a807e807311c423981a8804b006c2ff86030e6200e431b80db103e01344ac802503ca00c4224848d03a2066a012c02508e200e43018605003619e413f88390da224b44df86d5096a36c2012c04d12b217fc00d80bf0049013606d80390e62181400d8e9f009a19e41a9880d04ae0772026ce9f0da2006a023c2d7026e05b40b88103034607ec0fc8acd14560e2441e40258e661cc401c863701b6207c08480250c06181400d84a30a2200bc08b80670672079433c883902ae09fc0e6892712563a7c4968e8311f6232447089bf1296011c0218e2d0d9a12d425c84b70dfa1c0c3808015107a11e423d82570dee0c7407983cd1112224c02686531a7d03ce00d802f0e6a1cdc2ff82f9057a082c11388d111e603cc0bc816f130d03ce08b802f0262020c0aa80f283cb128c00d89ff03a30d4c41c8836839b0a0c0c2c4bb150900e606d860300362e4439881d10c7a10dc0c287330e5a18142ff801b00521944033833904a6249c74f88fb134e0734352801508f211dc23d8175022e079434e869b091a1ffc08481e90f2a13bc5af86d901ca06b40da803883cb18143968731030a074439984370c7a0ce400d806704a6045c0e686a5124e05d447d86510dfa079424681ed159e008c0dc41ed803600bc00a8c3b08ed07a6017865102121e5461d81b9837239e4352810303462b3c27c8491004217a42f7847483cb006c2ff86050e6206140e887330c7a0ce403382531d3e269c017892b039a1a9400a847b08f22384328802500521a8404580870ffe221c437817101d604240d18acf0f2a03940388b5f0dca0d5401c85e91ac9077e0178117042d07460c286050036074478389591d3e006c0eec3391edd074600d8493030a17fc0ee81d11355077639987310f8e001430285ff0d421a7444088871112363c64783770712358c15f8d1e83af11c42de8e3a83a3124c0188e7c830b097400d417d92c226da012c5910049037e3dd813a81b7006c2068054817f00c4223405584b2015449e8e9f1d9a1efc3028e9080f717c4492894f06623cac12a404d84fe20e46a28cb11112222c14e8d431456350201cc02500720784026864910ca01ec41c801b00ce09fc33b83550672055c6a68d6f125a22244df86cc80ff019c05f815680f700940268865107200e40f0802900f60a0c5f6407b805200e40848433004a0134432883903c21ce400d810300fe1dcc1c4837507160ce45608c7100f62efa03fc029007204246f18e79004a0134432883903c21f1c3e2803f00fe11cc13f8355067233040be8d5280ff009402688650c9220e401c81e1003600a425188370c2619f4596827f06aa0ce40ee8cc0809b00e408481e10e72009400d80290ca201fc21980db009a06e40ba85930bde061406f8de31d95037e0f0804500ca144c01881d7022e15c206dc0290046036c06f41098e721f2434440db8672036c084407f80720784012807f06aa0ce451f8a31111221cc4458a37148228d436f8109145501fe328803903c21ce4012801b009a01fc20781b902ea164c0c281d083af3c1c45641d1803600a41aa84ea82eb05d44ac8067119906e621c86810c4905d62848f070a15) (ReplayFast.packedGroup 6 0x3c44db89b504ae256c741878904aa0cc41d582d501661cfc25184a70a3900a60fa87b7106a009401483010fc609fc1898cf480a7013c03b81f50c8e010c3db872f106a00a406a805305ee1e244ed897f04fe0c4c80c8cf719ea221c06e405381aa013c03b864700a6010c3978025023600fc00d802f00ce19dc13f80df0c36183435a81e5091a18b457c88d281bf07c416a86bb0662128c12a862d1ccd0356027807703ea014c02187b70e5e20d4012811b007e00a43ff80d501be247c30d89f104fe03e418983a707020b5207cc7b719a233c467a889301bb1f8406e40df8c8e20d4012801b04ae0e141cb80670cee09fc498825105ee334c49340d58e5e18b40d3407780a6010c02787b70e5e009408d803f003600bc33c835300ee0b5c06a87ff072e0e0448f862d1d561d5c24689c70d72274c3068b4d1a29035603b82d7007e0d4c33c80530086013c3db872f004a046c00d802f00fa18b43ab89c7139a274c1f78d1508920bdc24686bb0d6a18340f84077807e0d4c33c8053009e010c012811b003600bc03b807d0c5a03542468499094e11244ac8e9f13a6345417b80fd1262185430687470e7e0cc41a286b700ce164c12b84c3049a09ec37a40d5807e01dc03e83530cf2013c02180250236006c35d86b504ae183403380fd124a0bdc1988d1513b60fbc7958919049a11c413e87fc80fb0d4c33c84a313fd01de01f83530cf2014c021804f0f6e1cbc01287ff01aa0e4403e891f05ee18b403b40d580a600fc411881106a6013c41a8043003603540b6817101be218c0ae85c303f9037e07c80df1a0604a45a440df800a037c0948d291126348a07cc7b70fc2089409240df800a2ddc4498b7081ab014c01f882306a619e402788350086009408d80f901aa037c5e440f980a600fc4088043009e20d4012811b01f2218c0ae857f0b9205a40a581bb11d505a6029803f10221ffc0218183009d03e61a986790f6e03e43f08c010a360e6c48f40f990460d4c33c811b000a03e444980df17f903e641183530cf22fdc06fc39b070e247c71f892481ab014c01f882310220d4c027804310c615fc26185c30376128c279851908ed032e31681b880a7010c02787b70036103440182e102ee032c06a80531a01035641a8025023600a42168301065a24c4696849707b5014e206883500a6340a065c01b02ee010c401840d009e1edc41a81cb00f6366c6ce80538fde014a03dc32b05ea08e43f14053881a20d441485750b5e218c5e4404f8086009408d803f003600bc3f28ab100c6199419880fd0a5e013c7e98053081a200c0bb8bf080a7010c01f802500c62ac433280fd02361f94297804f1fa618b41a986790662006c017837f06fa0e041ba86bb0d6e019c246860f089225641f78e9f1df22734029827d008a176c7b986050b6e0132029ce790ffa235c22780d4809f0cc401f801b10721924027837d0702019c33b827f04aa249c49685bd137e38b436684b509761bf400a86bb08e22464251404f8662006c206880302ee0db44a1893c808700940d5803f0c6e1cac08d801b0052019c07c89bf13be014c174881f03c2407402b804f01fa249441a80cb0f6a24ac188813b00863a5c13e829300f61024207816903ea19e41a980df0d6e01141c1804c82d320d467b888920320d4c6784053804a06ac395811b003600a42068177085a0964029826f05d603f449286651d8620d41ed8bc902b606442bd835081f3006c03380250e56046c01f802f11c624b44a3804f081a05dc7198259011605a433c8353091a073a027c01b00ce00940d5872b02360ba40f0901d124a0cc402789db12fe032c09d827d0bb6161c126867106a603e209dc7fd019f005425a88c681971cac02b866d14a9013e012872b00ae1ed441a801b00ce010c12a85db04fe1ff409d8a54808718043028788807f009400d80430e56013c4d88947007e025e12f8096809f006c027862b0926297c01fc02500860ba4027872b0036046c01f892508e20712027c01b04ba010c0128029007e11dc23c847b009e0ba40e5840d04ea014a027c1ab023618f439580fd124a19943ba866d007a08541dc8275070900fe012811b0036097433a8067007e010c39587fd04fa1e8c493892b1d3e3a0c4ad8e97127a252c0228f73012e0ba40f08835203a17c406f8409009e032c0264097823605dc04b404f89261442021c0cf00861cbc3968605100218a400d80250fca046c33281d50a5e013c78081f107020dd44938e9f04ba32047aa89a70d36223c3ad404f803600a420688270396013a067c0430e5e0094031409381d60302021c8010c52009400d804308e2033c04981b908ee3c544e38675015e018a0e8c6731e1106e679d89188127200431487bd012611dc4ac85bd092626ac12e8e3912d1033e021801b08e23c040e28927037211da021c0430f6a1ef43db80ce8087010c00d8f01124e3d5440086290ea1060e3f087b7106a14642ba85a710c63802021c02500c620043db86290086060a079c1710271010e01280630f6e046c400862905ae24c417b8076807318a47d24025804a03cc01c4025808600e401282df0abe271c7668a0e83733d5478a40db8dea158c322865110620bf42918fb8808700e4012867906a6010c19c86a5002a0774251891f08ee27fc3de87ff03a224d47668f2b138e))))) (q (q (q (ReplayFast.packedGroup 6 0x292014c03f0236013402b8029006602c4396872b0a4606e4186897303cb11cc2ec41b98c1a186c00d881b037207162468bb28373015c30d860d0e56071413e8257003618b4034844903da25644e689db1d3e2be43d1824d0e22180419881b8838b006c40d862d0e0a1af4323859b091a3bf2058c04d005200cc02b803f02361f94807801b0162071424681e503d21c440f78705101a189c397844912b20fbc74f89d3139a1d5c16b852f124a0bdc19889b90f1907be807801b023600fc0268029006602c40e2848d03ca07a4388805704c607c413e82f706220a4c0f689db0f1620c43798b090c8a1e342ff821c83db0fbc7958c27089107a602b883b03d207b412b81f1011e0bdc493895b0f1507b6323801b10361adc40686270e5e38442cd41e98036147a0f2c52300990716058900f009a00fc0f2852303890796807801b009a00a428d8b8e838b006c40d80690a3e19dc35d819b04ae3d42058d00f009a00a433c867b016221a42ba857f0a2d02c60268523007e403c33c829d10760a04014805700d2046c67a851b0ed640744308924805300fc058881b0946147c03e89ff0d7619dc30d8257201e1e8c25d892d005106e6395872d0c36185402b8f0f1d0e20c417b86f3126209ec16b8c270ead02c6026803f00d2046c00d8ff1201e186c39f80b100fa191c0dc40b190461462026c03f00d2046c32581c50e5e0134058801b0f6e0c3419f8973201e24c430d81b90ffe0e5c3aa891f138e0d4c45884bb0cee0a0454b41b98946240403e89ff0d7a0a0441986fd1b0d02c602684770946046c0e2881b0a3e38240c189ff096a186c0dc900e809b00cc08d81c50e5e192c002803f00d21f9402280b11036147c10781e50c1a18c431d900f03da07a425a84bb12be09f47b98427117e01343da816d03de24642ec89590a5e274c17b878883df12d4238845909e62f8c3c3848d01d63ec44ed41e9807e01a432580450162206c08d81c50a3e083c0f2860d0c6218ec0f6900f0c5a00cc0f488a883db046c0e2862d0066001447488e70b7a236c224848d0d760c5412b826303e203ac041877502e2043a0f4c27d008a3dcc74780c3084e0654075848e83cb02c440d811b038a18b4019864b007e01a428f820f039e19e438286b504ae1234224896311c6021c04580eb01da05b455a41cf808a18b4397811b0976266c4728af90cee0a043b489b5061a25cc4e386d50efa1d5a058c11b038a18b4019872f0c96006c3db830d067e25cc80789310eae186c30689c7139a0fbc224848d039e0e5c05886b8839f3a6c35a41c5903e3fc431b801b0e560ba43eb8772838301c40ddc1ad02d5060e33c871113fd00fe08d8b6d007e060c25a801508e2046c00d81a70376148c0e28bc3005e192c0ee81c1027204c416b800908da259c7418f01039e227439541c191ee1ea474f89851e02154c0e081ce83bb05b40b884270206262a0ebc02f034e04c42a7816d02e2175421381031af9073e49282e90c523ac20e2c11b030612d401f81bb0a46006c0d3801508e21f94019862b088e24ec4be85530f6a1ee4395881705d20ee4492860f038906ee01f801b034e060c25a801508e2206c28f805703ae148c00d820f00ce147c40d81bb0cee09fc0e741d7823611e423d84a30d7627fc13182690c361dd40f841cf8f42154c246897b0d763a7c74241bb837601f202bc7b50f721cac02b41bb8aa61e844c0848d07de24640f441a782aa073a01fc183096a00542388b9708fe11f423b801b006606ec48c895912c6238c0e781d71036147c1078af900ce05c433c81a705ae00fc56e8d050d6900fe33c86090c1a18ec38d803e834f24644ac862d0e5e02bc0338af912c61ea44a48eff0066192c00d80050bb204dc3da8009117e0f5c2368367081220c43c081a683af060c25a8015172e006c23b8471037624644ac862d1431069e12582490799060e0c186a50ffa11c45cb801b034e11fc23e847703ae06ee40b82e90fae06ec30783b883af00cc3258e7902361cbc48c862d12b2076405789690a4219c40a7831106021bdc38286090c1a18ec38d811e837711c408d87e50e56205c17487d714aa24940e283b8834f060c3fe8b970036148c0e781550376069a0e7c4270206072e0d18f1c834f046c39582e9124a069c3fe8b970036205c38c84710d4a2d745b08b65028a2c2c0e58b4106f2109c1bb8af5162a05c4348819c8397282408d872b05d224943f283b707762c7c5b386eb0dca18944b28637038b07146d341bb88e21ee42a9897b1dfe2f920d3c72b1705060e08d8b6d0c8e046c00d883b0cee09fc46389b7136a3b844ad8e830306069c0dcc72f118e26d4741827f0cee006c3238eaf11ca206c28f8c270c5a128c35d41a782361f94395881705d21f5c492805707723c046d641838a463c3c237872b05d2001c529404f80ca013a0b4c83b0229057600284fc817311bc05c880a82533a7c488412584f6093207cce8707fe275206fc0790cea399a06ec4ab0d71014e39787b900a5013e12c804e81ab180c23640b3957239a404740778a42148c32888470169014e19a86d713c21792027c27d066a0932021c4b51cad00fe3ba80fc805326fc463402586d20dbc16b87ff0ee5006e01f8043009e01dc029871f00521bf432387b70e5e20d4012811b0036019c33b827f2032) (ReplayFast.packedGroup 6 0xa40268177005e006c38c806c80f3006c2ea85f70816065c0768d25135e079a036c25f00360cd47408ea301d603b424685f700bb13f400f84f880b724fc56f40598c52037a029c0050fbe1564290882f0eb1013602c802900b6014c02e847108ee18ac02680b11e722462026c02900a6017423b80cd000a00e400d8719009a13e4085840b021a016c0d587d7085622fc3ff880900da01e2026c05b00a6017423b862b006611c4014848d009a111202ec05b00b2017439780530c962cdc0148e2f0161017601c8053008a001402d801b0e3200a402e84f309fa12d40858197033d017602e803300a6016c59b8029091a3d6403c40b185c21d9a029c05b00b200e400d805300ba18ac3258045122611cc03b87b2809b01344ac40898c960114236405d80b60164014827916a6259c741807880a7016c02c80530051016e02c8039003600a42558b8f05c21cbc02d890100ba017e3dc81e480bb00a401c8059003612ac5c782e100b62404019863b0c6218343138719023600143258045062a042c083810d02e6102c3ba82d5074e0cc417a8bf10fbe0ca47e1405b803612ac5c7872f04fa19e438c86b500961ffc12b8069066a09344938f550eaa1d643dc8ae080b300e400d8029156219940ea8651108e0b5c1b183d90f6a1f3c17a8213041a0144388804a80a3201c314818b0eb5013674f8078809719e406e403980520cd429d892d137e00e425d88c6807300a419a853b12563a5c4938ee10cca011432484bb017100a608d87e500522ac4031866503c20cf4198852f03e200e4324867704fe013431480510f6a012c36b84bb053a249c495892d1eaa3a5c4df875b10161b3c36a81950d220f1c58b404b809600a45ac404b80a21ed4014804b0072013419e801b00c6148402d85d50bee055402f855100b226ec4bd405b80a200a43cd85210072192419e801b00c619940ea837507020dfc19888bb0dfa016c02284bb089a059402f80eb1b51016e01c804d0052192419e801b00c619940ea837506fe2ac408d81f100b2077412e890d01120ed45c64059809600a419e801b034e01443da80630cca07541bf8ab1023607c45e18b1108e63b943d04051809600e4026802903c218a419e806304fe19dc324801b0cca07541ba838100b6017441887a5016222fc37e87270d9a243402c89b700a2087c2de829d12262f0a058c01b0bda089202fc649008a12ec0cb816480bb19dc324801b117222dc51585f70dfa011425d81971db9016e014833d0036018c33281d506ea0e041a28ab10f5a2b6441888490caa193c02c88bf0bee257470e814c80b300e40268029067a018c13f86770c92006c33281d506fe0b9c1988ab102361bf439486cd121a047c4da80351d0601d2025c029067a006c031866503aa0dd41c082e71562046c00284c70f9a22fc56c87270e521954025811e809b00a419e801b00c619940ea83750702013400287cd0a3e22fa026c02903c20cf400d80630cca07541c08ab1023607c428d803e8097012c4ae403f8946016a01cc029067a006c031866503aa0e04558811b03e207843f2852f0ca2211c05a83d9098e1ed401c89f71c2e11cc2ec84b50c0604ca01cc039005219941478e79067a006c5588651108e0f643e580b50a6214cc03181d506ea0e04173811b0fca1c6435287fd00b222ec5168221023e17b430e868100ba11d201cc02903c218a4328833d0036211c05a84c7156219941ec87b50a42018c0ea83750702046c3f2852f06621b5c49389771eaa1d6c38c821b117605542ea8550805300e44ac802909e202c201cc029016218a4397804d0c9600fc02f900f0c1a00e433980c91c6a399c78540f98e5e157c5a1878e819302c432581cf007d00e6026805f201e0c34058811b12e60cfc0148629000a032401c867501f2391427387b50ffe2112064c04d201e183408d830d016225cc01486290e5e192c71a80c91c5e157a064c03f201e1854022861b067e0c3401480b10c521cbc3258b3d109e28b42008955096a239c5e9405f803602c4397804d0c960014014803f03d2011438c81ef08ee032425a84f309f6123425280eb00bd0326026801b0e3200fc02281f504fa03220fac02916aa02c20f9c0ed14f9032623b801b000a07cc27e84a500ca1fb480f80c883e703ac06280c3032e019408541ef80361c6431480331232112413e8471091a01a44aa84f309fa239c25a8e4283d300a4339803f050620ec058864b09761b5450289b4816301340028029007e046c1748ff10a123fbc13e8675003627041a383450fae205c493892b125a0ee42de8e97137e1444287862700661124223848d092611c4058828d04d902c638c84311e2e0f5a026c029007e0134058886b04fa19d4493892b0b7a3b844ad8e9703d21cac174864b0036205c80e80450a460294237863d16a612ec3b98f870e321ed47b9878b084e17dc41888ba83db00cc7e441e98e5e18a432583188163046c7f780290c521ee433a80b101f31cbc08d893105ae39043ab40b182363fbc014852305ee192c07c404d805200fc08d830d067e3fc44b9900f0e5e1ee431487570c1a271c4e785231dfe274c28a804d016106e60d2868681e7105c0d289e881632d4c7c38057082e069420088310c963c3a02bc15501e5013608d8ff10f721cbc0148629061a25cc3ab89cd07de)) (q (ReplayFast.packedGroup 6 0x1ad203dc48d0946022c23988fe80f3013433c804300720c3408d872b074e0bac16b80691e460d24198863703560d2c01480050a120d4c03c807b01d603b402e81a5094e06440fd407b84b205dc01780911b0a236446e817b1d3e16f42468867094501e633c843109560d4c7e0805d10ba130c0838bcc809f0a040228ab90c9212ec06186cf095603ac37e804e80ef13fc4d1864b0a423e8a02dc05703710146741893f0eaa01e404783610a75010e0268043120200a417080510e5e016c03b8ca1095e01e45a98967127e1d543dc8e3480f31ffc401818280ef013402d804300a200a4170811b00720d2c18687e502ee01dc16680fd06921cfc03c8bad00f6146423b80890b2621742968bb50f0a2eba044c6791202127422b80111cd901ee2ba850d0a4614d45d74079905a00a203bc02904b205dc02d804300a2013408d803906960c3403c82f5046608dc1068077034a02242d4882d06923c8c30a808d00f6200c41487b719350236707841f13d102260d2802905ea083411c830d171a02245cc807b0fce107c00281fc81131edc3bf884f173901e6014825902ee010c02880390476090411a8329065609bc03b81a500f20d244168b9903fa1ee40024079809a016c33c804300720c341fe84010dbe247a03bc17701da06240898a7e80b70a0403484bb008601443258045009a00e4186802900ee0cc4791861b0e7e01e4493805b1dc23ea203cc4a31202386c0478e3504ae14642d386bc80b70114493892b1dc23a5c5a9805b018501de25d864b008a14ec22689271dc211bc5a9852100b7328407689a280a301140268039061a046c0318fd30662192425d853b124e24ac7708e97157211bc40584710a42065472f800f02a5010e02680390c5a010c301872f008a014435484b509763b12028c03900861cb40348f2306621cbc019802905c213fc263817315e6200c209836d17e224f474f8586808718b401482e1009a00e418687e500a2010c16680fd0662186c30680450c96073c1a9805f000a016c3ac87570ffe200c3da877680b7001401989cd13a20fbc4a38449091a0c540bd817702e6042a028c62d00520b8401c8063066201a4028847309fe131c0b98af31006104c3ac8e9506d9014602280330bb21b8c3da8ed08087192c0e78043006600a4170804d0cf20d4c02d82f504b2014202dc63b041a1adc35c87ff091a3aaa028c029008605dc032803305c200e4194832b00a2020c69280eb034a123c04f87b90bb101463168033009a00e401488dd01623d543db818e808700a402680510c96073c1a9804b0c760bd4194804280a30134014826b02be0bd4021c32b00a2065401c804d00d212ac01482e10c96073c1a980430bb21edc3dc884f000a3c12021c04508e211cc027800501d6156427985210085014602684ab007218b418680290d0e053402085210c96073c1a9805108e211cc002852909e6147425a85a708de22fc4b387b7127e063a028c7210111013e238847302b90136014804d1ebe00a44e3804f0e5a1cac17088070139013e49e80390052096c02d804f100e016c01c8f230662013429d892d137e00a412d82810ce60c3425d806d0dfa01444188a6d109501b634a86cf10621914323836280b319cc2fd868b00b1016e01c8f230662013429d892d137e00a412d8281134e19cc37f8a390bf6016625d86ce809b046c01c830d00520164402825b009a24f44e3805b1e460e9c04b80ef06620b5c0b6817306d60694085808c80b72014396872b15620b8431487b70ea5013674f803900d206fc791872b0c52013202cc0390052213c38c806904b619d402c8f2300a23a7c0df40598c2a186c396872b15621bcc314864b1cce0cea028c93d00720c34014811b1e460e9c19882d7009e1ffc40380510ed622da028c409083e05cc1b4404f861a046c1d382d71e460cc401480ef06d605b40bb81730812042c0d28660809b3a7c01c830d023601a433a81bf0a7202bc3968f228073013c036804d0072006c01480510c961cbc02c807700fa01e423b8b530f72016c4b34077805200e403680510c961cbc02c804d009e02e4022801b00ee11dc03c40778c5200a440382e100ee377c3ac4051809e00a403682e10072006c55886650ca2211c7e983d90f6a014205cc4710c961cbc02c8078816b022c041848d01d613f202cc0590cf101e6032802f02ee0b84029801b0e3202d431386290d721ad412b87ff00f213f427980eb096a020c6c288d906e20dcc6e48ef9075e031205ac06500a6006c38c80b904be201c05a40b980ca014c00d871900fa247c3ff8257016b1d6403c89cd09fa237c72d4053891a128c12f88070c52022c7468758809f00a403682e1009a05dc017806500360d3c058804f091a0964045404f809a00a4029804f12b1014e00d8039009a00bc014817700da0b841a7862d01621c4433c8065123211c40228f8f000a382427e84b501d60244041860d0c6218ec38782570c961cbc35d87ff1396014c47482f5118a03f4088810f0ee902c6316802905c2236446e8eff0b7a23ec7aa89190892026c238848d00123e3c0028e090faa12d4325872f08de1d5c29083d480db01b4014804d02ee00bc032803900361c6405886791026066c1ce848d04ae022c46c804f9d3e013a058c0651d4d01b601c801b00da204c03e406d8072) (q (ReplayFast.packedGroup 6 0x35a419881e302ee002c02d801b0a4601ec7988b8e804b00a40bb800b00721f940128ab10cca07544678063012e12d43528649013a0bd404f802b08e604ca04ec039012e1a9425a87e50052009455888cf0cca05dc005805b0162006c324851f102601ec0cd861306c620c408a4097804a006c01481770016016c01c8015013a02e428f807b012d02e601280390fca00a455888cf00b602c600d8177122224ac74f88e1127a020c1b480eb0812102c0e5409d80c61f940148ab1119e19940ea81770016027417a802b013f24444038e9f1af5018e33281d5005205dc00580391cf2046c194814903460554205818915e100ae21b801b0a3e19940ea8063007239e4014811b0fca0844106802b123e01c433d8350813b36cc17a82370472120204bc01b1c2e192433280291026066c30985451452148404b40258c9600a401c8025096a05a4352405f8e5e017a04bc039002a11c4014817700b6010e0218926804b009400d802902ee002c01c83351452249c74f88fb127a015c1b481a3020617dc61440439dc223ec2368009026d009601c801508e2006c01481770016016c2918335004a010c03d8b8e808700a40298039002a11c4014817700b6010c09b896f1f6d014e09488f6808700a44968910804b05dc3dc872f06ca014c01288070bca3a541b840258e3219e403e890115be3a540bd400b80b600e40148043004a0b84020801b012e09640bb86a50ffa11dc238862d1136246470b89630c961ea404d800900160d9a04bc0430072059c0128039178600a4021805b00820cd400d82e1000a05cc2058bf1100e1a9403bcb111671016e01c802f00662f0a024d00711f9009601c811b16da016c0448039002a11c401480430092096c00d87d7066a1cac002871908ee00cc3158a59088a25644b18e9f128e08a403b80250816068c1114089807239ec01440778c12182c37a405b808600e4352404980361f5c02181ab000a00e4014863710261c4456e88bf087a10ac024855b0ff9012601c81a31265010e020804900b6010c4b3893b00722464238804100363b844db813b0fa9016e01c811b16da010c77089b71cde276c4b3893b0c92001401c8e7902361444019805b034602f46ee814910760bdc03b87910bfe181422486cb091a1bf4081805c80b7010c77089b70072016c263855b019d016e014840b12de254c01c8e790236053c4ae814b05ee20ec0ca88bc809b01ac0d040498072192473c811b009a02243328f7e8087001401c8e79023601040218049034602f46ee814900b601de0d1801b096a040c10080e508520c4a02dc64900f20004004810303f605b409b898911ed01260218041003619240028039005205cc02484b500ee1f5c00f85110066016c47b88b11d3e09fc33b8e2d14521b3c418825b0dfa342a046c48d089218ac25540778092010432480391cf201dc04484c712b902260148039178612d40b440778092010400d80cd0faa012431684b5189a010202dc005026e00242ac852100f101260148041081605cc0218649007239e408d801508e2012402680330c5a24644ac896312921ea409b800900f211ac290814f12ba052c17b883b0e5e065432c86c907a5013601c84770029012601c8015008201243b782eb0082006c2388029081600e473c811b009a18dc288855b0066053c4ae8bd502960bdc41d8195036a2de402d894d0b7a0714221405b866a0f3a026c04100361f5c2388029081605cc0218649000a00e473c811b0ce611dc23f847d006618ac223895912c625243d48137001201e432c8521029e25745ea814b05ee1dd441d87790a1e065421e818d079e2e641b08bfe8093006c3eb872b007200542388029081639e408d81e3124a0e9c03b883b06620bdc23b80330c56111c4ac855b1292320c0a540438082006c3248005007200a408d82d705c235a40f1872b0fae0cc441d83a705ee01dc339804902e6102c02680790a4202243b985110a1e189c31f86330066016c07f8043002a11c4223824318ee2562021c83b0036192425a804318020f5c37e8402811305cc339883b0662006c3eb87ff14c2022425a8043180214443bc862b11c90226205801508e211dc019862b0a7a111c0358b1112b22bdc63b407988de1c5c236404980361f5c3958005007200a40d1810303f608040ad8429009220241a840498e56056c01c81a31266046c1d380290ee6143c2ad863f0c660644024877480ef18dc77a404d85ae046c01482e10e560e9c0f1883b1ad200140b9804d0a5a0514622850f00b62bfc5fb81c71711016e170872b05ae056c0c6404d805205cc16b81e31076006c17087d7023635a400280391cf22f542ac814b0a1e007c0da818d188a2fac2328bee808717346224041972e00e6014811b00720c34021872b1e460e9c19882d700f20a0429d892712563b8447d8e97008201dc0b98139008a12ec40581c30bf1010601c80430e563c8c19880790a76249c47d8ee1061a046c1d382d7005201340bb805b0272010455c864909761504237404d8072010c3958f23066201e429d89271dc2013405f8278809b013401c80430e563c8c19880790a7624b44df892b1d2e249c770867700d2013a03cc04300720c3408d872b074e0134014807906a619e431b808d09560222046c3530cf201a431b802f02ee096403d80898ede) (ReplayFast.packedGroup 6 0x3a7c4c28079000e01c40b885370bae05542a7855108ba12b45ee883110da101c1bf8bf480e3105c12e825304a20cc46904041805e04dc02b816d020631e201cc025003614c429985210016045c0178041024e00e447b8046808318f440f81090946009400d870d036639e429885330f8a1e7c020845700b7004c0a440418a2610dc00f847b08a61f6402040398cee18f440f810909461c340d9812705de144c01c861304121af42c9839506fa046468b40398a26128c31e84371cf21ce41ec8831007212d400a87d908f211ec2298041965a1e547b3403991623bfc32484670d961b5423886fd04f6115c337821f1c31009629887390a42002c3e18097004a00b401c80410c7a016c4098773022e00bc16b80711fb2011c7da816f11ed01c6017811718e9016e02087390f86025c324800b0ce6016c238807111ee3bfc4588e9f00f2001c3e08015098218f473c87390f86025c324800b102e1dcc2898089011a2b3422b80130292055c0d9408d87ae22fc1e18375071604640e040898e721f0c31e88170ee60bbc08484b5012e1bf439384cf0d96115c418803706c619541224081902e17dc48484270dfa3e0445c4071805e002c08b8179034e01b60ee813080b71ce43e180970c9201b447b805b1dfe001c236406d8c7a1f0c017804312f63a7c0298817034e077440c405b8e721f0c04b863d001623dc77f8e9f0d56005423c847b00a6205c084877305de091432a81571f69014e3e0800a808700bc00581171a1e075a020c7390f86025c324847300823c1c4ac896312763bfc3d4897d08da002400381d704be301a020c7390f8618dc409877305ae11cc01880970c92002c28f804103361aec309820d1f6a09bc36881dd008501062d28516805b1ce43e18097008200b4290800b09761924019805a806b1214264402d80820094290802d0a6212a428b402d80d639e439c87c3012e19240058053005a00d402d84b51f060054588848101c608c414a405b822e11cc02d405380d611cc39c87c3012e192400581170066014c61e838f096a0b64095846705a204da029c4730016045c0198053002a12d402dc46703b2259c2ff862b1d4a30dc107405382aa00cc005811700d639e400f8f8316221c2c07180a704ae09ec0b6813111ee23f447d8e9f07de250448980a512e2309a020c03b0c7a129422b8041003e39e403582ff1879010631e803b08ae007c39c87c3012e192425d8521008a11bc77089b71dfe25ec4b78f530016010408585f7167213e433986fd00da0a0c31140418c7a00ec22b801f08e21ce43e1809716fe175402086fd00a619cc28f4053850201b2020c1550f860174063884b027a0f5c59e876f05b22ca2012c7390f86025c32485310a6614840058025008a12ec23789671dfe25ec01c8b95021a1ca413c84a508e201742ea8b7f0bed00e600580450c9212ec290846f0b96259a012c23b04661ce43e180970016009401c863d020a1ca4020847100a61dcc16b844b022e00bc178805d034e175409a85dd0a9d014e39c87c3012e041400580250072205c2388729022e00bc16c8177089604dc02e87a90baa17dc4c28b7e8083002c02081051cf2005408b802f0982016c40b8809102a0b6412d81770b2601c40d68095026e014c142405b802a1304394863d1cf208ec11987c30e72002c3b982f10a26109445b83c302323782020c63d047608cc3e1873910261dcc1788263007d00e632487c308e6360400a84b508ce259c49d8e831c76204c39186d11096107445b40258e721f0c04b8649004a0f647da8831005211cc6c08015096a119c77089b71c5900a60358e7904f2129400f80811879009630c802500523a644bc4029806611cc6c0862b0ee20052012c6130c1202c2005c0290072016c0058025178611cc020801b011208cc11d8d81002a12d40468ab10cca075417a87c3012e192404e86090c26027c29081d90c5602c6409872304ca1ada04fc039004a022402d8bc300160104014808d16b1027600d87c3012e19241ec85451062148423381d91dc217f44db8e2a812f194442383d8811b360400a84b5003611cc32580970a46119c0ec8ee10c4e18ac4db881304ca231c56e40898072002c0128bc308e6010400d806b00b639e40148089096a02740d180f7012a09ec058864b012e148c04f846703b2259c315893b011a2e3a058c039004a027407b8e7900d6068c04a8bc3011212d400584730082006c08d866502a6148405886ef0dda146c1b140b1956209ec00d86490cee0a5409984670caa1f0c77083d9136e35c204fc6490a4620ec5f281d91dc217f44db86d4813b00e40128bc3011203340058473008200a40aa840b167e146c0d5842a811300e400580251786010473c8029002a022461e8db302aa102c026842b035a393c578409785c21ee439785d880c7187c04a402580c6019c012407b896a1a942398eea80c7096401440258072046c0128b6c805706cc73c8199012a09ec7864025805205dc0058039004a0b5c17081e3005601ec31e8063046600f413a821480f718ac72e89b30605018e015802505ae00a4170872b01fa046c6b4833103c6006c0bb800b00b600e448882771d4624ac496848d092623844df8083027603ac00f847908f61dd439484f90bee05540c48aee8057009416b802905c21cac07e82f70236)))) (q (q (ReplayFast.packedGroup 6 0x6c051800100da00240268073000a1f0c04b88170086005c12240978036028c3e180810002011c00480b7022e1ce419982d902e6102c06388f711fa23ec76683ef12820b041b68dd10ffe182404b40c782e60b6408b8511006604da05bc005028e007c2ac40438f861ce440b8042812f1f0c39c85110ee618ac01984491f4a12345888d6c80e71c9c03940758e721f0c40b8043000a005c02688bf0e4e091418482ed065d01b632a831d0a89013623f87d4808718fc1778772802f109439488be8013045c051801b0002227c040804701a600240218033014a25644298e9f1d9a031c00b82d9058204d417b80dc802f011c339801b0f861ce440b81a7026204d40b682d70ee6005c13f807480870204051801b0002227c02380d3005200bc06481a703ba404a004c0810146006c000889f008e034c08b8333034e0024014802f00d9002608b86730c5600cc0528959160604d2000c339019e0bdc00d8097102e02dc08b80a30f861ce4023800112ce24ec75280a5058218f406d4001819e020429080b705ee051473c801b012e205c08b80a30f861ce400088fd126a260416082d70ee618f4239800900860132000c0cf010202dc17b81450146006c04b8817022e1f0c39c804707de3cac052863d0ee60b5c16089370a2a03640008007026e04d40b68155084e07e479080f681b3033c17b81170a42020402380790c0628f401440cf816e006c0518024812f02dc08b85210102028c00d833305b2025c067807912ce3a9416082f70049033e16c8333016e045c05180470036001c01282f7058224d47958f2e812f0b6419981170102006c05187c30e72011c30086030c920b1404b825b126a3b34795893d045225c473c81450f7e01ac07b8094816f028c2634009896a119c234860300123982040c0470102259c74186da810302dc32480a3008a12ec2378521157211c4023801b019e045c05b86490146011425d846f0a422ae42388283008e19cc00d87c311d226dc06c847304f200bc0328f730a06020447e817881b3006c0518eda819f045c02285bd017e09e431589131db502fe0178065119102de023833903be0ce408b801b01461ce43e1809705ee227c2908045008e1d2c10b8603006611b423882788147011c08b89ed0146045c19c8afb126a0fbc02387fd08e207b406780288147191c41d82fd0e66028c05b87908147191c41d80470ce61ccc29180a3050612ec36a80e1136d028e00d85230fae001429085591cf2148c0028647008e19cc3998471003e11dc0ba862b006601ac5888ead2022038c4da895904f609b422286fd14b101564ac8fa4808f037c00580a300aa24d400d88130c6e045c05f8afb0e7214443b9803305ae0b142ff804712b2036206fc3390015028e051805513b6006c3da87c31076191c00587331ed9036e16b87728147028c28880bf80aa24d4005833901bd028e051895900160ce402340a38066006c5c7848d0e2201544ed8449088617ec2ff847108e600143eb8d0b1062211c00582fd02461e4202ac00b1e56006c409833900aa19dc13f80ee80ab3cac19c801b102618dc56e82570dd2036c00287d71a12210c4268711171e19e41f780551696064c288802f01b10156284801b000a1f5c40988bf0392015403584b10146128405f859280ab102402a40db92fe036c00580fd0a46231c3248e6f1e5612ec4fe807881b7006c409863715ba1c4433c825701fe03f406d800a81ff11cc03e40db8c96148c7378f2b08ce11b425a80070672049406d40fd8036204c31b800b0e721f0c3b980fd15ba211c04b8711116e0c246e5838881fb002c795801b102619dc13f833901df1b4412782570339037e023801b102618dc005811715f61ce43e1877305ae0b1416082f700161ccc2ff895912261cb400d88130f8600947ec8ad881bb055457140478036204c31b800b022e3bfc4588ecd15f61ce43e1877305ae0b1416085ff0c0a180c17b809701ba009402387ad09760a0c6b840dd80361ce43e182f7012e204c31b877305ae002c08b80050a22131c6e880330f5a184c424884101b2258c3d481370ab205342388ab917aa068c456817102e6128414f40d9800a1124246851f0645011e00d87390f860bdc2ff88130c6e1dcc0128ad9008e23f41f789131fb1011e30982d70036204c00581170a3e3f640cd8033095604dc0bb804681a723f41f7851511ee002c33980a507ca031c01440cf8036032428881a703ba002c08b802f14263b341de40c9801605dc16c8117005e04dc005833305b2045c00d88f70a2a3b3457d82c10e721f0c17b8097018f002c49586d0818b00bc2d840bf823206ea029c92b00a502e6291800b0e66191c08b867308e202f405c801b05fa20ec7de879113ba14544c181d6817b11c425a801f0c520ae205cc1b30a46002c3998647022e19cc033825d009209ec128892712b623ec4bb8ea9008502c60bb81dc813f00bc0758103010705c40414049805e0394075810302e205540248130813b00a400a84c5013e02742858534813f002c3998523096a023401786470ce62f7406c80d300ce09740158927125623ec18c88e10d1a05e40ee808a813b06cc73c808902950236323878f1d7e3aa2044c63d002600842b280e903ee007c22b40718dfe19cc31e864900361dcc28982d7008223dc3d48eff1162) (q (ReplayFast.packedGroup 6 0x9ec25a89d90d550316004801b0d89028e03386770062192400d85d702e2031409888f70f5222c474f88c1130a39942ab854f103e119436585170b5222042ce8bf4808f028c263800900360c6c0078859008a2ae425d8046816f01b42d940a38012006c00e400f801e002400d88590146138c26880d0815b133c27080d08147028c004801b10b20344238800f09561bfc4188f8305021e0a051c0090036216400784a5095618ac37f8673091a20c425a80a300d6192425689b7136a23ec4ce830b0d3a1ffc4028257001606cc18d8e79012a0fc41f3839f07460b5c0b68181022e00cc7f2812e8147002400d8859001e216c01a40a189fa033427c406f8012006c42c8831125a26fc773400f8012006c42c867700de0a04007883100160cdc32484bb0e7901be007800900362164418806b0cee1924588800b03663e0c73c8337096a025413d86d5136e26d47708e83049e095412b800707ea1c2c03d80ce803b06cc14b400f8012006c42c864901420074037806b0012006c42c8677032620c405d8b1107ea02ac07a870b006605b40b180131ffa045c00780cd09fa1bf436589b711f604c40aa80a2814301bc035801d0326002400d84b516221c2c007c00f09220fec071406f8012006c42c84bb003a064c03786fd107a002400d8859050220c40218677150901be004801b003a01a442c8281008a20c434a89bd0016045c3c18bcb16c50076004801b10b2028437f8831016e1e0c00e8473000a11c425d86490ce61b344db8ee1008a11bc290812d0012006c42c80b701421bfc41880430f050076004801b10b202dc42d80a10dfe20c43c1847101a21324037858f0de2192433986cd136a26744db803b003a09e431481d11f76095c7fe80a9101e02b205bc00900362164324867310621bfc05086cd136a267458880c907ea095c05b40c98012006c42c8b110c9219cc41886ff01421b344da899d136e16f442d85770c56029406981d11472032426088ad18c6004c44140d38012006c42c86490ce620c437f80a10d9a26dc2de80a5162201ac12b80a9019f004c051c4c70cb90286004801b10b209ec140806b1622028412b80a9001e353a050c0090036216441882810dfe19cc05180a1134e02de0e880288143192405040a39062002400d8859050209ec32480a3016e0744004801b10b220c442d8281162201ac13d86490aee032425a84c1095a26dc2de80a51cf202540d888ac8193006c7c140b7962201ac32486ff0ce6006c4d389ab116216f436580a5096a001406880e314f211f40078ff70d09028e31580090036216437f8673106228e44d380a1916219a4365409b8976058204bc0311f1d020676d807988e2104423b40098012001c005884b00020b7c08b8731108e0ce416289351e56055a004c8470cee212c004884700f2002c00082df022e1cc43248339058a24d479586070c4e18b43688e3480f3002c00087310c92020404b80788103002c0008521010218b4005800105be045c04d802f02de23dc09a813702ee069a04dce7900d6129407d870701ad020600087310c920202048c00b00021cc43248629010328440a04009908e19244258831008a12ec048800b0002026c55c846f08e211cc29f80a1010226dc4da8fbb0c520022050c1170bfa19cc2f08ca1138e00bc7d0409b80021cc404bc9671d4a283a048c4c70f9a001442588471062156423886770399020614184bb0da901b616f830f1229010e03680650086002c03ac045022e00bc695817880db002c02182db0e6211c40368ca10c52201c3ac8073938e3a7c703406d8016010c18d847309fe131c0ac88030c5a0b6c3988117006605cc3ac873b0135010e238804300160b7c036831b098e05640028731008a15640a687b5036e06bc0398ca10076141c314855f138e38c432888590b2e005c24f845680e70b7c08b87310c5a00cc68c875680db0c6c2638159008a0194036800b0e62045c16f802f0d7e157a036c31b098e13fc005804500a6216400b867901da019408b802f02e202fc1a988dd0121014e27f80ed00ca002c02284bb022e00bc3b6404792de3d4c5e9814c808711c423980470a4214cc298804d008614642bc882301fe13240f5404380161cc40228629008612ec32486731c15010e022805300da182c30d80430f6a20fa029c06500160114029406d84ba19d442c86510c5201940058045167a33ec38c84b50de6278c19d8f65124e3a7c07580ed1f76269c10d85f701410136005831b19423e1c31486090c1a18d433a804d10962cf41ec80578f6a1cc428c81bd0bc2167445d89c70cb21c62026c62900161cc44008f15138e196441f87eb065a0cac52b8519037a0cc42d483a0808f11cc0058731063611c4023804d19423e1c314801710b2369478a404d80160c6c0228065009a014e39881171e2a00bc35f404d88e6002c2388e5f022e0b7c017800f002623040a988f700ae0692023c47300160c6c022847110962f1c3da80171f0e010c40d84a30a3e045c05f86bb01fe249c12b808e80873e1c032800b0e6218a408b82df005e23047a240178c1215aa004c47308e2172c65040018012001402380a30036000444f80810f861ce473c850900da005c18487ad15b215645ea814f0c26143c2888471003e0f0c010862b0066122c223849b10a6014c2108074802f) (ReplayFast.packedGroup 6 0x148c029846f041e259c7418a88807300e400080d1096a002c08b8649008a013c33980c50e6602440408b371cb202bc0a083190a2a25b44e38939136e11bc290808f05021b3c77386fd0f0a1ebc06740818002034425a80390c92002c08b804f0ce603140228523010211bc2768278818b0114000831b00f209e431586a9098e1f1c007404f808a328433b8069006623544ab896f137e239c027408f8016045c00082d913ae0b0c17b80c71345020604086730c8e002c399800101a212d431580330632247449389b710a6112414086cf0d26023a03bc00b022e000409a813702aa05b40d2841f00ed0246323800101a212d4005875d04f20b7c07c408180161ccc01c800101a212d41408071041e347419b8fc680f30114000800b00861cc4314899e80a71ccc41987bb0a46037a01cc02f0016045c00080d1096a1924022810f0b9624dc4de896711ce11ac2378bd30a4201e40298733007219cc3c7891d0c52208201cc6490cee00e4071883110661e143d780c480f3002c08b802f00ca011428188fd021e24ac00081790a82148c2ca813100120c6c0b8856c80ef17dc0fe40718cee191c005873310661b544db895b0a46036200dc17705b200bc08b817d0f1d000e315810c8003002c000807700f2020407d801b0672036c5058a570f7224d43ff83ef1e56244c03886750db60244001825504f6039a048c01b00f2002c19c800100ee03ec04080db0f72295c3ff8a0b126a3cac1f7891300e219d461a86db0b6a24dc28a82df022e12540d184271ef901c64fb818300e2095c257827b00ce093203cc08100ee002c3248101012219dc03c40918ce60242080c4730c9203ec7ae8c7f00063b4a06dc2df1e8e282a040c077001600042fd85fd0c5218b403cc3390002282c49a8f2b0bb624e44ef801b00f202043528e168103000419c8a0b126e145449a8f2b05be045c00d827f0da23b3c035803b095e04dc06d820e80f3000417e8f0280ef002c03b84c7010101de00581170002192c326800b05fa000419c8a0b126a39bc08b8077008a01a40bf8b53020101de005800500020ce4505893500ee0bf4352800b000201e400a407792fe3cac00d86d1118e12d403b410f80ca0032040c00100361f3400782f70101043601884931f11041e50582df0a8d04163e1800b00022f1a030c1170ffe207c0bb833705b2096403040fd85160a1412240fb8e620002060c045022e00bc032800d017e026449b88e904f6282c3d780c10662065417b8406815b18dc40f880d015a1af2078c4dd09de0342077c4771cbd038e37e8c5f0a3d03863148afc806b0b7c01a40df8c9639c204dc0450135027e04f8b1081b705dc09540d98c8e3aa2012c025098d012e1a9804a81a70cec14840cf902e0fca064c437063d03160028d0a81470a044f140898ca233ea038c679075101be004874c80b70024763402780120d8a011c5370009005e0048016803b13043ec400f8f5a00260048023003a006c42c805b096a034423b87bd08e2009c0d9831b0016003c0338677106200bc036811700de148423280dd0a06232a037c00b022e39e40378155019101be2a985dd0269016e0138e790012006c0d9802300161cc418d8859003a1924418806f08e201c402d8e5e80e318a47c584ac80df002400d88590cee19244188023004e06cc73c8047136e1b5413d800f0016249c3e088dd0636019c03788f71dfe3b342338a0b0a42091c0a9809f0ac901be00581170012006c011806d001e00bc01381b3008204dc0b884fe808f0c6c7708f7508cd009e01180090036216433b883109760a040218a848047003c0058071136a008c02285ca804701c44da8e8300461e643cd801d0c7a1ce400780670012006c42c8677086e216c023865d04f6009c128862504ba01ba038c0230f321e6c00e863d0e72002400d88590cee10dc324885b106200e4023865d04f6009c36686250dfe01be33e8b2c8047003c011801d0012006c42c86770c92216c418831b1cca24b44df8039036639e403887a500de09ec044814880df39e400d81b30daa1b3425a86ff0fb22cb40a440398cee0a047734023801e019c004801b10b219dc418802f0016045c0118281001a3ba2011c0090036007439c831b10b615dc011865d15b2046430982091325008e004801b00de003c00e831b10b2008c25180390e4a098c41e40718012006c18d873910b219dc00e864910b615dc41880470cba2b6413d811d0232184c36682090dfa1bfc7e040239062003c03380090036216432486ff04ba03c413d806f0e72007442d85770a421e943d380230d06130400581b3022e0122011c63d086e006c312820912ca009c0118993068206c408b807107fa0e4c0b5406f803a1442023c1b31cf2022432e40358e62045c3aa873b026d00760238009003600d402180090036011c239801c806b002400d8859008e11c406884730f8e00d4260806f0afa002400d885b098e1c22037c0090036216c2bb88ac806b011c004801b10b211c4068885b006a1324243800f00ca002400d88590cee0a0403782511e16386c12b8637103e1af2023c009003621643248831008e2ae425d8a86808f0314298800b008e003c004801b10b220c408b80cf02aa02dc05140cf8012006c42c8677018a148473c81b3063620c4064c149020619240108565159e))) (q (ReplayFast.packedGroup 6 0x1f6c28788ad0cae19ec29240478042207c001802d1cf200040d9804701a203a479e847f08fa0a2c0fb80f10d761bdc17684150fba0cba023c119000614243248001005a06cc25a8047136e3b8461f4047898a12d400e86770daa038c13d856503ee143c3a2403f8f6e248a012c0111066002c33b873300a6045c00186490002011c01282f7060a0c5c3c889db13aa39bc75286ab0586034416b847f08fa00fc4d44047805a39e400081b31d7100fe30d86f70159004600586770e66014c00d8171000600b473c80010366004401cc0ef0a22004c7ea86d2802300b42388015096a20cc00586770e66014c00d8171005e019c00180050c9239e400081b3002200e401f82f7103e00940108119008e10fc0278e8311b623e404289c901d60aec031404f906626d44ea86d50d961e1c13d888d110215940fb8dcc808f00b400a84c5096a002c39980670cee000c0028649000202bc75688d9136a038c05a8b7904ae02b200dc003000a000401681b3003500fe5e7862d1fb900e633b8067002200b42388015096a002c3998053005e045c00180050c9200043c889db13aa25fc46f8ea50daa038c1638247016a05b40b88598804b00b473c80011a190046238800b0e66000c3248001005a06cc29084610b8e27540908d130299001e01680010cd1000e016800300d6192473c80010366002c7c18b11012a09ec33b8011000e00e4004831b004a1cc4314802b0c0e2cf449a84010662282a01cc06b0e6600ac0d38143094a035a015c11705b2096c19b8bf3049d001e0008e7900d606cc588809504f63e0c00581170956083c16c833700560bdc18283eb058235b45138935000e0322008c001005a39e4001806b03662c4404a867704f63e0c25a86490016004437f86cf136e16f47aa80a51f5a00a2008c001005a000c0358b110cee3e0c26284c10956004418d802b032601e438680f50152164c00985310cb900ae01c84ab00160b6419b802a8073000473c81b31d320522015c0011cf201ac0d98b11012a09ec7c18033000e23f44e4816d03a60522003cf2b1cde0954003807a802300040168e79000601ac0d98b11012a09ec7c184b500e1000e008802f0c920004005802b0ce6000c012806d0e6218a47fc8076804b000418d80248007000c01680b8805700440018001005a06cc28f86770056002418d808100722cf440d847908f600fc45b840504d21f3c07e402b8cee004428f802d0162000c238802f0016045c00081b30e66148c029881b034e2cf409887a9130a153c01585d50f6a22fa008c003011a004402786ff0ce611c4324802d000206cc25a801f008e200431489ab04ba1a6a027c0110ce60004046831b0016045c0168e790366019c12e804904f6094449588e1013e1a8a008c6770002023418d80090022000c238800b022e00b40d9803908f211ec480804f00da1cc43de804111ee1ea47668659130a2d3c01584010a4210543f5800e809f019c017881f003e042402780e509220a2c07e86f71ff500e60018471005e1924005808f0e6200e2047c003019a019c000831b005e002c08b802d1cf206cc40f804f0d450236008800308e2000401681b30016148c3dd864113ba260c015c5530a9a05542ea801b82063082008c677005a0202001c001005a06cc005801b016200ac59e81a70006002418d84010662041c0124003803600440018673005a00bc000800b013a0b7c31480770a2a3962015c02d002219cc040401b8022000c0168015098a130425a8649000206cc00586ff17ba006c015800906361014203841706620d0c1a0815502e2041c4c9402b8e66148c046401b805a0004324800b0dfe2f7412e802f03660b640bb801b1392002418d88fb080a101c4a0840906620da2001c673005a005425a802f0c92002c23980030c561ccc39881d90a42023c0824011805a005425a802f0016045c000867700ce024405880971cbe0044040881b034e013c01f813104ae23dc74f802a812f00b40588677005e002c08b864908e602040d3813111ee23f477f83ef08ce025c2908523020902460168015098a12d473c80010366023c72f80130296140429a9000811f019c33b802f0016045c3248001005a06cc23980811aae002418d808f082e05540b885d7026223dc3d48eff130a119c2ab85210f6a003a047c6770c921014200827b06620954493892d1dc225dc4df84670d9e1b54290887b10ea03742ab4081805e000400582d902ee27cc3df4079800204646314059801600040d982d91a3a24dc28a89c902da05cc07b841f03f1014e08b82d917f21efa027c0eb020607dc078815502e21aec8048130807318b4047402d807211c40058117005a11dc0198069012100b6062803908e2000402786730c9212ec55c8ee1136e014c18d807900b200b408240598ce60202029c0c50072013c2388ab912ce24ec05284a51dc226dc25d80450c9219cc00580bd00a60ae4502809b0502205c36780590d1a36fa04dc039009e11c455c896700163a0c703404f818a00e42388001001612ac140867700d2192402284bb157202cc0c2809b009e259c4b78ee104ae20c40ca831b1d063d4c4db853b01861b3c198833701d61bf42008561015503160058117007211c4032802f012301145f08ab8811f31fc7694025804a0412040c6ff1d25013e03480450c92) (q (ReplayFast.packedGroup 6 0x1ed45988801002e00340658e3480130084000800500da010c003862900161cc400e86750006194418d8009002a05540118011003214c400f801b01122cf430d8057107d006e3de801a803f001c314800b0e62000c00084d30d56259c49f801e8033003c02d87b5097a179a008c011001a129400e8e990042001c314800b0e6200ec001800100d20014022865106361484007805b0f6a1d0c2f3814d029e14644e381950032061c77c8969014e118c04940238042004400e8001000a0c6c0068f87002e14c40264021800200140018739107e1ed4328831b00b614c42998521001a00442898027000e007433a80690016005425282790bae008c0aa84710a9a2d5c0de876b166a25ec5b78b2b05763a7c34b8252803b000c002865100020c6c003800b003a131c598800f00de20143da87310c520b6c0398752803b0034008800b022e001402280030ca2000418d800709061ce413c805b08e2148470389271e6e3b8406a8d1c8037175c78a82f30a99001600587330036192c00e8003000a00340038001001635fc31482df12d2271c00fc5e10f6a038200ec0450016045c003862b00d22f2c33a8e588037000c00080110a46007400a8155003e11c45a98eff12f6153c2a985d70f6a1ee400d401f801a192c0058733000e09e43dc86291c5e178200ec00b022e1ccc00680070906347413c830712690046005811700663814008401b909e1c6440b8b3d116d0056006800102163542008c0a5000d003600d8011000e000c000800d03660a4435287fd01ca11c423b806701d60052006c0450036002c08b80bf11ba0034017806501da020a006c011001600bc0328117001a24ac02280bf11ba001400081a5003a006c20b8150803b002c70380068037097400340158062124c66f8e3a8023001c000800b022e00bc00e801b00120c6c022810f1256004400a800b003a019403a401d8016045c0038003000206cc14886a504ba019c024401b80ca002c399802f022e001c00180010c96148c022810f0b96230403f892b12ce23dc2378179096a004472a87bb0f0e1e3441882f7002b005407681710ae5005600081a5082e1012008c0070006000412e80d2800f000c003865100020c6c33c800b06a6150c00a84c7001e01bc3da80430022248c00e4015802212ac00380030cf200041a985430016045c00a819301760a7c48f8155008602da00ac00b022e001c001867900020d4c2a180451d8a12d419b8015008631cc4e28929123d005600884ab000e000c00083530ca20c6c33c87390336016c41f85310379004600380030cf200041a98543008a028c0348ec5096a0c6c0058117005e02fc0878099124e24dc076801101e60cc450581a88023096419b824c800f0044002800700161ccc0018353095600740508b1100d2011400d8014803b00ec077401b8016045c3168bcb00350056001804500d212ac1a9800b022e35fc4c88bcb126e3472008c0070006000400880138d4a3e0a008c0070956000c1a9800b0e6619e400982df0f720044650891f16a6064c0288966802701a400384ab00060d4c00587330c6e26440258d1d066e095c49a83ef1e5639bc12985fd12262d4c650400780ce00bc00581170e66000c33c800106a6001c002864b002a007403e84a301de23ac23b891f09e613f4009803d006e1ff425a80eb055a09bc0608113103601fc41881a51d722f3a00ec02f0016045c001862d0036214c087891908e21ff200dc00b05be1ccc0008937139e282c2f08759066e1ed43db87ff07890056001835300ce19e4000800b0c6e018435b807d0d6a095c246801503660a4435281f701c90056002802f0016045c00080451f0a2374043808b03e603ac0bb81a51841001e017800b022e1ccc0018001000e0b7c3dc801100fa1ffc3aa8035139e05c40bb8515021e068c020401180160b7c02f400780060d4c033802f00161ccc33c80010c6e018435b807d0d6a095c24680070886258c4718087011603ac008817103b50046017800b0e660184001867906a618dc35a848d00fa001c2218959022e380a003c0ff0007000401681b300060a5c0058733002219cc00180050c9200b473c80010366005403580071622025413d802b00360b7c502862915ae26d405786fd0dfe1b544e38b3d10620a1c3ac401b801600040168e79002a01ac0d9801116220254399867304f600ac00380030c9200a4315875d1f1a1bf4067401580161ccc0088673005a0004017801505be18a405788f7138e157c05889c8802b000c288800b0e660044339862b015e0152008c003000200b40d98297002219dc324802d00162c4425580150036064c1fa8fd10c5a05b41ee401b802200b473c806b000206cc588809504f6002c39980070cee192419b8d1d126a3cac4bf8ecf0daa20cc02c4015805a39e4008806b000206cc588809504f63e0c26284ab003a002c39980070cee000c00286490a12017407189b7136a3cdc18c8e831a3a309c03c829f01ea2f9a008c003000200b40d98297001619dc399805300061924000801b02e20054008851f019e18b41ee4015800600b473c8001036600e40054011802220cc00586770e66014c001802d1cf200040d9803f103e00940108047060a0c5c09f8015003e11fc23e8f3d0dee07dc07886ba802b046431b802d003a000c00a8121098a) (ReplayFast.packedGroup 1 0x1a000c0008013000a000400480030ca2131c0378043000e002c398831b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok486114 : (runProg 6 (evenMask 217) (s486114,get4 s486114 0) p486114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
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
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h11 h21 h35 h40 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u104 := (R Z5884 u40 40)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s486114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3169,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u76 76),(R Z4066 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1602,Z5191,Z1602,Z1602⟩,⟨(R u49 Z2495 49),Z5872,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z267,Z3275,Z267,Z267⟩,⟨(R u21 Z1145 21),Z4753,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R Z1868 u99 99),Z5371,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2719 113)⟩,⟨⟨Z387,Z3420,Z387,Z387⟩,⟨(R u75 Z1370 75),(R Z4922 u76 76),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5540,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2845⟩,⟨⟨Z711,Z3729,Z711,Z711⟩,⟨Z1533,Z5062,Z1533,Z1533⟩,⟨(R u109 Z2319 109),Z5729,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),Z4328,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1645,Z5231,Z1645,Z1645⟩,(R u113 Z2518 113)⟩,⟨⟨Z292,Z3293,Z292,Z292⟩,⟨(R u20 Z1201 20),Z4801,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1960,Z5428,Z1960,Z1960⟩,Z2759⟩,⟨⟨(R u65 Z452 65),Z3515,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),(R Z4961 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,(R u104 Z2880 104)⟩,⟨⟨Z752,Z3773,Z752,Z752⟩,⟨Z1549,Z5091,Z1549,Z1549⟩,⟨(R u109 Z2358 109),Z5756,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3035⟩⟩,⟨⟨⟨Z88,Z3238,Z88,Z88⟩,⟨(R u84 Z1019 84),Z4510,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5289,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2558 113)⟩,⟨⟨Z322,Z3317,Z322,Z322⟩,⟨(R Z1256 u17 17),Z4848,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u104 Z2007 104),Z5453,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2787⟩,⟨⟨(R u75 Z555 75),Z3601,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1476,(R Z5004 u76 76),Z1476,Z1476⟩,⟨Z2251,Z5646,Z2251,Z2251⟩,(R u113 Z2930 113)⟩,⟨⟨Z781,Z3826,Z781,Z781⟩,⟨Z1568,Z5138,Z1568,Z1568⟩,⟨(R u109 Z2410 109),Z5802,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3078⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3259,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1116,Z4612,Z1116,Z1116⟩,⟨(R u35 Z1774 35),Z5339,(R u35 Z1774 35),(R u35 Z1774 35)⟩,(R u84 Z2661 84)⟩,⟨⟨Z348,Z3378,Z348,Z348⟩,⟨(R u10 Z1307 10),Z4893,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u104 Z2068 104),Z5485,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2823⟩,⟨⟨(R u109 Z654 109),Z3639,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1509,(R Z5032 u76 76),Z1509,Z1509⟩,⟨Z2274,Z5698,Z2274,Z2274⟩,Z2983⟩,⟨⟨Z798,Z3860,Z798,Z798⟩,⟨Z1585,Z5166,Z1585,Z1585⟩,⟨(R Z2461 u40 40),Z5829,(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3185,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4092 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5197,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z5879,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z271,Z3279,Z271,Z271⟩,⟨Z1165,Z4762,Z1165,Z1165⟩,⟨(R u109 Z1912 109),Z5395,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2742⟩,⟨⟨Z393,Z3439,Z393,Z393⟩,⟨(R u75 Z1377 75),(R Z4927 u76 76),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u106 Z2165 106),Z5548,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R Z2864 u40 40)⟩,⟨⟨(R Z718 u74 74),Z3741,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1537,Z5072,Z1537,Z1537⟩,⟨(R u109 Z2323 109),Z5741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3021⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3207,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),Z4402,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1652,Z5255,Z1652,Z1652⟩,(R u49 Z2527 49)⟩,⟨⟨Z296,Z3298,Z296,Z296⟩,⟨(R u84 Z1215 84),Z4809,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z1965 104),Z5435,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2773⟩,⟨⟨(R u10 Z471 10),Z3522,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u84 Z1431 84),(R Z4971 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u75 Z2219 75),Z5583,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u104 Z2886 104)⟩,⟨⟨Z758,Z3811,Z758,Z758⟩,⟨Z1553,Z5100,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5766,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3243,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1027 21),Z4540,(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5309,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z326,Z3321,Z326,Z326⟩,⟨Z1267,Z4857,Z1267,Z1267⟩,⟨(R Z2029 u99 99),Z5459,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2803⟩,⟨⟨(R (R u75 Z559 75) u76 76),Z3606,(R (R u75 Z559 75) u76 76),(R (R u75 Z559 75) u76 76)⟩,⟨Z1485,(R Z5011 u76 76),Z1485,Z1485⟩,⟨Z2261,Z5659,Z2261,Z2261⟩,(R u113 Z2939 113)⟩,⟨⟨Z785,Z3843,Z785,Z785⟩,⟨Z1573,Z5147,Z1573,Z1573⟩,⟨(R u109 Z2420 109),Z5807,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3082⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3263,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1120,Z4706,Z1120,Z1120⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5358,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u84 Z2670 84)⟩,⟨⟨Z352,Z3385,Z352,Z352⟩,⟨Z1321,Z4899,Z1321,Z1321⟩,⟨(R u104 Z2072 104),Z5501,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2830⟩,⟨⟨(R u109 Z664 109),Z3645,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,(R Z5045 u76 76),Z1521,Z1521⟩,⟨(R u106 Z2282 106),Z5703,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z2987⟩,⟨⟨Z802,Z3880,Z802,Z802⟩,⟨Z1589,Z5170,Z1589,Z1589⟩,⟨(R u104 Z2470 104),Z5836,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3193,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z923 84),(R Z4118 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1621,Z5210,Z1621,Z1621⟩,⟨(R u113 Z2510 113),Z5885,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z284,Z3283,Z284,Z284⟩,⟨Z1175,Z4773,Z1175,Z1175⟩,⟨Z1942,Z5410,Z1942,Z1942⟩,Z2749⟩,⟨⟨(R u104 Z399 104),Z3470,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u75 Z1381 75),(R Z4935 u76 76),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u106 Z2176 106),Z5562,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2868⟩,⟨⟨(R Z722 u74 74),Z3761,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1541,Z5078,Z1541,Z1541⟩,⟨(R u109 Z2327 109),Z5745,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3025⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1011 84),Z4470,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1656,Z5266,Z1656,Z1656⟩,(R u113 Z2549 113)⟩,⟨⟨Z300,Z3307,Z300,Z300⟩,⟨(R u84 Z1225 84),Z4816,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1970,Z5442,Z1970,Z1970⟩,Z2779⟩,⟨⟨(R (R u10 Z481 10) u42 42),Z3555,(R (R u10 Z481 10) u42 42),(R (R u10 Z481 10) u42 42)⟩,⟨Z1447,(R Z4979 u76 76),Z1447,Z1447⟩,⟨(R u75 Z2231 75),Z5587,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u49 Z2902 49)⟩,⟨⟨Z764,Z3817,Z764,Z764⟩,⟨Z1557,Z5111,Z1557,Z1557⟩,⟨(R u45 Z2383 45),Z5780,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3050⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3248,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4552,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u106 Z1752 106),Z5316,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2612 113)⟩,⟨⟨Z335,Z3325,Z335,Z335⟩,⟨Z1285,Z4867,Z1285,Z1285⟩,⟨(R u104 Z2060 104),Z5463,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2811⟩,⟨⟨(R (R u75 Z563 75) u76 76),Z3611,(R (R u75 Z563 75) u76 76),(R (R u75 Z563 75) u76 76)⟩,⟨(R Z1497 u85 85),(R Z5018 u76 76),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2265 u42 42),Z5669,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R Z2967 u42 42)⟩,⟨⟨Z789,Z3849,Z789,Z789⟩,⟨Z1577,Z5155,Z1577,Z1577⟩,⟨(R u109 Z2424 109),Z5811,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3267,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1124 u85 85),Z4720,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,Z2681⟩,⟨⟨(R Z377 u40 40),Z3392,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1335 u74 74),(R Z4910 u76 76),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u104 Z2076 104),Z5505,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2834⟩,⟨⟨(R u10 Z682 10),Z3654,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1525,(R Z5050 u76 76),Z1525,Z1525⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u106 Z2992 106)⟩,⟨⟨Z812,Z3888,Z812,Z812⟩,⟨Z1594,Z5183,Z1594,Z1594⟩,⟨(R u104 Z2478 104),Z5863,(R u104 Z2478 104),(R u104 Z2478 104)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3198,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4270,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1636,Z5219,Z1636,Z1636⟩,⟨(R u113 Z2514 113),Z5889,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z288,Z3288,Z288,Z288⟩,⟨(R Z1179 u85 85),Z4782,(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨(R u104 Z1953 104),Z5414,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2755⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3475,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1385,(R Z4951 u76 76),Z1385,Z1385⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5573,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u104 Z2874 104)⟩,⟨⟨Z748,Z3765,Z748,Z748⟩,⟨Z1545,Z5085,Z1545,Z1545⟩,⟨(R u45 Z2332 45),Z5749,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3030⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),Z4500,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113)⟩,⟨⟨Z309,Z3313,Z309,Z309⟩,⟨Z1235,Z4823,Z1235,Z1235⟩,⟨(R u35 Z1994 35),Z5449,(R u35 Z1994 35),(R u35 Z1994 35)⟩,Z2783⟩,⟨⟨(R (R u10 Z485 10) u42 42),Z3561,(R (R u10 Z485 10) u42 42),(R (R u10 Z485 10) u42 42)⟩,⟨(R u21 Z1458 21),(R Z4992 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2247,Z5606,Z2247,Z2247⟩,(R u113 Z2921 113)⟩,⟨⟨Z774,Z3822,Z774,Z774⟩,⟨Z1562,Z5134,Z1562,Z1562⟩,⟨(R u45 Z2393 45),Z5787,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3055⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3255,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u21 Z1084 21),Z4580,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u35 Z1770 35),Z5325,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u20 Z2641 20)⟩,⟨⟨Z342,Z3372,Z342,Z342⟩,⟨(R u10 Z1294 10),Z4879,(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u104 Z2064 104),Z5475,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2817⟩,⟨⟨(R Z590 u11 11),Z3632,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1501,(R Z5025 u76 76),Z1501,Z1501⟩,⟨(R u106 Z2269 106),Z5677,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z2971 u42 42)⟩,⟨⟨Z793,Z3854,Z793,Z793⟩,⟨Z1581,Z5161,Z1581,Z1581⟩,⟨(R Z2456 u40 40),Z5815,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3091⟩⟩,⟨⟨⟨Z260,Z3271,Z260,Z260⟩,⟨Z1128,(R Z4745 u76 76),Z1128,Z1128⟩,⟨(R u104 Z1856 104),Z5367,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z382,Z3413,Z382,Z382⟩,⟨Z1342,(R Z4916 u76 76),Z1342,Z1342⟩,⟨(R u104 Z2080 104),Z5527,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2838⟩,⟨⟨(R u10 Z689 10),Z3716,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1529,(R Z5054 u76 76),Z1529,Z1529⟩,⟨(R u109 Z2315 109),Z5724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3002⟩,⟨⟨(R Z824 u76 76),Z4034,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1598,Z5187,Z1598,Z1598⟩,⟨Z2484,Z5868,Z2484,Z2484⟩,(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3171,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z829 u76 76),(R Z4074 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1603,Z5192,Z1603,Z1603⟩,⟨(R u49 Z2496 49),Z5873,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z268,Z3276,Z268,Z268⟩,⟨Z1149,Z4757,Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z5372,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2731 u85 85)⟩,⟨⟨(R u104 Z388 104),Z3432,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1371,(R Z4923 u76 76),Z1371,Z1371⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5541,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2849⟩,⟨⟨Z712,Z3730,Z712,Z712⟩,⟨Z1534,Z5063,Z1534,Z1534⟩,⟨(R u109 Z2320 109),Z5730,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1002 20),Z4354,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1646,Z5232,Z1646,Z1646⟩,(R u113 Z2519 113)⟩,⟨⟨Z293,Z3295,Z293,Z293⟩,⟨(R u84 Z1209 84),Z4802,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z1962 104),Z5429,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2760⟩,⟨⟨(R u10 Z460 10),Z3517,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u84 Z1422 84),(R Z4962 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u35 Z2197 35),Z5580,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2881⟩,⟨⟨(R u75 Z755 75),Z3774,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1550,Z5094,Z1550,Z1550⟩,⟨(R u109 Z2359 109),Z5760,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3239,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u84 Z1020 84),Z4520,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1734 u33 33) u42 42),Z5303,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,Z2574⟩,⟨⟨Z323,Z3318,Z323,Z323⟩,⟨(R Z1259 u17 17),Z4854,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u104 Z2011 104),Z5455,(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2789⟩,⟨⟨(R u75 Z556 75),Z3602,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1477,(R Z5007 u76 76),Z1477,Z1477⟩,⟨Z2252,Z5649,Z2252,Z2252⟩,(R u113 Z2933 113)⟩,⟨⟨Z782,Z3829,Z782,Z782⟩,⟨Z1569,Z5140,Z1569,Z1569⟩,⟨(R u109 Z2411 109),Z5803,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3079⟩⟩,⟨⟨⟨Z194,Z3260,Z194,Z194⟩,⟨Z1117,Z4646,Z1117,Z1117⟩,⟨(R u35 Z1782 35),Z5341,(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R u84 Z2663 84)⟩,⟨⟨Z349,Z3380,Z349,Z349⟩,⟨Z1315,Z4894,Z1315,Z1315⟩,⟨(R u104 Z2069 104),Z5487,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2827⟩,⟨⟨(R u109 Z657 109),Z3641,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1512,(R Z5033 u76 76),Z1512,Z1512⟩,⟨Z2276,Z5699,Z2276,Z2276⟩,(R u106 Z2984 106)⟩,⟨⟨Z799,Z3861,Z799,Z799⟩,⟨Z1586,Z5167,Z1586,Z1586⟩,⟨(R u104 Z2466 104),Z5832,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3186,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z908 u17 17),(R Z4098 u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1609,Z5203,Z1609,Z1609⟩,⟨(R u113 Z2507 113),Z5880,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z272,Z3280,Z272,Z272⟩,⟨Z1172,Z4764,Z1172,Z1172⟩,⟨Z1920,Z5396,Z1920,Z1920⟩,Z2745⟩,⟨⟨(R u104 Z394 104),Z3460,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1378,(R Z4929 u76 76),Z1378,Z1378⟩,⟨(R u106 Z2170 106),Z5555,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R Z2865 u40 40)⟩,⟨⟨(R Z719 u74 74),Z3756,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1538,Z5073,Z1538,Z1538⟩,⟨(R u109 Z2324 109),Z5742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3022⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),Z4406,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1653,Z5258,Z1653,Z1653⟩,(R u49 Z2528 49)⟩,⟨⟨Z297,Z3300,Z297,Z297⟩,⟨(R u84 Z1219 84),Z4810,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z1966 104),Z5438,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2775⟩,⟨⟨(R u10 Z473 10),Z3524,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u84 Z1435 84),(R Z4974 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2221,Z5584,Z2221,Z2221⟩,Z2888⟩,⟨⟨Z759,Z3813,Z759,Z759⟩,⟨Z1554,Z5101,Z1554,Z1554⟩,⟨(R u109 Z2363 109),Z5767,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3244,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u21 Z1032 21),Z4546,(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨(R u106 Z1749 106),Z5311,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z329,Z3322,Z329,Z329⟩,⟨Z1280,Z4858,Z1280,Z1280⟩,⟨(R u104 Z2057 104),Z5460,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2808⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z3608,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,⟨Z1486,(R Z5013 u76 76),Z1486,Z1486⟩,⟨Z2262,Z5661,Z2262,Z2262⟩,Z2942⟩,⟨⟨Z786,Z3845,Z786,Z786⟩,⟨Z1574,Z5149,Z1574,Z1574⟩,⟨(R u109 Z2421 109),Z5808,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3083⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3264,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,Z4708,Z1121,Z1121⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5359,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u84 Z2673 84)⟩,⟨⟨Z353,Z3386,Z353,Z353⟩,⟨Z1323,Z4900,Z1323,Z1323⟩,⟨(R u104 Z2073 104),Z5502,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2831⟩,⟨⟨Z665,Z3647,Z665,Z665⟩,⟨Z1522,(R Z5046 u76 76),Z1522,Z1522⟩,⟨Z2285,Z5704,Z2285,Z2285⟩,(R u106 Z2988 106)⟩,⟨⟨Z803,Z3881,Z803,Z803⟩,⟨Z1590,Z5171,Z1590,Z1590⟩,⟨(R u104 Z2472 104),Z5857,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z924 84),Z4146,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1622,Z5211,Z1622,Z1622⟩,⟨(R u113 Z2511 113),Z5886,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3284,Z285,Z285⟩,⟨(R Z1176 u85 85),Z4775,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1943,Z5411,Z1943,Z1943⟩,Z2750⟩,⟨⟨Z400,Z3471,Z400,Z400⟩,⟨Z1382,(R Z4941 u76 76),Z1382,Z1382⟩,⟨(R u106 Z2179 106),Z5563,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u104 Z2869 104)⟩,⟨⟨(R Z723 u74 74),Z3762,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1542,Z5080,Z1542,Z1542⟩,⟨(R u109 Z2328 109),Z5746,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3026⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3216,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u84 Z1012 84),Z4472,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1657,Z5267,Z1657,Z1657⟩,(R u113 Z2550 113)⟩,⟨⟨Z304,Z3310,Z304,Z304⟩,⟨(R u84 Z1226 84),Z4818,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1975,Z5443,Z1975,Z1975⟩,Z2780⟩,⟨⟨(R (R u10 Z482 10) u42 42),Z3557,(R (R u10 Z482 10) u42 42),(R (R u10 Z482 10) u42 42)⟩,⟨Z1448,(R Z4983 u76 76),Z1448,Z1448⟩,⟨(R u75 Z2234 75),Z5602,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u75 Z767 75),Z3818,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1559,Z5113,Z1559,Z1559⟩,⟨(R u45 Z2384 45),Z5781,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3250,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4574,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u106 Z1753 106),Z5318,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2614 113)⟩,⟨⟨Z336,Z3326,Z336,Z336⟩,⟨Z1286,Z4872,Z1286,Z1286⟩,⟨(R u104 Z2061 104),Z5469,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2812⟩,⟨⟨(R u75 Z564 75),Z3612,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R Z1498 u85 85),(R Z5019 u76 76),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2266 u42 42),Z5671,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z2968⟩,⟨⟨Z790,Z3850,Z790,Z790⟩,⟨Z1578,Z5156,Z1578,Z1578⟩,⟨Z2433,Z5812,Z2433,Z2433⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3268,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1125 u85 85),Z4726,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u35 Z1820 35),Z5363,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z378 u40 40),Z3394,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1338 u74 74),(R Z4912 u76 76),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u104 Z2077 104),Z5506,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2835⟩,⟨⟨(R u10 Z683 10),Z3677,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1526,(R Z5051 u76 76),Z1526,Z1526⟩,⟨(R u45 Z2312 45),Z5714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2994⟩,⟨⟨Z813,Z3889,Z813,Z813⟩,⟨Z1595,Z5184,Z1595,Z1595⟩,⟨(R u104 Z2479 104),Z5864,(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3199,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4272,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1638,Z5220,Z1638,Z1638⟩,⟨(R u113 Z2515 113),Z5890,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3290,Z289,Z289⟩,⟨Z1180,Z4784,Z1180,Z1180⟩,⟨(R u104 Z1954 104),Z5415,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2756⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3488,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u75 Z1386 75),(R Z4954 u76 76),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5574,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,Z2875⟩,⟨⟨(R Z749 u11 11),Z3767,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1546,Z5086,Z1546,Z1546⟩,⟨(R u45 Z2333 45),Z5750,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3229,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),Z4502,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5282,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113)⟩,⟨⟨Z310,Z3314,Z310,Z310⟩,⟨Z1236,Z4834,Z1236,Z1236⟩,⟨(R u35 Z1996 35),Z5450,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2784⟩,⟨⟨(R u75 Z550 75),Z3572,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u21 Z1464 21),(R Z4998 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2248,Z5607,Z2248,Z2248⟩,(R u113 Z2924 113)⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,⟨Z1563,Z5135,Z1563,Z1563⟩,⟨(R u45 Z2396 45),Z5790,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3058⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3256,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u21 Z1085 21),Z4584,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u35 Z1771 35),Z5326,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u20 Z2646 20)⟩,⟨⟨Z343,Z3373,Z343,Z343⟩,⟨Z1295,Z4880,Z1295,Z1295⟩,⟨(R u104 Z2065 104),Z5480,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2818⟩,⟨⟨(R u45 Z634 45),Z3633,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,(R Z5026 u76 76),Z1503,Z1503⟩,⟨(R u106 Z2270 106),Z5679,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z2972 u42 42)⟩,⟨⟨Z794,Z3855,Z794,Z794⟩,⟨Z1582,Z5162,Z1582,Z1582⟩,⟨(R Z2457 u40 40),Z5816,(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3092⟩⟩,⟨⟨⟨Z261,Z3272,Z261,Z261⟩,⟨Z1129,(R Z4747 u76 76),Z1129,Z1129⟩,⟨(R u104 Z1857 104),Z5368,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u104 Z383 104),Z3415,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1352,(R Z4917 u76 76),Z1352,Z1352⟩,⟨(R u104 Z2081 104),Z5528,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2839⟩,⟨⟨Z699,Z3725,Z699,Z699⟩,⟨Z1530,(R Z5055 u76 76),Z1530,Z1530⟩,⟨(R u109 Z2316 109),Z5726,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3003⟩,⟨⟨(R Z825 u76 76),(R Z4050 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1599,Z5188,Z1599,Z1599⟩,⟨(R u49 Z2490 49),Z5869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3173,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4078 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,Z5193,Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z5874,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z269,Z3277,Z269,Z269⟩,⟨Z1163,Z4758,Z1163,Z1163⟩,⟨(R u109 Z1899 109),Z5389,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2734⟩,⟨⟨(R u104 Z389 104),Z3434,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u75 Z1373 75),(R Z4925 u76 76),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5543,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z2861 u40 40)⟩,⟨⟨Z713,Z3732,Z713,Z713⟩,⟨Z1535,Z5065,Z1535,Z1535⟩,⟨(R u109 Z2321 109),Z5731,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3205,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1004 20),Z4356,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1647,Z5247,Z1647,Z1647⟩,(R u113 Z2521 113)⟩,⟨⟨Z294,Z3296,Z294,Z294⟩,⟨(R u84 Z1213 84),Z4804,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z1963 104),Z5430,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2769⟩,⟨⟨(R u10 Z462 10),Z3519,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u84 Z1425 84),(R Z4964 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2212 u11 11),Z5581,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u104 Z2882 104)⟩,⟨⟨(R u75 Z756 75),Z3783,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1551,Z5097,Z1551,Z1551⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5762,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3241,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1022 84),Z4536,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1735 u33 33),Z5307,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2575⟩,⟨⟨Z324,Z3319,Z324,Z324⟩,⟨(R Z1260 u17 17),Z4855,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u104 Z2012 104),Z5456,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2795⟩,⟨⟨(R u75 Z557 75),Z3603,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1479,(R Z5008 u76 76),Z1479,Z1479⟩,⟨Z2259,Z5652,Z2259,Z2259⟩,(R u113 Z2934 113)⟩,⟨⟨Z783,Z3830,Z783,Z783⟩,⟨Z1570,Z5144,Z1570,Z1570⟩,⟨(R u109 Z2412 109),Z5805,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3261,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1118,Z4694,Z1118,Z1118⟩,⟨(R u35 Z1783 35),Z5351,(R u35 Z1783 35),(R u35 Z1783 35)⟩,(R u84 Z2667 84)⟩,⟨⟨Z350,Z3382,Z350,Z350⟩,⟨Z1318,Z4897,Z1318,Z1318⟩,⟨(R u104 Z2070 104),Z5499,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2828⟩,⟨⟨(R u109 Z660 109),Z3642,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,(R Z5034 u76 76),Z1518,Z1518⟩,⟨(R u106 Z2279 106),Z5701,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z2985⟩,⟨⟨Z800,Z3866,Z800,Z800⟩,⟨Z1587,Z5168,Z1587,Z1587⟩,⟨Z2467,Z5833,Z2467,Z2467⟩,Z3101⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3189,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z920 84),(R Z4102 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1610,Z5204,Z1610,Z1610⟩,⟨(R u113 Z2508 113),Z5881,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z273,Z3281,Z273,Z273⟩,⟨Z1173,Z4766,Z1173,Z1173⟩,⟨Z1924,Z5408,Z1924,Z1924⟩,Z2746⟩,⟨⟨(R u104 Z395 104),Z3467,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u75 Z1379 75),(R Z4933 u76 76),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u106 Z2173 106),Z5556,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z2866 u40 40)⟩,⟨⟨(R Z720 u74 74),Z3758,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1539,Z5075,Z1539,Z1539⟩,⟨(R u109 Z2325 109),Z5743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3023⟩⟩,⟨⟨⟨Z35,Z3209,Z35,Z35⟩,⟨(R u84 Z1009 84),Z4408,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1654,Z5263,Z1654,Z1654⟩,(R u49 Z2530 49)⟩,⟨⟨Z298,Z3301,Z298,Z298⟩,⟨(R u84 Z1220 84),Z4811,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1968,Z5439,Z1968,Z1968⟩,Z2777⟩,⟨⟨(R u10 Z476 10),Z3525,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u84 Z1438 84),(R Z4975 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u75 Z2222 75),Z5585,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z2893⟩,⟨⟨(R u75 Z761 75),Z3814,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1555,Z5102,Z1555,Z1555⟩,⟨(R u109 Z2364 109),Z5778,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3048⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3245,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4548,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1750,Z5314,Z1750,Z1750⟩,(R u113 Z2602 113)⟩,⟨⟨Z331,Z3323,Z331,Z331⟩,⟨Z1282,Z4864,Z1282,Z1282⟩,⟨(R u104 Z2058 104),Z5461,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2809⟩,⟨⟨(R (R u75 Z561 75) u76 76),Z3609,(R (R u75 Z561 75) u76 76),(R (R u75 Z561 75) u76 76)⟩,⟨(R Z1494 u85 85),(R Z5015 u76 76),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2263 u42 42),Z5662,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z2946⟩,⟨⟨Z787,Z3847,Z787,Z787⟩,⟨Z1575,Z5153,Z1575,Z1575⟩,⟨(R u109 Z2422 109),Z5809,(R u109 Z2422 109),(R u109 Z2422 109)⟩,Z3084⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3265,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,Z4710,Z1122,Z1122⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5360,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z355,Z3388,Z355,Z355⟩,⟨Z1327,Z4902,Z1327,Z1327⟩,⟨(R u104 Z2074 104),Z5503,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2832⟩,⟨⟨Z671,Z3649,Z671,Z671⟩,⟨Z1523,(R Z5047 u76 76),Z1523,Z1523⟩,⟨(R Z2293 u76 76),Z5706,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u106 Z2989 106)⟩,⟨⟨Z805,Z3885,Z805,Z805⟩,⟨Z1592,Z5181,Z1592,Z1592⟩,⟨(R u104 Z2475 104),Z5859,(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4266,Z934,Z934⟩,⟨Z1633,Z5217,Z1633,Z1633⟩,⟨(R u113 Z2512 113),Z5887,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3286,Z286,Z286⟩,⟨(R Z1177 u85 85),Z4780,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z1946 u40 40),Z5412,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2751⟩,⟨⟨Z406,Z3472,Z406,Z406⟩,⟨(R u75 Z1383 75),(R Z4944 u76 76),(R u75 Z1383 75),(R u75 Z1383 75)⟩,⟨(R u106 Z2183 106),Z5564,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z2870⟩,⟨⟨Z724,Z3763,Z724,Z724⟩,⟨Z1543,Z5082,Z1543,Z1543⟩,⟨Z2329,Z5747,Z2329,Z2329⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3218,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z4494,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1658,Z5273,Z1658,Z1658⟩,(R u113 Z2551 113)⟩,⟨⟨Z307,Z3311,Z307,Z307⟩,⟨(R u84 Z1227 84),Z4820,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1977,Z5444,Z1977,Z1977⟩,Z2781⟩,⟨⟨(R (R u10 Z483 10) u42 42),Z3559,(R (R u10 Z483 10) u42 42),(R (R u10 Z483 10) u42 42)⟩,⟨(R u21 Z1449 21),(R Z4986 u76 76),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2236 u99 99),Z5604,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u75 Z768 75),Z3820,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1560,Z5114,Z1560,Z1560⟩,⟨(R u45 Z2385 45),Z5783,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3252,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4576,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u106 Z1756 106),Z5319,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2616 113)⟩,⟨⟨Z340,Z3327,Z340,Z340⟩,⟨Z1287,Z4875,Z1287,Z1287⟩,⟨(R u104 Z2062 104),Z5472,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2813⟩,⟨⟨(R u10 Z578 10),Z3613,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨(R Z1499 u85 85),(R Z5020 u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2267,Z5674,Z2267,Z2267⟩,(R Z2969 u42 42)⟩,⟨⟨Z791,Z3852,Z791,Z791⟩,⟨Z1579,Z5157,Z1579,Z1579⟩,⟨Z2435,Z5813,Z2435,Z2435⟩,Z3089⟩⟩,⟨⟨⟨Z247,Z3269,Z247,Z247⟩,⟨(R Z1126 u85 85),(R Z4740 u76 76),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1844 u40 40),Z5364,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R Z379 u40 40),Z3395,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1340 u74 74),(R Z4913 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u104 Z2078 104),Z5507,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2836⟩,⟨⟨Z685,Z3680,Z685,Z685⟩,⟨Z1527,(R Z5052 u76 76),Z1527,Z1527⟩,⟨(R u109 Z2313 109),Z5715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2999⟩,⟨⟨Z818,Z3890,Z818,Z818⟩,⟨Z1596,Z5185,Z1596,Z1596⟩,⟨Z2480,Z5865,Z2480,Z2480⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3201,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z969 84),Z4322,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1641,Z5221,Z1641,Z1641⟩,(R u113 Z2516 113)⟩,⟨⟨Z290,Z3291,Z290,Z290⟩,⟨(R Z1181 u85 85),Z4788,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z1956,Z5416,Z1956,Z1956⟩,Z2757⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3508,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u75 Z1387 75),(R Z4955 u76 76),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5577,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u104 Z2876 104)⟩,⟨⟨(R Z750 u11 11),Z3769,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1547,Z5087,Z1547,Z1547⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5751,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z4504,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z5287,Z1712,Z1712⟩,(R u113 Z2556 113)⟩,⟨⟨Z320,Z3315,Z320,Z320⟩,⟨Z1239,Z4838,Z1239,Z1239⟩,⟨(R Z2001 u40 40),Z5451,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2785⟩,⟨⟨(R u75 Z551 75),Z3598,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u21 Z1465 21),(R Z4999 u76 76),(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨Z2249,Z5643,Z2249,Z2249⟩,(R u113 Z2927 113)⟩,⟨⟨Z778,Z3824,Z778,Z778⟩,⟨Z1564,Z5136,Z1564,Z1564⟩,⟨(R u45 Z2397 45),Z5792,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3064⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3257,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u21 Z1086 21),Z4588,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u35 Z1772 35),Z5327,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u20 Z2647 20)⟩,⟨⟨Z346,Z3375,Z346,Z346⟩,⟨(R u10 Z1296 10),Z4881,(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R u104 Z2066 104),Z5483,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2821⟩,⟨⟨(R u109 Z648 109),Z3635,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1505,(R Z5030 u76 76),Z1505,Z1505⟩,⟨(R u106 Z2271 106),Z5686,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u106 Z2978 106)⟩,⟨⟨Z795,Z3856,Z795,Z795⟩,⟨Z1583,Z5163,Z1583,Z1583⟩,⟨(R Z2459 u40 40),Z5825,(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3094⟩⟩,⟨⟨⟨Z262,Z3273,Z262,Z262⟩,⟨(R u21 Z1143 21),(R Z4748 u76 76),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u104 Z1861 104),Z5369,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z384,Z3417,Z384,Z384⟩,⟨Z1354,(R Z4919 u76 76),Z1354,Z1354⟩,⟨(R u104 Z2082 104),Z5529,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2840⟩,⟨⟨Z700,Z3726,Z700,Z700⟩,⟨Z1531,(R Z5056 u76 76),Z1531,Z1531⟩,⟨(R u109 Z2317 109),Z5727,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3005⟩,⟨⟨(R Z826 u76 76),(R Z4054 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1600,Z5189,Z1600,Z1600⟩,⟨(R u49 Z2491 49),Z5870,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3176,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4090 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1605,Z5195,Z1605,Z1605⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5877,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z270,Z3278,Z270,Z270⟩,⟨Z1164,Z4760,Z1164,Z1164⟩,⟨(R u109 Z1911 109),Z5393,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2737⟩,⟨⟨(R u104 Z392 104),Z3436,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1374,(R Z4926 u76 76),Z1374,Z1374⟩,⟨(R u106 Z2164 106),Z5547,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z2863 u40 40)⟩,⟨⟨Z717,Z3733,Z717,Z717⟩,⟨Z1536,Z5069,Z1536,Z1536⟩,⟨(R u109 Z2322 109),Z5739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z4374,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1648,Z5254,Z1648,Z1648⟩,Z2522⟩,⟨⟨Z295,Z3297,Z295,Z295⟩,⟨(R u84 Z1214 84),Z4808,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u104 Z1964 104),Z5432,(R u104 Z1964 104),(R u104 Z1964 104)⟩,Z2771⟩,⟨⟨(R u10 Z465 10),Z3521,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u84 Z1429 84),(R Z4965 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2218,Z5582,Z2218,Z2218⟩,(R u104 Z2883 104)⟩,⟨⟨(R u75 Z757 75),Z3810,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1552,Z5098,Z1552,Z1552⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5763,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3242,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u21 Z1025 21),Z4538,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R (R Z1736 u33 33) u42 42),Z5308,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2586 49)⟩,⟨⟨Z325,Z3320,Z325,Z325⟩,⟨(R Z1261 u17 17),Z4856,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u104 Z2013 104),Z5458,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2801⟩,⟨⟨(R u75 Z558 75),Z3604,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1480,(R Z5010 u76 76),Z1480,Z1480⟩,⟨Z2260,Z5658,Z2260,Z2260⟩,(R u113 Z2937 113)⟩,⟨⟨Z784,Z3842,Z784,Z784⟩,⟨Z1572,Z5146,Z1572,Z1572⟩,⟨(R u109 Z2419 109),Z5806,(R u109 Z2419 109),(R u109 Z2419 109)⟩,Z3081⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3262,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5352,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u84 Z2669 84)⟩,⟨⟨Z351,Z3384,Z351,Z351⟩,⟨Z1319,Z4898,Z1319,Z1319⟩,⟨(R u104 Z2071 104),Z5500,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2829⟩,⟨⟨(R u109 Z663 109),Z3644,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R Z5035 u76 76),Z1519,Z1519⟩,⟨(R u106 Z2280 106),Z5702,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u106 Z2986 106)⟩,⟨⟨Z801,Z3868,Z801,Z801⟩,⟨Z1588,Z5169,Z1588,Z1588⟩,⟨(R u104 Z2469 104),Z5834,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3191,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),(R Z4114 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1616,Z5206,Z1616,Z1616⟩,⟨(R u113 Z2509 113),Z5882,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3282,Z283,Z283⟩,⟨Z1174,Z4769,Z1174,Z1174⟩,⟨Z1931,Z5409,Z1931,Z1931⟩,Z2748⟩,⟨⟨(R u104 Z397 104),Z3469,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1380,(R Z4934 u76 76),Z1380,Z1380⟩,⟨(R u106 Z2174 106),Z5561,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z2867⟩,⟨⟨Z721,Z3760,Z721,Z721⟩,⟨Z1540,Z5077,Z1540,Z1540⟩,⟨(R u109 Z2326 109),Z5744,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3024⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3210,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u84 Z1010 84),Z4428,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1655,Z5264,Z1655,Z1655⟩,Z2548⟩,⟨⟨Z299,Z3302,Z299,Z299⟩,⟨(R u84 Z1221 84),Z4812,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1969,Z5441,Z1969,Z1969⟩,Z2778⟩,⟨⟨(R u10 Z480 10),Z3553,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1443 u76 76),(R Z4976 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u75 Z2225 75),Z5586,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u75 Z762 75),Z3816,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1556,Z5109,Z1556,Z1556⟩,⟨(R u109 Z2365 109),Z5779,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3049⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4550,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1751,Z5315,Z1751,Z1751⟩,(R u113 Z2603 113)⟩,⟨⟨Z334,Z3324,Z334,Z334⟩,⟨Z1283,Z4866,Z1283,Z1283⟩,⟨(R u104 Z2059 104),Z5462,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2810⟩,⟨⟨(R (R u75 Z562 75) u76 76),Z3610,(R (R u75 Z562 75) u76 76),(R (R u75 Z562 75) u76 76)⟩,⟨(R Z1495 u85 85),(R Z5016 u76 76),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2264 u42 42),Z5668,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z2950⟩,⟨⟨Z788,Z3848,Z788,Z788⟩,⟨Z1576,Z5154,Z1576,Z1576⟩,⟨(R u109 Z2423 109),Z5810,(R u109 Z2423 109),(R u109 Z2423 109)⟩,Z3085⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3266,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1123 u85 85),Z4718,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5361,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2675⟩,⟨⟨(R Z375 u40 40),Z3390,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1332,(R Z4905 u76 76),Z1332,Z1332⟩,⟨(R u104 Z2075 104),Z5504,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2833⟩,⟨⟨(R u10 Z676 10),Z3651,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1524,(R Z5049 u76 76),Z1524,Z1524⟩,⟨(R u45 Z2297 45),Z5707,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u106 Z2991 106)⟩,⟨⟨Z807,Z3887,Z807,Z807⟩,⟨Z1593,Z5182,Z1593,Z1593⟩,⟨(R u104 Z2476 104),Z5861,(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3197,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),Z4268,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1635,Z5218,Z1635,Z1635⟩,⟨(R u113 Z2513 113),Z5888,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z3287,Z287,Z287⟩,⟨(R Z1178 u85 85),Z4781,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨(R u104 Z1951 104),Z5413,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2754⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3473,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u75 Z1384 75),(R Z4949 u76 76),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5572,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u104 Z2872 104)⟩,⟨⟨Z732,Z3764,Z732,Z732⟩,⟨Z1544,Z5083,Z1544,Z1544⟩,⟨(R u45 Z2331 45),Z5748,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3219,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1014 84),Z4498,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5274,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113)⟩,⟨⟨Z308,Z3312,Z308,Z308⟩,⟨Z1232,Z4822,Z1232,Z1232⟩,⟨(R u35 Z1989 35),Z5446,(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z2782⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z3560,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨(R u21 Z1452 21),(R Z4991 u76 76),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2242,Z5605,Z2242,Z2242⟩,(R u49 Z2913 49)⟩,⟨⟨(R u75 Z769 75),Z3821,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1561,Z5127,Z1561,Z1561⟩,⟨(R u45 Z2386 45),Z5785,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3053⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3254,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1076,Z4578,Z1076,Z1076⟩,⟨Z1761,Z5322,Z1761,Z1761⟩,(R Z2626 u99 99)⟩,⟨⟨Z341,Z3328,Z341,Z341⟩,⟨Z1288,Z4877,Z1288,Z1288⟩,⟨(R u104 Z2063 104),Z5473,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2815⟩,⟨⟨(R u10 Z581 10),Z3620,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨Z1500,(R Z5024 u76 76),Z1500,Z1500⟩,⟨(R Z2268 u42 42),Z5676,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R Z2970 u42 42)⟩,⟨⟨Z792,Z3853,Z792,Z792⟩,⟨Z1580,Z5160,Z1580,Z1580⟩,⟨Z2454,Z5814,Z2454,Z2454⟩,Z3090⟩⟩,⟨⟨⟨Z258,Z3270,Z258,Z258⟩,⟨(R Z1127 u85 85),(R Z4743 u76 76),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u104 Z1855 104),Z5365,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨Z381,Z3412,Z381,Z381⟩,⟨Z1341,(R Z4915 u76 76),Z1341,Z1341⟩,⟨(R u104 Z2079 104),Z5508,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2837⟩,⟨⟨(R u10 Z688 10),Z3706,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1528,(R Z5053 u76 76),Z1528,Z1528⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3000⟩,⟨⟨Z819,(R Z3974 u76 76),Z819,Z819⟩,⟨Z1597,Z5186,Z1597,Z1597⟩,⟨(R u104 Z2481 104),Z5867,(R u104 Z2481 104),(R u104 Z2481 104)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4326,Z988,Z988⟩,⟨Z1642,Z5224,Z1642,Z1642⟩,(R u113 Z2517 113)⟩,⟨⟨Z291,Z3292,Z291,Z291⟩,⟨(R u20 Z1188 20),Z4795,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1957,Z5419,Z1957,Z1957⟩,Z2758⟩,⟨⟨(R u65 Z449 65),Z3510,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),(R Z4958 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5578,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u104 Z2878 104)⟩,⟨⟨(R u75 Z751 75),Z3771,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1548,Z5090,Z1548,Z1548⟩,⟨(R u109 Z2357 109),Z5752,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3033⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3236,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1018 84),Z4506,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1724,Z5288,Z1724,Z1724⟩,(R u113 Z2557 113)⟩,⟨⟨Z321,Z3316,Z321,Z321⟩,⟨Z1242,Z4845,Z1242,Z1242⟩,⟨(R u104 Z2006 104),Z5452,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2786⟩,⟨⟨(R u75 Z554 75),Z3599,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨Z1474,(R Z5002 u76 76),Z1474,Z1474⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,(R u113 Z2928 113)⟩,⟨⟨Z779,Z3825,Z779,Z779⟩,⟨Z1565,Z5137,Z1565,Z1565⟩,⟨(R u109 Z2409 109),Z5794,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3077⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3258,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1096,Z4610,Z1096,Z1096⟩,⟨(R u35 Z1773 35),Z5329,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u20 Z2648 20)⟩,⟨⟨Z347,Z3376,Z347,Z347⟩,⟨(R u10 Z1298 10),Z4892,(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R u104 Z2067 104),Z5484,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2822⟩,⟨⟨(R u109 Z651 109),Z3637,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1508,(R Z5031 u76 76),Z1508,Z1508⟩,⟨Z2273,Z5694,Z2273,Z2273⟩,Z2979⟩,⟨⟨Z796,Z3857,Z796,Z796⟩,⟨Z1584,Z5164,Z1584,Z1584⟩,⟨(R Z2460 u40 40),Z5828,(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3097⟩⟩,⟨⟨⟨Z263,Z3274,Z263,Z263⟩,⟨(R u21 Z1144 21),Z4752,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u104 Z1862 104),Z5370,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u104 Z386 104),Z3418,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1365 u11 11),(R Z4920 u76 76),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R (R Z2107 u33 33) u42 42),Z5539,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z2842⟩,⟨⟨Z705,Z3727,Z705,Z705⟩,⟨Z1532,Z5058,Z1532,Z1532⟩,⟨(R u109 Z2318 109),Z5728,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3006⟩,⟨⟨Z827,(R Z4062 u76 76),Z827,Z827⟩,⟨Z1601,Z5190,Z1601,Z1601⟩,⟨(R u49 Z2492 49),Z5871,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486114 ok486114)
