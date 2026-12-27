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
private def s529911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 90117) (lf 90117)) (node (lf 130303739076749) (lf 1135020364117164056) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 9372081028500401651824) (lf 15638143177) (lf 15638143177)) (lf 110016824881924623227781164)) (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996995749) (lf 8264916051025648255006) (lf 103915996995749) (lf 103915996995749)) (lf 7718232147) (lf 7986913395)) (node (node (lf 152835740385304) (lf 3277185) (lf 152835740385304) (lf 152835740385304)) (node (lf 95509714830349899516968988) (lf 8264961095818015064110) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056415) (lf 113643749955258445950943320)) (node (node (lf 53330676293661) (lf 9298086833846011674640) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866543) (lf 9372080996614564446262) (lf 140200551866543) (lf 140200551866543)) (lf 1876131) (lf 141304358953199))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 9371657643955939688476) (lf 131404458746023) (lf 131404458746023)) (lf 15906480325) (lf 69826572574799)) (node (node (lf 9961593105863934074890) (lf 3473761) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135802505339063) (lf 7379562407478526738462) (lf 135802505339063) (lf 135802505339063)) (lf 134155184259268) (lf 13724936103172250681396)) (node (node (lf 6862900449933387776138) (lf 1008913531800387648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472861) (lf 9371810776238875213870) (lf 139101174472861) (lf 139101174472861)) (lf 16980386013) (lf 9445854497302006923448)) (node (node (lf 1008911880453079196) (lf 1134992876326060056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421881) (lf 7896134310629814681664) (lf 106115691421881) (lf 106115691421881)) (lf 16443613413) (lf 9408965512754617893054))) (node (node (node (lf 13490069641) (lf 3244321) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 7600923335263932383260) (lf 11879686289) (lf 11879686289)) (lf 16040845519) (lf 140203773485231)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 34638710399027) (lf 7527055302971760164908) (lf 34638710399027) (lf 34638710399027)) (lf 53332287348761) (lf 69827109511255)) (node (node (lf 990895282651873420) (lf 7895909104260166680592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356146207) (lf 9298276001523035996206) (lf 35738356146207) (lf 35738356146207)) (lf 17114587351) (lf 68727329366077)) (node (node (lf 1515687) (lf 963864884028997656) (lf 1515687) (lf 1515687)) (node (lf 1614019) (lf 9371873840927309676616) (lf 1614019) (lf 1614019)) (lf 7584161893) (lf 70926889525313))) (node (node (node (lf 24740957921293) (lf 3277117) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 9298086840443081441308) (lf 102816619602099) (lf 102816619602099)) (lf 15101173961) (lf 13577380161132323242032)) (node (node (lf 11879587985) (lf 3162487) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 9150449846254446313516) (lf 1548349) (lf 1548349)) (lf 136904298930391) (lf 136905775440087)) (node (node (lf 8191210140627843104910) (lf 9297942718657935556624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608588390430) (lf 9298239976024551850036) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101304993) (lf 139104127525053)) (node (node (lf 3959808011) (lf 927847081589604376) (lf 3959808011) (lf 3959808011)) (node (lf 5839118409) (lf 9372062995410194464846) (lf 5839118409) (lf 5839118409)) (lf 15906726091) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1080987063388209176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893214411) (lf 1458226) (lf 13893214411) (lf 13893214411)) (lf 139104127590605)) (node (node (lf 7527046280383705464964) (lf 3424585) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 6862972508620426952734) (lf 134702859460773) (lf 134702859460773)) (lf 14430134419) (lf 16577896691)) (node (node (lf 152837888065566) (lf 878307490923020316) (lf 152837888065566) (lf 152837888065566)) (node (lf 139101174472891) (lf 8264979110216524578862) (lf 139101174472891) (lf 139101174472891)) (lf 1728667) (lf 136905775554793)) (node (node (lf 53330676293649) (lf 9298167898639304491024) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833759) (lf 9371810782835944980538) (lf 140200551833759) (lf 140200551833759)) (lf 1990891) (lf 140204578889967))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 1071961176731410598) (lf 7600833263271384809500) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15906480269) (lf 110621361578709332567834702)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 9298023791147809767454) (lf 135802505322663) (lf 135802505322663)) (lf 729175) (lf 16980549875)) (node (node (lf 33537319477261) (lf 1144021520621748288) (lf 33537319477261) (lf 33537319477261)) (node (lf 7084401006900703232156) (lf 8265069182209072152622) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1810589) (lf 16980599027)) (node (node (lf 1351843) (lf 819741997224149016) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 8855401031261475225664) (lf 141300197744801) (lf 141300197744801)) (lf 15369543845) (lf 70927023841377))) (node (node (node (lf 1812045835) (lf 3244331) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 7600959364060951412764) (lf 16174686353) (lf 16174686353)) (lf 131406606491791) (lf 131407143362735)) (node (node (lf 10035244966473436872712) (lf 3309935) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 105016045559987) (lf 9371729710346070769708) (lf 105016045559987) (lf 105016045559987)) (lf 66526963769369) (lf 69826975260727)) (node (node (lf 34636831121423) (lf 7526983229984559317008) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 8264979113515059462196) (lf 34638576148511) (lf 34638576148511)) (lf 17114587295) (lf 141304224768189)) (node (node (lf 1515685) (lf 927837185984806936) (lf 1515685) (lf 1515685)) (node (lf 55530505183301) (lf 9372026963314640552008) (lf 55530505183301) (lf 55530505183301)) (lf 16175145189) (lf 70926620958785))) (node (node (node (lf 80999653353768227677749252) (lf 3244351) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6863008549520194945170) (lf 9371909845535072895004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101173905) (lf 16175194349)) (node (node (lf 115460667555987) (lf 3277175) (lf 115460667555987) (lf 115460667555987)) (node (lf 68723570860085) (lf 8855364991469339918380) (lf 68723570860085) (lf 68723570860085)) (lf 16711885001) (lf 140204310323383)) (node (node (lf 18144022470673) (lf 8855256889685120040976) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (lf 17248821409) (lf 9445872513899808129212)) (node (node (lf 1342130966965354506) (lf 1116998268757737496) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 179227241070664) (lf 9150666042126304673878) (lf 179227241070664) (lf 179227241070664)) (lf 1941613) (lf 9482770506747171700960)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 4228243471) (lf 1135039055815114776) (lf 4228243471) (lf 4228243471)) (node (lf 1679437) (lf 1769560) (lf 1679437) (lf 1679437)) (lf 9298240007368016167116)) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 8855220868584682405918) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832836805) (lf 16577880243)) (node (node (lf 5972959257) (lf 837764099630121004) (lf 5972959257) (lf 5972959257)) (node (lf 103916399599773) (lf 9371783754641110941742) (lf 103916399599773) (lf 103916399599773)) (lf 9224371956932425629850) (lf 136905775456473)) (node (node (lf 87046201075363972919787536) (lf 9372062961325334003728) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751483038) (lf 9150593969139103825978) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8929278100447367282850) (lf 140204310388927))) (node (node (node (lf 882795696314450053) (lf 3162391) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1071961176664227982) (lf 6862972507520915324956) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8707854107422429315212) (lf 110621361578709332299202606)) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639513) (lf 8265060166213724373022) (lf 8120639513) (lf 8120639513)) (lf 135804653084887) (lf 16712114405)) (node (node (lf 103914386186381) (lf 1144037463741677664) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 9298122879135705120814) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510338127) (lf 17114816699)) (node (node (lf 12148056197) (lf 927828389891653656) (lf 12148056197) (lf 12148056197)) (node (lf 141300197728433) (lf 9298167925027583557696) (lf 141300197728433) (lf 141300197728433)) (lf 909415) (lf 70927023808577))) (node (node (node (lf 10403029131) (lf 3162419) (lf 10403029131) (lf 10403029131)) (node (lf 63225610018867) (lf 8265060165114212745244) (lf 63225610018867) (lf 63225610018867)) (lf 16174932173) (lf 8855513644349823500462)) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 8855274919476792344620) (lf 138001394393267) (lf 138001394393267)) (lf 12691900407449987498008) (lf 113038991888536552793096246)) (node (node (lf 105014166282383) (lf 7084324422609508073488) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638307647519) (lf 8265105214304626065460) (lf 34638307647519) (lf 34638307647519)) (lf 12986944728738600517664) (lf 141304224719085)) (node (node (lf 1450121) (lf 837768490630152216) (lf 1450121) (lf 1450121)) (node (lf 11953940561512800755716) (lf 9150593979034708475980) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16712016073) (lf 116061638510497148122693696))) (node (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16174882961) (lf 16175194289)) (node (node (lf 151734483877892) (lf 3449251) (lf 151734483877892) (lf 151734483877892)) (node (lf 68723839311925) (lf 9371954890327439704108) (lf 68723839311925) (lf 68723839311925)) (lf 104576584825608356753915930) (lf 9150697582724241866934)) (node (node (lf 53328528793625) (lf 9298023783451228373008) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117047) (lf 9150449851752004452406) (lf 140200686117047) (lf 140200686117047)) (lf 942181) (lf 70927023792191)) (node (node (lf 7315365933) (lf 963880277192015896) (lf 7315365933) (lf 7315365933)) (node (lf 5973286981) (lf 9372081014206750490710) (lf 5973286981) (lf 5973286981)) (lf 62129722466349) (lf 9482770504547611443392)))) (node (node (node (node (lf 1335435) (lf 3211535) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 1144052852273938456) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480331) (lf 2015350) (lf 15906480331) (lf 15906480331)) (lf 9298226494919463764140)) (node (node (lf 43433863553039) (lf 3342681) (lf 43433863553039) (lf 43433863553039)) (node (lf 7986405427) (lf 7084360459103108497438) (lf 7986405427) (lf 7986405427)) (lf 1098999269854691524) (lf 66528306159669)) (node (node (lf 10671579283) (lf 864786796906020910) (lf 10671579283) (lf 10671579283)) (node (lf 106115557138589) (lf 8265006131814288850990) (lf 106115557138589) (lf 106115557138589)) (lf 6510321693) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 918820090991050776) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356260897) (lf 9372080998813587701818) (lf 35738356260897) (lf 35738356260897)) (lf 7852564549) (lf 9445881521099734106302))) (node (node (node (lf 4899086345) (lf 3293463) (lf 4899086345) (lf 4899086345)) (node (lf 12953460911) (lf 9297942725255005323292) (lf 12953460911) (lf 12953460911)) (lf 7449731087) (lf 140203907735759)) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526453) (lf 9372026940224896368670) (lf 12953526453) (lf 12953526453)) (lf 135254830153943) (lf 16443547829)) (node (node (lf 121508719730829) (lf 927820693310210064) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738356244527) (lf 9298167915131978907694) (lf 35738356244527) (lf 35738356244527)) (lf 15101321423) (lf 68727732019261)) (node (node (lf 8486322024707295297670) (lf 1134993975837704216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545760) (lf 9372026958916594040896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16577847527) (lf 70926889590897))) (node (node (node (lf 1155085) (lf 3309875) (lf 1155085) (lf 1155085)) (node (lf 11289920815357227335731) (lf 7896134290838605381660) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 13893181585) (lf 1974385)) (node (node (lf 9731940489) (lf 3228021) (lf 9731940489) (lf 9731940489)) (node (lf 1126004373065261234) (lf 7600923344060025405484) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15101272279) (lf 136905775538391)) (node (node (lf 122608365592719) (lf 7527055287578597376016) (lf 122608365592719) (lf 122608365592719)) (node (lf 96111964126363120197550110) (lf 9150593965840568942644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101321433) (lf 141304224653501)) (node (node (lf 8560118009300832780424) (lf 1080963973643681816) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 112713432342661) (lf 9372062994310682837068) (lf 112713432342661) (lf 112713432342661)) (lf 893035) (lf 141304359002337))) (node (node (node (lf 112709673787525) (lf 3293509) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 9372080982320913285148) (lf 7852171315) (lf 7852171315)) (lf 1080977173958426768) (lf 17248952553)) (node (node (lf 3691241497) (lf 3383707) (lf 3691241497) (lf 3691241497)) (node (lf 95509714830349899919687724) (lf 9372062976718496792620) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 2056413) (lf 70926621139061)) (node (node (lf 35736342732825) (lf 9371864802941729341456) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309487) (lf 8855446061760190873654) (lf 105015911309487) (lf 105015911309487)) (lf 1594336947366314084) (lf 115457138711701987074490430)) (node (node (lf 130304812916909) (lf 1117004865827602456) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012101) (lf 9372063005305799114848) (lf 15638012101) (lf 15638012101)) (lf 110016824881924623630630956) (lf 3195139))))) (node (node (node (node (node (lf 17314168836) (lf 3285391) (lf 17314168836) (lf 17314168836)) (node (lf 130304812884109) (lf 1144027563506122776) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270217) (lf 1146892) (lf 14564270217) (lf 14564270217)) (lf 132507057873069)) (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460787) (lf 8855211861385427648542) (lf 134702859460787) (lf 134702859460787)) (lf 1761491) (lf 7852679219)) (node (node (lf 152837887868952) (lf 3309953) (lf 152837887868952) (lf 152837887868952)) (node (lf 106115557187765) (lf 9297978763947629002798) (lf 106115557187765) (lf 106115557187765)) (lf 1826971) (lf 113643749955258445145505848)) (node (node (lf 35736342700049) (lf 9298122862643030704144) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551866527) (lf 8265006138411358617658) (lf 140200551866527) (lf 140200551866527)) (lf 1925351) (lf 141304358953183))) (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (lf 13758931085) (lf 62129856700463)) (node (node (lf 9961593105864873607183) (lf 3490145) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 105015642841255) (lf 8265006123018195828766) (lf 105015642841255) (lf 105015642841255)) (lf 134155184308420) (lf 13724918087124272316468)) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 9371846805035894243374) (lf 103915996946589) (lf 103915996946589)) (lf 15101304989) (lf 9445854496202495295672)) (node (node (lf 8265006124671624773776) (lf 774706000279355416) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 8265069192104676802624) (lf 106115691421857) (lf 106115691421857)) (lf 15906676933) (lf 2105473))) (node (node (node (lf 900799099506311300) (lf 3293473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686381) (lf 8855301932278463594524) (lf 16174686381) (lf 16174686381)) (lf 14966972559) (lf 131407411798191)) (node (node (lf 18143082831885) (lf 3244399) (lf 18143082831885) (lf 18143082831885)) (node (lf 4228358203) (lf 7600842279266732589100) (lf 4228358203) (lf 4228358203)) (lf 48934106505241) (lf 69827109511223)) (node (node (lf 1302559) (lf 8855139796094808195088) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 9372062977818008420398) (lf 69823350956079) (lf 69823350956079)) (lf 14967038111) (lf 68726792364093)) (node (node (lf 1368201) (lf 1080958476085461016) (lf 1368201) (lf 1368201)) (node (lf 1663171) (lf 8855401035659521736776) (lf 1663171) (lf 1663171)) (lf 8121098345) (lf 70926889394241))) (node (node (node (lf 42333143965709) (lf 3326269) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 9371873816738053865500) (lf 100617462112403) (lf 100617462112403)) (lf 16174915785) (lf 13577380161132323209264)) (node (node (lf 6493974569610265067656) (lf 3211639) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35738222026781) (lf 9298023798844391161900) (lf 35738222026781) (lf 35738222026781)) (lf 136903762043081) (lf 136905775440055)) (node (node (lf 999903581619609742) (lf 9371729694952907980816) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 96114251522628260181950494) (lf 9372026952319524274228) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17248821465) (lf 9445872513900345131228)) (node (node (lf 1342104577880981514) (lf 963875879145439256) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 6912860233) (lf 8855446079352376918102) (lf 6912860233) (lf 6912860233)) (lf 16846282987) (lf 141304224751857)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025420) (lf 1117015860944044056) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15772278987) (lf 1540156) (lf 15772278987) (lf 15772278987)) (lf 139104127590573)) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846777897163571364) (lf 7084333437505344225310) (lf 846777897163571364) (lf 846777897163571364)) (lf 14564352197) (lf 16443662515)) (node (node (lf 270361) (lf 878307491057238046) (lf 270361) (lf 270361)) (node (lf 103916399665325) (lf 8855274920576303972398) (lf 103916399665325) (lf 103916399665325)) (lf 2056395) (lf 136905775554777)) (node (node (lf 87045020344130017658339344) (lf 9371954874934276915216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200551768223) (lf 9371864826031473524794) (lf 140200551768223) (lf 140200551768223)) (lf 1925315) (lf 140204578889919))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 1071953480082833550) (lf 8264916049926136627228) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 121509793800333) (lf 110621361578709332567834670)) (node (node (lf 113811198713999) (lf 3228003) (lf 113811198713999) (lf 113811198713999)) (node (lf 855785096552530086) (lf 9371810767442782191646) (lf 855785096552530086) (lf 855785096552530086)) (lf 7986683991) (lf 139104664576181)) (node (node (lf 4093878285) (lf 1080987066810892384) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697964) (lf 8855364992568851546158) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16980353229) (lf 16980599019)) (node (node (lf 1368227) (lf 864777994168942616) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 9371909865326282195008) (lf 106115557171361) (lf 106115557171361)) (lf 9003074085041038983332) (lf 70927023841345))) (node (node (node (lf 106507) (lf 3260715) (lf 106507) (lf 106507)) (node (lf 8855301943827497320592) (lf 8855337961075482624028) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1071978770998050958) (lf 140203773255855)) (node (node (lf 10035244966473436856328) (lf 3342703) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 105016045559963) (lf 7084360466799689891884) (lf 105016045559963) (lf 105016045559963)) (lf 66526426767385) (lf 113039213253971786519593046)) (node (node (lf 4228112399) (lf 8855148803294062952464) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 9150422829054728552500) (lf 34638576082975) (lf 34638576082975)) (lf 1843297) (lf 139105067245805)) (node (node (lf 1351817) (lf 1008901980485435416) (lf 1351817) (lf 1351817)) (node (lf 42336097181701) (lf 9372062992111659581512) (lf 42336097181701) (lf 42336097181701)) (lf 16712016101) (lf 70926084087873))) (node (node (node (lf 81000833945388945089052676) (lf 3277119) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061901273753084066) (lf 8855446047466539712540) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16174915729) (lf 132507192107185)) (node (node (lf 3557007385) (lf 3309943) (lf 3557007385) (lf 3557007385)) (node (lf 33539064438813) (lf 8855446056262632734764) (lf 33539064438813) (lf 33539064438813)) (lf 136904298930377) (lf 9372063017957968363734)) (node (node (lf 53328528793629) (lf 7084387473004291375120) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200686117051) (lf 9371783759039157452854) (lf 140200686117051) (lf 140200686117051)) (lf 9445746397716005191840) (lf 9445872510601273245884)) (node (node (lf 1342130966965370890) (lf 1135012667535654936) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 179227241136200) (lf 9298239994716249522262) (lf 179227241136200) (lf 179227241136200)) (lf 62129722712141) (lf 9482770506747171700928)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 1144046255204073496) (lf 7449600047) (lf 7449600047)) (node (lf 59928551661581) (lf 1933420) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167084)) (node (node (lf 43431850270731) (lf 3227993) (lf 43431850270731) (lf 43431850270731)) (node (lf 1499191) (lf 9150368773764572102686) (lf 1499191) (lf 1499191)) (lf 16443482329) (lf 16846315699)) (node (node (lf 10671595675) (lf 864785697394393132) (lf 10671595675) (lf 10671595675)) (node (lf 139100906021037) (lf 7527136368864564609070) (lf 139100906021037) (lf 139100906021037)) (lf 1810525) (lf 136905775325369)) (node (node (lf 87046201075363972785569808) (lf 810733698323546136) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9371810785588483047582) (lf 9298167921729048674362) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1876069) (lf 140204310257855))) (node (node (node (lf 9597689991) (lf 3211543) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 7084333436405832597532) (lf 3288719377) (lf 3288719377)) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 113811198828687) (lf 3178861) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 9371864810638310735902) (lf 12416639157) (lf 12416639157)) (lf 122060287959250) (lf 16712114357)) (node (node (lf 103914654638221) (lf 1144046257687216240) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 9371909855430677545006) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8523620447) (lf 16846250171)) (node (node (lf 8412526040113556504708) (lf 1008893184392282136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 9371954901322555981888) (lf 141300197728417) (lf 141300197728417)) (lf 974951) (lf 70927023743073))) (node (node (node (lf 13624254603) (lf 3195187) (lf 13624254603) (lf 13624254603)) (node (lf 63225878454323) (lf 9150503880653881835548) (lf 63225878454323) (lf 63225878454323)) (lf 13893214353) (lf 9372026984762365821102)) (node (node (lf 97317584773263) (lf 3424627) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015911276699) (lf 9297996777246626889772) (lf 105015911276699) (lf 105015911276699)) (lf 12691900403601495359512) (lf 113039213253971785714155574)) (node (node (lf 122606352326799) (lf 8855211853688846254096) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672815) (lf 8855401024664405458996) (lf 69823216672815) (lf 69823216672815)) (lf 12987084341976450695200) (lf 141304224719069)) (node (node (lf 1908913) (lf 918833285130780696) (lf 1908913) (lf 1908913)) (node (lf 1459221259681832964) (lf 9371954907919625748556) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 9150666052579048063176) (lf 116061638501487749844697152))) (node (node (node (lf 81000834017453136398098436) (lf 3195205) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1482805) (lf 9372026939125384740892) (lf 1482805) (lf 1482805)) (lf 16175079569) (lf 16175177961)) (node (node (lf 151736094523416) (lf 3187075) (lf 151736094523416) (lf 151736094523416)) (node (lf 35738221912093) (lf 9298239971626505338924) (lf 35738221912093) (lf 35738221912093)) (lf 1827037) (lf 9372063017957162926262)) (node (node (lf 35736342749201) (lf 9371810759746200797200) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115691307167) (lf 9298023804341949300790) (lf 106115691307167) (lf 106115691307167)) (lf 876647) (lf 70927023726655)) (node (node (lf 7315234829) (lf 1008916274136809496) (lf 7315234829) (lf 7315234829)) (node (lf 7047028805) (lf 9150666047623862812768) (lf 7047028805) (lf 7047028805)) (lf 68726792429645) (lf 9482761497348356702400)))) (node (node (node (node (lf 1597579) (lf 3244303) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 6420178592157042720796) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980237) (lf 2097280) (lf 13758980237) (lf 13758980237)) (lf 9298240007367613317292)) (node (node (lf 43433863667727) (lf 3440987) (lf 43433863667727) (lf 43433863667727)) (node (lf 7986470967) (lf 7896026205547059920926) (lf 7986470967) (lf 7986470967)) (lf 120960776290500) (lf 68727329415221)) (node (node (lf 12550660251) (lf 878307492130979886) (lf 12550660251) (lf 12550660251)) (node (lf 139101174472885) (lf 8855301942174068244526) (lf 139101174472885) (lf 139101174472885)) (lf 8389369885) (lf 9445854497302812360920)) (node (node (lf 123708011454621) (lf 927827290380009496) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583869) (lf 9150485886046581620800) (lf 70922862583869) (lf 70922862583869)) (lf 15906709733) (lf 9445881521099733975230))) (node (node (node (lf 4899151881) (lf 3326231) (lf 4899151881) (lf 4899151881)) (node (lf 11879702673) (lf 9371729701549977747484) (lf 11879702673) (lf 11879702673)) (lf 12322920488879339945998) (lf 140203907735727)) (node (node (lf 7600842271574581174410) (lf 3309933) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622837) (lf 9372062969021915398174) (lf 16711622837) (lf 16711622837)) (lf 135254830145746) (lf 9298276040563618513076)) (node (node (lf 990879889489084556) (lf 963849490866044944) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356244511) (lf 9371954891426951331886) (lf 35738356244511) (lf 35738356244511)) (lf 17114603743) (lf 70926889558125)) (node (node (lf 860209) (lf 1144001175226662936) (lf 860209) (lf 860209)) (node (lf 9445602264933595480224) (lf 9298276011418640646208) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040911015) (lf 70926889590881))) (node (node (node (lf 42332338626571) (lf 3178813) (lf 42332338626571) (lf 42332338626571)) (node (lf 1378164161762459699) (lf 8265069172313467502620) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 16175079631) (lf 70926084202605)) (node (node (lf 97317584773261) (lf 3277173) (lf 97317584773261) (lf 97317584773261)) (node (lf 1126004373065261210) (lf 7896071249239915102252) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14564384969) (lf 136905775538359)) (node (node (lf 855771900802187406) (lf 8264925050528321617936) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 96114251527134608856891438) (lf 9298167918430513791028) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 17248821471) (lf 139104664527069)) (node (node (lf 3959808045) (lf 1144014369366392856) (lf 3959808045) (lf 3959808045)) (node (lf 15369576645) (lf 9372081008709192351820) (lf 15369576645) (lf 15369576645)) (lf 909419) (lf 141304358969585))) (node (node (node (lf 112710479126669) (lf 3342661) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852236853) (lf 6420241643651337650206) (lf 7852236853) (lf 7852236853)) (lf 1080987069697327248) (lf 17248952497)) (node (node (lf 5838725145) (lf 3506559) (lf 5838725145) (lf 5838725145)) (node (lf 95509714830349899919687708) (lf 9297969756748374245422) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1810587) (lf 66528440393817)) (node (node (lf 53328528777241) (lf 7896134284241535614992) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 9371954895824997842998) (lf 105015911309471) (lf 105015911309471)) (lf 1892581) (lf 141304358985975)) (node (node (lf 130304007577741) (lf 963883575726948376) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 9372081019704308629600) (lf 13490495625) (lf 13490495625)) (lf 110016382146554406048989228) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 846773498580074636) (lf 1135024762163740696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044953874296242312) (lf 1163278) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104396091621)) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702322573477) (lf 9297933719155262193694) (lf 134702322573477) (lf 134702322573477)) (lf 1990867) (lf 7986896947)) (node (node (lf 1252047979033116696) (lf 89620801110040) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 106115557187757) (lf 9371765740242601426990) (lf 106115557187757) (lf 106115557187757)) (lf 1728715) (lf 113643749955257345633878072)) (node (node (lf 53328528744465) (lf 9371909838938003128336) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015642808479) (lf 8855301948771138011194) (lf 105015642808479) (lf 105015642808479)) (lf 1990887) (lf 141304358953151))) (node (node (node (lf 106501) (lf 3178773) (lf 106501) (lf 106501)) (node (lf 131404458745999) (lf 7084324429206577840156) (lf 131404458745999) (lf 131404458745999)) (lf 15906611405) (lf 69826438324303)) (node (node (lf 9961593105864873598986) (lf 3514795) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802505322675) (lf 8855301933377975222302) (lf 135802505322675) (lf 135802505322675)) (lf 1761367) (lf 13724936101522781798452)) (node (node (lf 2214830093) (lf 1080971125838446656) (lf 2214830093) (lf 2214830093)) (node (lf 139100905971869) (lf 7896125293534955274286) (lf 139100905971869) (lf 139100905971869)) (lf 1810637) (lf 8523833403)) (node (node (lf 1008911880453079184) (lf 783713199668314136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744829) (lf 9150512907644345892928) (lf 141300197744829) (lf 141300197744829)) (lf 16443547845) (lf 70927023841401))) (node (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 9298023790048298139676) (lf 12953460881) (lf 12953460881)) (lf 16040714383) (lf 140203773452495)) (node (node (lf 10035172900632860393480) (lf 3260783) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094124083) (lf 8264925065921484406828) (lf 4094124083) (lf 4094124083)) (lf 66526963769417) (lf 66528440148023)) (node (node (lf 2214846479) (lf 6420178585559972954128) (lf 2214846479) (lf 2214846479)) (node (lf 69823350956063) (lf 9372080992216517935150) (lf 69823350956063) (lf 69823350956063)) (lf 17114587343) (lf 141304224768245)) (node (node (lf 1908903) (lf 1116987273641295896) (lf 1908903) (lf 1908903)) (node (lf 1728707) (lf 9371909869724328706120) (lf 1728707) (lf 1728707)) (lf 7584161865) (lf 70926621089889))) (node (node (node (lf 42334217707533) (lf 3162431) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816485367955) (lf 9150548916650155622428) (lf 102816485367955) (lf 102816485367955)) (lf 13758963857) (lf 13577380161132188991536)) (node (node (lf 12013756563) (lf 3228023) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 9371810775139363586092) (lf 33539064504365) (lf 33539064504365)) (lf 15101272265) (lf 136905775308983)) (node (node (lf 999903581552459918) (lf 7600869285471334072336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 9298276004821570879540) (lf 106115691405495) (lf 106115691405495)) (lf 15101272225) (lf 9445872513900345131196)) (node (node (lf 1342130966965370924) (lf 1008911876090232856) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1468229559387799624) (lf 9150593984532266614870) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 16040943819) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 1062952877763625100) (lf 1135030259721961496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893197963) (lf 1556542) (lf 13893197963) (lf 13893197963)) (lf 130307497500845)) (node (node (lf 7527046286980775231620) (lf 3359055) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098979476296319140) (lf 7600842271570151194654) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16443449555) (lf 16846348531)) (node (node (lf 729113) (lf 1144003926154002462) (lf 729113) (lf 729113)) (node (lf 103916399665309) (lf 9150422825756193669166) (lf 103916399665309) (lf 103916399665309)) (lf 1663131) (lf 136905775554745)) (node (node (lf 87046200935750735069642768) (lf 9298239956233342550032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588751548590) (lf 9371909862027747311674) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1925283) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3293461) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410574) (lf 9150359765465805717532) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 130305886822541) (lf 110620845065368920025317422)) (node (node (lf 96217938911371) (lf 3260771) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 7527172388865490616350) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 974935) (lf 139104933028069)) (node (node (lf 88521223397517) (lf 1080987068958376032) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697948) (lf 9150512897748741242926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14832738461) (lf 16980598971)) (node (node (lf 1466531) (lf 900806791724777496) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 8855446067257749012544) (lf 141300197728441) (lf 141300197728441)) (lf 1892455) (lf 70927023808625))) (node (node (node (lf 122891) (lf 3309867) (lf 122891) (lf 122891)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (lf 13893214409) (lf 9372026984762366017742)) (node (node (lf 88520417992845) (lf 3375473) (lf 88520417992845) (lf 88520417992845)) (node (lf 138001528627387) (lf 7084369473998944649260) (lf 138001528627387) (lf 138001528627387)) (lf 12691900407449987498056) (lf 113039213253971786519593014)) (node (node (lf 88521357615247) (lf 9297870661063897497616) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 7600959377255090946100) (lf 69823216705583) (lf 69823216705583)) (lf 70925010280481) (lf 139105067245757)) (node (node (lf 1908901) (lf 1080959575597105176) (lf 1908901) (lf 1908901)) (node (lf 1459221259950293061) (lf 8855365009061525962828) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 15638241481) (lf 116061638510497148659695680))) (node (node (node (lf 81000834017446539126980612) (lf 3326271) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 9298167905236374257692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16175079625) (lf 141303419363561)) (node (node (lf 3557007365) (lf 3342711) (lf 3557007365) (lf 3557007365)) (node (lf 35738221977645) (lf 9150593961442522431532) (lf 35738221977645) (lf 35738221977645)) (lf 1117015867454570696) (lf 9372063017957968363702)) (node (node (lf 18144022437905) (lf 8265006115321614434320) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372719) (lf 7896071254737473241142) (lf 106115691372719) (lf 106115691372719)) (lf 843877) (lf 2089087)) (node (node (lf 1417261) (lf 1144019866924613656) (lf 1417261) (lf 1417261)) (node (lf 179227241136206) (lf 9372026971011221946454) (lf 179227241136206) (lf 179227241136206)) (lf 68727060930637) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 7449468943) (lf 1135043453861691416) (lf 7449468943) (lf 7449468943)) (node (lf 12249052438445024641036) (lf 1949806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8855504637150434525356)) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228309043) (lf 9297942726354516951070) (lf 4228309043) (lf 4228309043)) (lf 16443449541) (lf 16309182643)) (node (node (lf 10537361555) (lf 878307491996762156) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 7600923345159537033262) (lf 139100906021021) (lf 139100906021021)) (lf 6510321741) (lf 141303956283609)) (node (node (lf 106113677910173) (lf 837755296490422296) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371806279240076607646) (lf 9298239979323086733370) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7852630117) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3227927) (lf 11208351879) (lf 11208351879)) (node (lf 7583703057) (lf 8264925057125391384604) (lf 7583703057) (lf 7583703057)) (lf 7449731147) (lf 140203907735787)) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953526455) (lf 9371909846634584522782) (lf 12953526455) (lf 12953526455)) (lf 1108007568621101266) (lf 16980549861)) (node (node (lf 121506840682637) (lf 1144046259834699888) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (lf 8523604047) (lf 9372081034555501134010)) (node (node (lf 12282355879) (lf 1080950779503951896) (lf 12282355879) (lf 12282355879)) (node (lf 7121298999747529801888) (lf 9150666030031676768320) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040927463) (lf 70927023743041))) (node (node (node (lf 10403045515) (lf 3227955) (lf 10403045515) (lf 10403045515)) (node (lf 63225878470707) (lf 9298077833243826683932) (lf 63225878470707) (lf 63225878470707)) (lf 15101190345) (lf 9372026984762097385646)) (node (node (lf 10805715087) (lf 3178869) (lf 10805715087) (lf 10805715087)) (node (lf 138001528610995) (lf 7379562415175108132908) (lf 138001528610995) (lf 138001528610995)) (lf 103972048137830297584074776) (lf 113039213249465437307715638)) (node (node (lf 122608365609119) (lf 6862972500923845558288) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216672799) (lf 9150548929844295155764) (lf 69823216672799) (lf 69823216672799)) (lf 12987084341976450662432) (lf 141304224719037)) (node (node (lf 1515657) (lf 963869282075574296) (lf 1515657) (lf 1515657)) (node (lf 1459221259950268420) (lf 9372026965513663807564) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1925227) (lf 141304359002361))) (node (node (node (lf 86321394720901) (lf 3227973) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094074931) (lf 9298275991627431346204) (lf 4094074931) (lf 4094074931)) (lf 1080987069697327304) (lf 17248952557)) (node (node (lf 151736094490628) (lf 3219847) (lf 151736094490628) (lf 151736094490628)) (node (lf 33538661785629) (lf 9372026947921477763116) (lf 33538661785629) (lf 33538661785629)) (lf 1810643) (lf 9372058511608756486326)) (node (node (lf 53328528793617) (lf 9298059812248247402512) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200686117039) (lf 9371810780636921724982) (lf 140200686117039) (lf 140200686117039)) (lf 942183) (lf 69826975227967)) (node (node (lf 59927477723149) (lf 1135017065582231576) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101532535098123517960) (lf 9298240000213807661152) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 68726792233005) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 7084261378811794538524) (lf 131403519221903) (lf 131403519221903)) (lf 112713566560397) (lf 1957999)) (node (node (lf 9961448981879765196810) (lf 3318163) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015777091763) (lf 7084387480700872769566) (lf 105015777091763) (lf 105015777091763)) (lf 134155184308434) (lf 13724936103172250681444)) (node (node (lf 12550627475) (lf 1008905283517022260) (lf 12550627475) (lf 12550627475)) (node (lf 106115557073053) (lf 9150449847353957941294) (lf 106115557073053) (lf 106115557073053)) (lf 1843421) (lf 9445854497302812360888)) (node (node (lf 864779649745649808) (lf 963856087935844376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862583841) (lf 9371846814931498893376) (lf 70922862583841) (lf 70922862583841)) (lf 16443580645) (lf 9445881521099197104318))) (node (node (node (lf 13490004103) (lf 3178785) (lf 13490004103) (lf 13490004103)) (node (lf 16174686383) (lf 9297969746852769595420) (lf 16174686383) (lf 16174686383)) (lf 16040714443) (lf 132507191861423)) (node (node (lf 7600842271574581174406) (lf 3342701) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711688377) (lf 6862972516317008347180) (lf 16711688377) (lf 16711688377)) (lf 1777753) (lf 2023543)) (node (node (lf 990895282853224602) (lf 1080943082922508304) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356211743) (lf 9298239972726016966702) (lf 35738356211743) (lf 35738356211743)) (lf 15101321375) (lf 70926889558077)) (node (node (lf 1368229) (lf 837764092583575576) (lf 1368229) (lf 1368229)) (node (lf 9445602264933327044768) (lf 9372062987713613070400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16577781927) (lf 70926889590849))) (node (node (node (lf 15944059559941) (lf 3195197) (lf 15944059559941) (lf 15944059559941)) (node (lf 1378164162030895155) (lf 8855364982673246896156) (lf 1378164162030895155) (lf 1378164162030895155)) (lf 15101190289) (lf 13577380161132323242088)) (node (node (lf 10805715085) (lf 3309941) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450842) (lf 8265006130714777223212) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16711885015) (lf 140204444672215)) (node (node (lf 999887088878043278) (lf 8855220860888101011472) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 96114251527134608856891422) (lf 9371954894725486215220) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 15101321377) (lf 139104664527037)) (node (node (lf 3154485259) (lf 864793387331960856) (lf 3154485259) (lf 3154485259)) (node (lf 13490495621) (lf 9298239990318203011150) (lf 13490495621) (lf 13490495621)) (lf 16040960235) (lf 141304358969569))) (node (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447603) (lf 7084324430306089467934) (lf 103916265447603) (lf 103916265447603)) (lf 1080987069697294480) (lf 9445818464107210014896)) (node (node (lf 5838921753) (lf 3178881) (lf 5838921753) (lf 5838921753)) (node (lf 95509714830349899919622172) (lf 7084369475098456277038) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1827027) (lf 70926621139033)) (node (node (lf 35736342732817) (lf 8855364976076177129488) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866551) (lf 9298239977124063477814) (lf 140200551866551) (lf 140200551866551)) (lf 1925349) (lf 141304358985967)) (node (node (lf 103915460010125) (lf 1008919572671741976) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 9298276037806919712880) (lf 128107668906181) (lf 128107668906181)) (lf 110016824881924623630434348) (lf 3227907))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 1062952877965025444) (lf 1144031961552699416) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302231115) (lf 1310752) (lf 5302231115) (lf 5302231115)) (lf 132507057823917)) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702859493557) (lf 9371720695450234617886) (lf 134702859493557) (lf 134702859493557)) (lf 1728659) (lf 111830139851395719213236274)) (node (node (lf 152837888065560) (lf 117658683621400) (lf 152837888065560) (lf 152837888065560)) (node (lf 106115557187741) (lf 7084387489496965791790) (lf 106115557187741) (lf 106115557187741)) (lf 2056403) (lf 141303956300021)) (node (node (lf 53330676293657) (lf 8855446040869469945872) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551833775) (lf 9298023806540972556346) (lf 140200551833775) (lf 140200551833775)) (lf 1892515) (lf 141304358887615))) (node (node (node (lf 4630618117) (lf 3195157) (lf 4630618117) (lf 4630618117)) (node (lf 855780697969049742) (lf 7379472334386467536924) (lf 855780697969049742) (lf 855780697969049742)) (lf 14832738445) (lf 69826438094895)) (node (node (lf 96217938927759) (lf 3162467) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418983) (lf 9150449838557864919070) (lf 135801968418983) (lf 135801968418983)) (lf 7986683991) (lf 13724936103172250566708)) (node (node (lf 4093911069) (lf 1144019869408149568) (lf 4093911069) (lf 4093911069)) (node (lf 139100905906333) (lf 9371864819434403758126) (lf 139100905906333) (lf 139100905906333)) (lf 2072797) (lf 17114833147)) (node (node (lf 1008911880453062800) (lf 810734797835190296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389089) (lf 9298086860234290741312) (lf 106115691389089) (lf 106115691389089)) (lf 16443547813) (lf 70927023841393))) (node (node (node (lf 1006739467) (lf 3195179) (lf 1006739467) (lf 1006739467)) (node (lf 16174817457) (lf 9371810766343270563868) (lf 16174817457) (lf 16174817457)) (lf 131405532717199) (lf 140203773452463)) (node (node (lf 10035244966473436872716) (lf 3285391) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228341811) (lf 9297942734051098345516) (lf 4228341811) (lf 4228341811)) (lf 53332287234073) (lf 69826975260759)) (node (node (lf 4228128799) (lf 7084261372214724771856) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 7896026217641687826484) (lf 34638576148527) (lf 34638576148527)) (lf 14966972575) (lf 141304224768237)) (node (node (lf 1450149) (lf 864786790262095896) (lf 1450149) (lf 1450149)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (lf 8121032777) (lf 70926621089857))) (node (node (node (lf 42334217805837) (lf 3211583) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 9298122869240100470812) (lf 133603213598867) (lf 133603213598867)) (lf 16175079629) (lf 141303419363565)) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 9371864818334892130348) (lf 33539064504349) (lf 33539064504349)) (lf 16711950553) (lf 140204310323415)) (node (node (lf 1318945) (lf 7896017190651223769104) (lf 1318945) (lf 1318945)) (node (lf 106115691405487) (lf 9372062981116543303732) (lf 106115691405487) (lf 106115691405487)) (lf 141302345441441) (lf 9445872513900345000124)) (node (node (lf 1342130966160048138) (lf 1080969471201902616) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 179226167328840) (lf 9371954913417183887446) (lf 179226167328840) (lf 179226167328840)) (lf 1126030764565946570) (lf 141303419248833)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1117024657037197336) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1605700) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127393965)) (node (node (lf 7527046286980976582788) (lf 3178841) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1098981675319574692) (lf 8264925058224903012382) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16443400389) (lf 16577880275)) (node (node (lf 5972959257) (lf 1144021518340046878) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 9297996778346138517550) (lf 139100906021045) (lf 139100906021045)) (lf 2056347) (lf 141303956299993)) (node (node (lf 87046201075363972919820312) (lf 9372026932528314974224) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9371810785588751548574) (lf 8855446063959214129210) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1990851) (lf 140204310388959))) (node (node (node (lf 13221601413) (lf 3326229) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 9297933718055750565916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 130306960629901) (lf 110621361578709332567638062)) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639541) (lf 7600977379558972555294) (lf 8120639541) (lf 8120639541)) (lf 135804250415315) (lf 16980582645)) (node (node (lf 103914654638235) (lf 1144037461594194016) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401632412) (lf 9371873826633658515502) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16980353181) (lf 17114816747)) (node (node (lf 12148121765) (lf 918821190502694936) (lf 12148121765) (lf 12148121765)) (node (lf 106115557105825) (lf 9150593972437638709312) (lf 106115557105825) (lf 106115557105825)) (lf 7986864231) (lf 70927023808609))) (node (node (node (lf 9597722763) (lf 3326251) (lf 9597722763) (lf 9597722763)) (node (lf 32439284441139) (lf 7600977378459460927516) (lf 32439284441139) (lf 32439284441139)) (lf 15101190349) (lf 9372026984762366017710)) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916399648923) (lf 7084387488397454164012) (lf 103916399648923) (lf 103916399648923)) (lf 12691792317210438467608) (lf 113039213253971786519461942)) (node (node (lf 105014166282395) (lf 6420241635954756255760) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 9298086853637220974644) (lf 69823216705567) (lf 69823216705567)) (lf 12987084341976450695256) (lf 139105067180221)) (node (node (lf 1515697) (lf 1135002771930857496) (lf 1515697) (lf 1515697)) (node (lf 1459208065542299652) (lf 9371909871923351961676) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16175145161) (lf 116061638510497148659564608))) (node (node (node (lf 81000834017453136398098442) (lf 3350935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8929061900174174208146) (lf 9371954881531346681884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15101141137) (lf 17248952559)) (node (node (lf 1243022086335823876) (lf 3424633) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 35738221977629) (lf 9298167914032467279916) (lf 35738221977629) (lf 35738221977629)) (lf 778333) (lf 9372063017957968232630)) (node (node (lf 35736342749209) (lf 8855301925681393827856) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691372703) (lf 8855301946572114755638) (lf 106115691372703) (lf 106115691372703)) (lf 876645) (lf 70927023792239)) (node (node (lf 4094009357) (lf 927851479636181016) (lf 4094009357) (lf 4094009357)) (node (lf 1646665) (lf 9372062999808240975958) (lf 1646665) (lf 1646665)) (lf 68727060930605) (lf 9482770506746634698944)))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 1144050653250650136) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980293) (lf 1998964) (lf 13758980293) (lf 13758980293)) (lf 9298240007368015970476)) (node (node (lf 43432789811215) (lf 3293529) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161715) (lf 9371729702649489375262) (lf 65425170161715) (lf 65425170161715)) (lf 16443482309) (lf 2007157)) (node (node (lf 12550643867) (lf 837765199141748782) (lf 12550643867) (lf 12550643867)) (node (lf 106115557138605) (lf 7896071250339426730030) (lf 106115557138605) (lf 106115557138605)) (lf 8389402717) (lf 136905641107641)) (node (node (lf 123705863954589) (lf 864776894657298456) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 9372026955618059157562) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 9445881521099734106334))) (node (node (node (lf 1677860873) (lf 3277079) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 8855220867485170778140) (lf 11879702701) (lf 11879702701)) (lf 7449862223) (lf 132507192058063)) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622839) (lf 9298239963929923944478) (lf 16711622839) (lf 16711622839)) (lf 135254427492562) (lf 16980549813)) (node (node (lf 121508719763613) (lf 864770297587499024) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738356244535) (lf 9150593962542034059310) (lf 35738356244535) (lf 35738356244535)) (lf 15101321431) (lf 2072701)) (node (node (lf 15503581351) (lf 1116979577059786776) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 9298239982621621616704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577798375) (lf 70927023611969))) (node (node (node (lf 13624270987) (lf 3277107) (lf 13624270987) (lf 13624270987)) (node (lf 1378133375436881971) (lf 9371864809538799108124) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16174932169) (lf 9372022478413690945710)) (node (node (lf 11879456911) (lf 3195253) (lf 11879456911) (lf 11879456911)) (node (lf 855787295844221082) (lf 7527136367765052981292) (lf 855787295844221082) (lf 855787295844221082)) (lf 12691900407449987383320) (lf 140204444672243)) (node (node (lf 105014032031887) (lf 7084333429808762830864) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216607263) (lf 8855446060660679245876) (lf 69823216607263) (lf 69823216607263)) (lf 12987084341976316444704) (lf 141304224653533)) (node (node (lf 1908921) (lf 1080962874132037656) (lf 1908921) (lf 1908921)) (node (lf 13758963909) (lf 9298276018015710412876) (lf 13758963909) (lf 13758963909)) (lf 7449976939) (lf 141304359002353))) (node (node (node (lf 95117487743109) (lf 3260741) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524299827) (lf 9372062967922403770396) (lf 64325524299827) (lf 64325524299827)) (lf 1008919579920498832) (lf 16175177905)) (node (node (lf 151736094523396) (lf 3359103) (lf 151736094523396) (lf 151736094523396)) (node (lf 95507501207548606221221916) (lf 9298276000423524368428) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1810635) (lf 2039929)) (node (node (lf 18143888220177) (lf 8855355968876922372112) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117023) (lf 9150548930943806783542) (lf 140200686117023) (lf 140200686117023)) (lf 942187) (lf 115457138711704186097745982)) (node (node (lf 103915728511117) (lf 1080976068271767576) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 9372026976508780085344) (lf 14564270277) (lf 14564270277)) (lf 110016824881924623630630988) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 105015105872015) (lf 7600770212876601507868) (lf 105015105872015) (lf 105015105872015)) (lf 14832738501) (lf 69826572574827)) (node (node (lf 9961593097067841052682) (lf 3440993) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135802102669491) (lf 7379535385880762466334) (lf 135802102669491) (lf 135802102669491)) (lf 134154915823812) (lf 112434676557187077582389300)) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472877) (lf 9298023799943902789678) (lf 139101174472877) (lf 139101174472877)) (lf 15101305037) (lf 9445854497302812229816)) (node (node (lf 1008894837821505680) (lf 1080949679992307736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 70922862567457) (lf 9371864829330008408128) (lf 70922862567457) (lf 70922862567457)) (lf 15638241477) (lf 9445881518900173848766))) (node (node (node (lf 13490004101) (lf 3211553) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 9297996768450533867548) (lf 12953460909) (lf 12953460909)) (lf 13893197967) (lf 140203773485263)) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 7084333445201925619756) (lf 1531963) (lf 1531963)) (lf 66526963769431) (lf 69827109511283)) (node (node (lf 8117414157133615939724) (lf 6420169578360718196752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956087) (lf 9372026949020989390894) (lf 69823350956087) (lf 69823350956087)) (lf 14967038159) (lf 70926889492541)) (node (node (lf 1450151) (lf 864785690750451736) (lf 1450151) (lf 1450151)) (node (lf 9445602263833815416992) (lf 9372081002112122585152) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1108016365787996326) (lf 70926889525345))) (node (node (node (lf 42332338626565) (lf 3244349) (lf 42332338626565) (lf 42332338626565)) (node (lf 1378164162030911539) (lf 9150512887853136592924) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 16174932113) (lf 13577312605488510992432)) (node (node (lf 11879456909) (lf 3342709) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078618) (lf 8855301941074556616748) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123709622509769) (lf 140204444672183)) (node (node (lf 999903581619609754) (lf 9150368766067990708240) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96114251527134608856825886) (lf 9150666023434607001652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101305049) (lf 139104664395965)) (node (node (lf 3959791627) (lf 1080966172666970136) (lf 3959791627) (lf 3959791627)) (node (lf 8412634141899923931268) (lf 9372026966613175435342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 141304358904033))) (node (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025331) (lf 7527046288075924013086) (lf 134702591025331) (lf 134702591025331)) (lf 1080987069563076752) (lf 1990771)) (node (node (lf 5838921759) (lf 3211649) (lf 5838921759) (lf 5838921759)) (node (lf 95509714816837451367415836) (lf 7600878309163263246382) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1827019) (lf 70926621122649)) (node (node (lf 53328528777233) (lf 9150512881256066826256) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911243935) (lf 9372026953419035902006) (lf 105015911243935) (lf 105015911243935)) (lf 1990885) (lf 141304358985919)) (node (node (lf 130304812884133) (lf 1117005965339246616) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 9372063014101892137072) (lf 119310502109321) (lf 119310502109321)) (lf 110016824868412175078228012) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p529911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286e60a8445180906b614a829b181230640d68c968d2b06b4243869504d90d5e27c84f30f3a16e43cd43458d161aea1a1c357068628ec1a08a2086870d0c1a28a1a86af291c5198357143936ee1e08417087e103a6dcc2a504d536de0e681d3040d36d66b8825e965b06b4072811704dd0df6604837d04d92cae4bf8bff0f6e2fca4bfc7c90f622fda4bec143017630144bf895d013625f24bfc097012a2caa4afc14301763014596897f0136257a596c095012e2cb2046c08d180516fe0db85be9b67012c0f44db1847e0efa6d7c369181936b607280e70a2136ae0d6868b0b2136a60508da790321fec42381e69b4b07b42fd4da390e6368647a88909b3f0e9460647878f0e30526cec6f510e1366e45b88d991ce23626ccc80b104119b63368c149adf215c0f98d6e99df21443fb8cee903b200c40e4d739ae6097a20ec41d1805365e6018c05009e02126cac14b1809364e41a818d0ffe21026c8c64d1829339e67388509b1f21443fb88d50d4536360f4884f9016213a1bec37d04dd362e42388f5118136260d68c088e3f0d6c42388f510cd1c6e38d81d70e3d361e166874f1ad13616428825a9b0702dc6024d1f9a3e20c237ac7f710a11a4634886f4829f053c6034d8191e621c26bfc8e710a935f640e8d7b918e21aa6bcc0011aef17640f881e89a3334644704d75900622e26b9cd6b03d135c666488e29adf07a46b6c803109535ae42a88e710911a7e2ca88b311aa30e434f4d5b8e8216543418d5a9ad31a342ef873498bb06b462e4d67858a07a26b2c2bf03d1358e0f985fa9ac317640f981e89abf1a2438386ec9abb1d046adc2770d49356616687349aaf05140804d55842202926a9c8f3106103360668c049aa31cfc6a7c1f10bfd353632b84510c9d352e34086fb0d95326e3408c9a9a9316c469b83ec817b111433780bc9a8f00042ed81e69a8b18a41a9c62d06ae0d4c08440bd8b72195205dc0bb001e02f2409c89d1025350e0a381028fdf176c0f781e68eb31d641d987ee9a8317ec69fc84511e622ca67dc001020633ec0524d3d800217540f34897900e225a666c295058e33340834839907222744754d3b8426303269cc7ef18351fc63f88c1a9a6f18a4672cce5110134d663b88a89a6723cc43e49038fa2210c44e89029a6320d447388689a5f19a46094d2d98fe20da385c70b182134ae42388f51065205e47988169a5308540504d278b2a15e2692c20f0139348e2698d2190fa347e479888e8f0f1e1c6064d1d8b46304a68dc8850af2201c4574d198fee345e46a869c9a2b2324689c43919f934461e0841d00a6103a687c81b1a1b239c4404d0b814218bc40fc81f113a2322684c6911811341e2ca8d058bf617dc0f68737066533c667888449a07239c40d4ce3878219fc3418ce299ff000467f4d01857e07aa67fc5db03d51bd615286f499fb16c43194cfb903633e647388349077202c41d4ce399c6305a67bc6f5183133d60dc81d899e720c4678c7f7111e134a677c8d50d4933b6256810699d7167c2d481d899d320c4673c8f311a9339647388c299c716942c84ce18d021a9266fc7370e760cb41d28c1a99bb10442fb4cdb895a0faa65bc5b9196d33662ec857899af1bdc25283c107be138c2698c1099ab1a042ca8cd38ff622a42bc4cd18b5a0fa2667c0dd0846021a666c25f199720cc664c8f510a5331e4038838998b30642dc87910dea162432b4cc383d233064068cbf91e6211265ec215157d32ee65d884c990b0b146424cbb814232e6403881e996f1e4432b4cb58ff6214c6484cb3842a18b2658c275195f043407a4cad84ea3242655c27505820972654c211195130ce0868c32995301340524ca7821a12a40834ca58ae215b425386d49947004c0088293053609b43488c1899430a6c0844c9f908e327647a881899371bec3684c9991ea211a64bc69104d93256108809c992703340a881a4992315c4647c2c504b9323608580f287530ea4603470f8e1e3062645c5dd0cce184a404c80b1011297652e8a5f0f722982644c4a509d9321e3e287cb174909a61348c08990b07bc0f44c7d98fa3052641c6d5190323a463fc8c711050e4e1c98c0c98fb1774333865298f7085460245678ace301a63cc3e9108e31de47a887e885b10b46014c7584fe0a140ec4c73804a000a638c56f03da080c0f4804b180531be1cd873d05f131b614a8c6b858e097a634c027187e104c43d8071102b202c40a4c678b721114334865098cb009c631c10f024a03c2630c5690766069a62fc1f500e13176348859098b71cdc2ff4c59885219d423d4c578d1216842c84c558246314e086802901e1314601183d2989f083c32c862a989b13646084c4b84ea03ba624c5db0af1311e017812518051b3e36785750da5311639b869d0d42165413d8c4398261d646054c4187de0fdc60885b3094e0faa61fc0270826165c1e84c3d892a03c40868c10987715b42b985fe987315c42bb85fe986f176c10982c303de0792618c691035a09c41538c30986b04440a38c338952040a618c69104e209bc14f828103b130be068847a985b00bc6118086985707b40fa8c03005e0232614c5db042618ca613c6830af130962eb81f100e7084c16181e480df01bc00080729847030406880dd180a301c10b8149014530862088413183f11ec60ec0d11805) (ReplayFast.packedGroup 6 0x173403e8099127624e43f38569108a2e846038a5902fa25ea49cc077010211e4121847700fa00bc607867d127229241f88c110aca266c4b2c10b180d24e660d8c0f127230441f88b4d01d627ba49cc565180e24e40bb80eb12c924e6003800513fe24e43d287bd02d2280c4f089b10c760ddc05c89c9181a0844602493b94c22d3c0758a00908b15fc2bd87df0ac61bac60884a71831026601782ef13d600b403b8081000a001c0118c0f0b2615ec0f68c1308f217242d586b90d6a090c23b85cd00fa15fc10385d9108a0fc41f08c110aca158c6038c1b0cfa24ec04c80b9044a18ec60686eb18321dc45348177140d02666028099128321243ff87fd1b8524ee4b3894101d624ea422c02f181e008c1e988710fee1fd44228dc7182617640038005017230bc107867d03ca1f9c15f832c8133013404c81e6985f002c0048007000a02e4112820f181a37940f249eb810201dc30384788b9b120c2e684d908ed173624d851d08ed0bbe017802b0b9a3714177478b8286360a177c78b010201dc0178c2f181e164c01183ef07a621c43fb88bf10fa17342bf857b005a00ac003800513d630541778ddd08f619643038243182616ac33e8dd50b62175c35a8c05017202dc107862b0eda1bac3f68c1906e6375c60642ef93d630543c581ed005e30bc607859300460fbc1e988750ffe22dc43887f7117e21142e6857f005a002c00482ef182616ac2eb86b50d72115c22a8d951ba2306c3f98305074a09bc6068c0904260b1c0f24dd18bae10cc617857f0af6196c2d886290eda1dbc6e4c6eb183136566098c1503da164c6058d951b7a306a6cac02d1b2936f62eb865b0e7e17e26cac7f3047e081a177c9eb182a1e2c03e8077005e30bc607859300460fbc1e988771006236c43a87ff10be21c43fb88a710ca00b400580090b42080c0fd86070c16305c24f8c0b09ca09ec1778c1b0fd215146de87f30fd215fc2bd86f10ef61e146e482b5033e0ed2177cc0b182e164c2bf857b0e7a0bbc35282910d020acc5b2c6f118312bee27d8509094127ae0178afb181e164c01183ef07a621c43fb87f51ba50da613a825c85df0bbc5ad8b650f8a115c5b042ef8f460b840f68275181209b413782bf1b2a049c07582ef180e27ac0cf823f06d20ad41db4d9594da29d43e482fc95f736546e849cf939e2bec0758a389b2b1e2c0408077005600bc2e68ddd08f6181c60981ed181e164c01183ef07a621c43fb8845041e365415f8dd98bb207926cac02f185e1e2c0408077005617346ee847b0c7600b4607859300460fbc1e988710fee229c00580091bbd1e2e0178c2f181e164c01183ef07a621c43fb8865108a17342bf857d0af600b4015800b00121e2c292807900fe10a420d8461089a118c60985ab0d6a1ae46f38405091a37643268651041e365413783311812302c2ec82c503e207926cac20f0eda15fc2bd82bf0e620e046068d9518321e3c3c086f10a22306c149811b06b6067c1ce8c069bb31e2c01785251bce376460a4de78906136c24d4dd9805e1734016878b085216ac35c86b51826118c226846100f230bc607859300460fbc1e988710fee22fc43e88650afe15ec00380051ba237542d88c05016e379c3758dd91831379e0a1820f0bae002c004876d071618ac606865b18361fcc1cb835f1bcb0afc1638ddb84de30226e4c143182a1db41498389181a1e7410987f3072e0d826dfc5af189136f660c85af0d0231223c5c02f0f1630be27486b1093d1e2e6de8005005600bc2e6878b1bba3724607859300460fbc1e988710fee1fd401680071bb616ac6df84a109fa141c6f18c2f01a218ec33a80b707161e726f1c0231b8d37562d88dd49bb736f42d08c130bb21db4015802f0b9a1e2c6ee8dc9041e303c2c9802307de0f4c43887f7117e1fd46e18c05185e196431d8c151b9b16c43154dbd805600bc2e6878b1bba303c2c9802307de0f4c43987fb112221c43fb88a7005a002c0048ddb1bbe129426d8dcd1b7a304435a847b0fd2037460d8c070a9a04442674ddf8b9a164c2bf857b0dd630642d98ddf0b421ae4609826f0bb230246f0c6850af1377e2c9857d0af6305c2d5868118923054334864c9bbb13942024ddb8f1637242bf857d0af6376c60c86eb0dda36f40da83790c9a11ec617823b045d376e0178c0f0b26008c1f783d310e21fdc43e8dd987de336e2d98cda9baf15f42bd87750ee2358e60a8d631835365600380051bae050c05b8d949b7b00bc003848309b6126c2948dbc86ff0dfc6064dd785360d8a6eac43907d1374e2228dc69ba300bc607859300460fbc1e988710fee1fd400380051b86301406880b89b9f0cc46054dc589b610123c5c02f181e164c01183ef07a621c43fb887d0fea0fbc6e244f598321e2c60644a38046048c07880f7021609ec60381331815127e25184f5093d373624184db093d37260178c0f0b26008c1f783d310e21fdc43e87f5000e00146e48dcb81a2371a6e4cdc50172371e6e18c049b8b10cc6e18c05088a30542d883e89b8701340014dc18b9a173c30a4dbf8a4e14a430b8dbd88e2022a2d1c02f0b460f7a685c04d042a176c685461b9816080c60146178c3615f430b40af8012005c04240ad815e02b401046f38b06162437546ef8dde16143794d638cde193264bc5970826358a510c43307cd)) (q (ReplayFast.packedGroup 6 0x11f42a5856318220fc449d40998742168460985d9004600bc607859305de001403c833106d621c43fb88bf000e19643378c150b62026405c8c05087232ca04cc02f181e164c177857b000a0cc43378c150b62008c03c836b10e21fdc4538c490cf619641d085a11826176445f81870302001c107862d0c5610e43b68c05016e026423387ed06e630341148dd7036a0eae6af8c1881331db4011802f181e164c177857b00f20cc41b588730ff622440c080990afe001c04584770b9a065c2a585630dd621146038c11183204441f886bf09a90dae1ea83d308220fc423b83338ac63042198c3a10b42304c35c859d030e01e404c82ef000a164c0178c0f005a00ac0118009000e306c326847d08ee1964208807f07aa21c443a87f70ffe1fd441888b7130619f44d88c0b06660cc41b58c0d12ce301c1d581d91b86301411180b89363164c4cdc73f03e218024c1c2470ce20ccc60a8c0b13031cfc1b2497b8666302a326c593005e303c2a5864d18220fc462888730ff6224449dc4a90fc30434267464d8a3a306c1d085a10d7216740c3807901320bbc2c9802f181e008c004848d0aca156460387e108f2104403f841b07aa21c443b87f7100620c4415864d0a2224ec4b38c0c92eb17646a849678216051c0808965852606b249dc023021603c40938c0b05960cc2326c0230a1e301c2be857b021603c40938c0b06621cc4166864d181a057c60a8773028e26ea3f0cc070a96306c2be8023001a001c0028467081e022c091810b01e2209441387f70ff61fd441f8473181a24ec288813d0fc20b3433e8247065524ee08980b71b8d1f862bf857d0a1e04f43c68d5888e70e740a3818e874301e4177802f093e11cc2b183a088e700bc016847d08ee172421485aa8743306c017849f182e061c03c818101320bbc01680070a3a159426c85590942301c28383a10b92119c2d5808b0cd211cc60a8c1b0b2615fc2bd802f181e008c251810b104a20ac3fb8803106221dc1e987e113f627fc25687a50f7a306450189e10de20dc43ce47e1800e001421c83e1180a040c0a180b688e7301c239810b14020f845024473980e042c4fa43a188f201fc2148c130e760e8423983e1149a25d40bb89f488e7260452e817714010e864c18a6702ee28121b2c5d70cb617da0c3c07905de00bc01685270d6a061c24f84a108f211f42b1850708521d8a03cc18101320bbc2c9857f005e00b401580230016002403a807901be034406e8c05180e0d9428e847307421cdc35a8c17093e12842ac85630a0e142460d87670ec6166c3f0893b04e60c3c0268605181230c413e82711832076437c82a3181a05843cd81491bae2aea302c6830c0924ee19482bf12760b243f38c089277301c6028c0d02c20e740a489ab153203ac50e47e78d0609e43528ce704b91f8639b85930afe0c6c184867584de3024026868304f2181635285ef800623541d2c8f30fe90e8628e8c07180a15f42bd8c0f0c2e0e842f78c0b0c0a156c2b183a51822126c60683f1022214240a481611359181630b8c13180a306c3028c150872196c5e68ae90bea2f72302c57d0af619343288375077a070411345ef8c2e304c09385ef18361cfc5388a2f0be229522f7c5630fc2304432683f1182a10e452443a19826303c1d083331816049c3028c1b0ac630441f88a27149a17bc52546058e7e0e7c52243a19826301435c8c17093e16ac2b181c503ae306c148828d0e760cbc1648227181a08441ce8b1e86cb0bbc0688c0501ba301c03c80750182060404c802f005a11d432c81870c0a049c60587e70b4219d43348c1b182a10e41b28333065e0e84606839d17462e9c3dd8ba4874315fc2bd82c9051a342c159876d0ede0d9e3768c1886cb0bbc03c84750fce19a460a802f0b42127c33a80dd180e002c0168099030201d40688c050c0a049c60581870b92037c2bf802b00120d9419882b903b20ef414682a304e10d960688c05087216c406f82ef0af600b4015800b000a13b425283ed11021ffc40d8c23181a0e841b3836519e91f9e06e8c07000e00b401782ef001a02640c0807500f203446028605024e302c23a81870b9215f420780df181e304c2d586b906620ccc49d8c1b0cfa1f9c1b583bd038225940bd87bb138a17d44fc4965980a30340a4896518220fc408889f292cb30346028493091a13b44b285410c761cc4288811b04222a3a4b2c57d0af6089c32b436b8afa15ec1b3836b0cad1f9e3f38b5b01d628323f3cc0702d605ec3f38a14927719640688c050cde0e9460a8c0d0bae16c421c82171846207c31647e7980e15343d78c1109da26e450c854306ee046c0b0460588ea061c2e486050872305433786691836304c2d586b90fce28bc53a8a6d0f5e1f2453c8a450c76273c0ed8211147e24e61b58c0c8fcf1f9c3dd8a2b0bea29423f3ca2d0bea294a302ca5f14b6293c5148a610bea1eec15ecc130cea306a0c3c5c90d6a18142d5418185de00bc01686b10b96127c2d584e7085211d423b86050cea19a433b807501a2037460d8c15180a301c21c818114b629844cd818702e21ea45208a1f057a298a0c0cc07183625944fe8a01030205ac3d489e11362280c15ec2bd06ee0ef204cc2ef005e00b403b808113d611e42e485ab0d6200bc17789eb005a01dc04084790b9216ac35c86b508ee) (ReplayFast.packedGroup 6 0x13b4256851d0ac6159460d8c07027a1be40938a6484db172c1368c09095a0a645a341ad805e0bbc00480230afe164c03c80750b42305c00585cb0102127c37b81ad04da302434186a311aa23743fb880710a220b412e80f509460afc162810b1816301c10183a3065106b6016800b00120a3415d86b504e10206004800b0afe01d42d08c17005e127c03c82ef0b2615ec0168007181a172421481ad051a09c414784e705760202147c6f1051e3062040c29104060c34187808b08be0202147c4ed0ac6306c256829b0df22dda146c429005a001c147828d04060aec276845d08b6022c1928616835b002400585cb04da30240d686f118320a5c2568b46835b1a0c00486f70d4623543fb81ad1b09172e139827909b1172601780750b42120c2508527085e0e8403c82ef000e0204303845f0131020603b861680eb01e4219857f0af600bc01680230b9601d42228c05010216cc60c85c90dda1e44606804d0422000c0a587fd1a0602922e4c07900ea02042d98c19088a3014177802f005a00ac14986eb094a0e844d18c0d05520a8450087fb106613540848c07028603740d2819f00fe172423f82470b3a0762500c0231401268e2228c050046052c0848a0310651bae03c8075010216cc60c8445180a1104016802f0b96304c177857f0af61bac31c87810f2230345068c1109da113c2b289a3180d28362c9802f181e008c1f88a0587a621c4401c7f70fea370a35cc3d313922882040c08118321ae40178c0f00f201d401185930866111460289eb07e23044220802d0b96304c177857f0af6200c227845b0aca0e842b18c070dd61e4460689a38292058c6038c1b181a0e7408589b5135e26ac2f882b50772268c0fb83bc900700bc60780230b262812040c07900ea110435e8081090612ea040c803005e303c03c80230b2610cc4f583f1182200b42e582ef09d901de03b808108fd200e0178c0f00f201d40118593086611144f583f11822159440189ff895a0fb2401cc07180a220c4018837095a135235cc02f181e01e403a80230b2610cc2228c0513d60fc4608802d0b960bbc2bf857b0d7227fc60c8a0d0aca301c25684d51a5a0fb2506c023005e164c1778079005a172c03a8c0f086611146028a0593d60fc46088c8907da21fc501c7fb14031fe46e149ff8866303c37886ed094a0e8431c83ed08fe21f420887f713fb21c41ea46b9805e01e403a8023088a3014220802d0b9615fc2bd800b0012037460386b918321bb4325879102c6303408581450422269235ccc130bb2013435c88af100b201c40280028d73164c2bf85791bc21a046048c170d7209b24fac7b30f5a2f442f88aec93071fdc41ac8bf18511fa63f48c1a8d6b0b2414846b193f2304203acc13182a175c016802f0b9601e421982ef0b2615fc2bd8c0f004616c44f583f118221ac43fb887100ea0f543fc84110ff621fc46083ed094a12b460c86eb0eda18a431989f901a231ea358c5b10bae21f445f83ed094a12b460c86eb0eda18a432d8c1b0ac613b203ac02f181e008c2c98079086630542d889eb07e2304460985d7005a172c177857f0af6209443883d5082201d41f684a5095a306435a89f90dd61bc43b682930c52230c3ff88350d62116c2b28c07021603c4080816912791ac6016802f05de30542d88c0f0046164c03c843313d60fc4608807507da129427685cb8d62172c2d546b58046372a03ac023005e303c2c9887107aa104403a8c1500f210cc44087ff10361ad403b80d101ba3014603814513051ad64418803106e22043ff88c310fe1fec4548023005e303c2c9887107aa1044459882500ea01e42198c150b6227ac1f88c111826175c177857f0afa00240038005011607b44fc862d0c5217e4107876d0e6e1ad4603810b01e203d409382731816259c6068dc31892301434d8443087e02d460b81570926123428889f50e6927e632c865b08fe158c60d49eb87a60fa44e4cd3310e11ad6016802f05de172460a8c130bae01e421989f913d610cc35a45c9893e16ac2b285c908fd1ad62d88c130bae1ad435889fd164a0fb459888810bda27224fec4a91822159427649f9804627e46e344f789e613dc22549f9800e305400289fc93e71bd44124075982a01e421982ef005e00b40118009000e0014091852900ea01fc6f1844313f2301c4f9820f13fb02d40a88d3a93e701fc03a85b11826175c03c843305de00bc60789eb13e6116c2b485651836304432d83f109522f0a4fccc150b6215fc2bd8c0f021603c441287f7106221f445383e907da0fc425284ad182230644fc86b90d62259c37586f1181a0e1c1c480b493f3304c60a85d70b2615fc2bd8c170b56128461385c90b96141c604847f0dd61bc42b182a50f3927d616482cd18121444613848d182d27ce03f80751826175c03c843305de00bc607802d08fe19642e4862d0b5622fc35887f7104a31544f7c4ed182127ae2d884a507420fb423f88810cb227263ff88c30c59271616281e4936301340f34983800e022c10a80c101450b5660482d518191afe07881070c9b354c41245cd80160024149829909b309b460444d58216119e0a281028743147424184d909350cc614f8c08830f13f42504181895a02de0858d42813314a4292808a80f3008c0178c0f0b260bbc03c833106d621cc3fd88910132))) (q (q (ReplayFast.packedGroup 6 0x1e8c2f482e10ed110c61e380590bd210c2053c0a71809038e048805902ce038a06ecc0701ba300a50acc1d1809036606c8c02871f0e3c6064395872a303209fc05905c2059c09f42db85c20cd416d42df866a093416f42d7849a0cd417082d6828301641708140827b0b840b3813c8bcf17a430e85e68c8b191460a46398c72305231bc6371829111e60a84471809112660a84491809192e3258c14816702cc602463d8c7a3052324c6491829112e30e8091089502c60588c04815302a460240ab8156301221fc43f1809110e2218c04817302e4602427184e23022135c26b18110e461c88c0c941b306c63e8c128c9f193c60a46538ca6305232bc6571829195632a8c14817702ec6024a019846300a274c4e918211abe3578c16891f305c2478c0e893712f41e3849a8d531aa460b4493982e124c6084497982e125c607448b9822122c607449198221244607449f897a1a5c1e3849e89431a5c1e384a089331a5c1e384bd09310f761ee8c0e891b305c2468c108d6f1adc60b43db87b6303a24acc171822125460746ef8dde306236dc6db18311b7e36f8c188dd31ba460c46e38dc630621c4c38918190cc61988c1884c3098460442a198320a84606437b86f63032153cc19054e3022154cc19055230321c2c38518190de61bc8c0c870f0e1c606436d86da30323f5c7eb183527fe6228c1a93f3301c6028c0d1926300a0a8cc0d180e05446024225981a30541128c04806b00d4602403380663012156c3350d7a0ab2155c335049a0aaa145c24d05c20a2a102c05905c20812018c3c700b200c233dc67b18350ebe60583af180d087660a821d1809034e60380d31809086e606821b182919c63388c148cef19dc60940db980e036c60140e181c2301a06bc0d71809033e60180cf18090ec660d83b11815037e06f8c028433303410c8c049347300c6168c0e8fdb1fb460d46bb8d76305a428cc1b182a322c609432f865e302a196c32d18150cae1958c0a8c27184c60946198c32304a301c6031825183e3078c1283ef302c0fb8c0283ff302c0ff8c1283f3304c0fc8c0a83f7304c0fd8c0283fb302c0fe8c028403300c1008c128c37186c60942078bd20b8410346ab8d56305a140cc090502302a141cc0b182e0a0c6044831982e31d460446b38d66305a187c30f18150c961928c0a86330c64605429185c21a5c148430d861a302a191c32318150c5e18b8c0a86170c2c605426384c63022132c265181105566068155180d053e0a78c0c874f301c1d38c0c819b301c0668c028267302c6018133180d15862b08c068ad3306c2b48c068acb301c2b28c1081ab301c06a8c04905f302c60d8c61180d202e60c8c0b186230222d5c6970bd20f1c2d54405897a0f1c2024807982e30f4607449d8d2e12f424e43df87be303a2dbc5b7183116e660a85b9183116f62de8c188b7716ec60a4689982e1a2460c47ff9a1230623c8cc19181a1e4460a470b982e1c2c60c42cf98160b3c604427d981609f460442a5983230341528c088593302c60482c9181919463288c148c23184460946178c2e304a30ac61518251fee60f8c048fef308460243d787ae303a215cc0f0856300a20fc41f181d107620e8c0e882f105c6074421981e1084609442f980610bc6094425884a304a20cc4191825020e0418c028c1b183460946098c12304a20dc41b180510a66098429180510b6607842d1825108e6078423180508362f4805905c20832105c0590bd20b84105479f8f46187435e83350f3d1bc668e8c0e87b30f6460746ed988e303a2d2cc170b4a303a1e0c3c1181d1bae6098c051832319c60a426f8d16002c00482bf058609bc1418c0a8d6b16bc33ac775185119a63a08ce08c170fc4619859b87a63604418456387e2129c35c450588fe11ec1f7843313d513b6080864d01e1128e0a3810b020111160da822885df042c6ab42a3886616cc4ff429d8cb2158c4fc84750866308a068c5af0eea18aa05ac2a3053a076204cc007000a07a40f2804d0103083c03ec0b5180901e642480778ffe1ff40014075805e008c003857f05de01e421980750b42166c60b849f01020a4c2148077088a034460a85b100fa022c091828f1812128c04c86770942142415d44a380460a4c091828f181200b401584a3104a1fdc43e83ed095a306414fc29f054e076215dc4290576185a147c279051a27cc07b420391e6209203ec4290b42305c03e820303f6181c3058c0b08fe158c2b28c1b180e1cf41cf8127148a0ad41df4077805e01d42d0818700f2301403b844b09ee14142504077810200bc03a85a1093e305c177802d0cd20a3c276807d00ee080c30585630aca302c60d8c0704f61cf40938a3d0b930acc14844ed80ea19a421485c901020a4c01785a1093e305c2cd807905de164c2bf857d0af6185c39b8527094214242768c090d0609e4677828c89db00b401582bb08ba13b415b81d9054e06d438e87d50c9d0aee0058009000e11fc0458565027a0c9418a826e851f0bbc03a8429005e168424f8c170b2615fc011800b0012001c06f81fb08fe026404586170ac6128439b85070ece0c9418a8674830f13cc0c3428d8d0609e412d40818b920202136c0f5035b202c417408181020024005857f00ea168460b802f093e01e4177857b035a1bc460c826d051a09c416482d31816) (ReplayFast.packedGroup 6 0x304c15d8c02830f1a5c1e381868123187404884f694cf2cb460446958d2a30221bec37d1819299660c8c0d1b723022379c6f318311e8e6028dbb181d0d5e3d1833506ad21164228c1a8d7b370460941678f46059c1708db08b47303c60185a3182517a62f482e11b6d02b60568c048b7f187435e85be868b305c1a28c08815f02bc601436b86d6306a1d0c3c70741298e1e38de694c330246d58c1694bf302462e8c188757305c1d58c1a94bb353460a40bd9836306460a80bd1809296e6068c131816361c60c4a59983235a46094a559b5a3022348cc19181a1a446044a53981e34446014a51981a331460a47599836302c6098759180d293e66b8c0e949b301c6078ccf1805292e6758c0e9493303460c8cb7182929066718c0e947f341460547e59a0e302a2b5cc0d19be302a0cbc197180d12f63d18167097a15aa3cdc7a30d7a0cd43cd415f82ce0cd40af4165866a02440b2415d82ce02440ae416382ce0cd404881628abf157c608419d833a301a3efc7df18351f663ec8c1a8f331e8c30e83350d7a1e623d0c61d066a1af43d0479d8f46187419a879c8f2f1e8c30e86bd0f2d0e0e1c18c0c82af30340ab8c04829b301c0a68c048eff306c3bf8c0c8ef730643bd8c1a8efb306c3be8c148f1330543c48c188f1b30543c68c0c80a30144601405780ae301202ac0551809014e0298c0285a3302c1688c0885a730341698c08859730341658c0a859b30341668c0a8c7718ec60a46478c8e30521c5c38b18190e061c08c0c8dcf1b9c60c44af982212bc60c46dd8dba306225dc6bd097513862708c1089bf137c60844b58d7a12f425a44b3897a12ca25cc4bd0d7a12e21c6c38d18191c8e25e86970f461c8a38ec7a30d7a1a5c38e47218f461af425e87208fbb1f7460d47d78fca306a370c6e118311b963728c188e3712f434b86bd0f461c6a36cc6d918311b5e36b8c1889cf139c60844eb89d6304226ec4dd1821138e2718c108e2730443898c18850f302c1438c1684ff305c13f8c088e1b30643868c168e2f305c38b8c108513305c1448c0a850b30241428c16805b00b46014229866a18741144227866a0244113422f8c3a024419a822e84571874048822a845b187419a8091045904b6603812d180504be605812f180d0c461888c0a826f302c09b8c06826b301c09a8c028273302c09c8c028263302c0988c028fab1f5460d47678fae306a3a4cc0b0e92306a3a3cc1b0e8e304a3b0c7a30d2e0b843b3474d98161d3460b474598361d1460b474b982e1d2c609475b98261d6c60b4315862a302a3aacc0b18361d5460b475f982e1d7c605475d98161d846094327864e302a3a7cc0b18261d7460b432998161d3c60943138626302a047c08f1805022e0458c02810b021460140898112300a073c0e7181103960728c0882c30ca4605415b82ce024419a81608277059c048833502b5016602c81670275088e60a822318090886606822118291c46608871118311c2660b8709183100ae0158c0289cb139460844db89b630421ffcc1107fe303a201c403182110062008c1087fb30441fe8c0e87f70fec6074a3d9882303a517cc13182e315c60c468f8d1e3062346c68d18311a4e3498c088d17305c3458c0884cf099c604467d8f4618742f4867c8ce719cc60946ad8d5a305a2cec59d182d169e2d38c168b43305c2d08c128c0f181c60945a98b52303a2cfc59f181d021e0438c0280f701ec6014427884e300a03fc07f180500be607802f1805013e602804f180516d62da8c148cd730543358c128f0f1e1c60d443d887a305231ac63518290b766978c1484630cd4048861d0461093612682e105b90b6612682e1066a0b62516cc2b181d087e606821f180928ae6518c0881d3093407443f987f2303a1fbcc1107ee303a104c0590bd208223b1c7a30bd21a5c3b147658f460b8434b85e90ec9190e3218c148c83190460a463f8c7e30522f2c5e5182917862f08c128bbf177c60945e38bc630522eecc150bba304a514cc0b18e2304a1dfc7a305c2059c1df436f86de303218ec31d18150c7e18f8c0a860b0c1460543bd8f46059c19a83bc86370c6c60543038606302a1bbc37718190ede3d1833505c20eda0cac195180d06660cc8c0686e30dc460643098612302a1dac167066a0b841da43b98f46059c19a82e107710eee3d1833505c2059c1dd43218642302a0cdc19b180d0e8e6058c07074630321d6cc1b075a302a183c30718150dce1b98c0c86eb0dd460641a18342301a0d2c1a5180d068e0d18c06834f069c603419f833e301a3f9c7f318351e0660d8c150f0230623abcc130eae306a336c66d18351f6e3ed8c1a8acf306c2b38c108fc71f8c60d43b39836301c1d98c0a8cf319e460d4707983630643838c168ea3306c6098751182d1c5660d8c110e2a305a3a9cc1b0ea6305a38ccc1b0e3230423c2cc0d18361e1460c470f98361c3c6084667983630543338c128753306c1d48c0c944f306c6cf8c0a9443310c60d4a1f9826300c62c8c1a8cdf306c3378c1486670ccc60d40bf817e3012258cc19096230423c1cc1b0f0630623c7cc150f1e30623cacc150f2a30323c9cc0d0f2630620accc0d02b230122aec55d180d054e6038153180911062208c148ab7156c60d45598ab2304225bc6bd097a12da3b5c7a30d2e0b842f4876a8ed3)) (q (ReplayFast.packedGroup 6 0x38e11a8add01c6101e53e8171137d038e01c866f046a11ec020865304762b5c3f885d11a722b7456c8ae50a6a029c0718407114a23ec20a815b09fa2f44274441580722b6429a837f0eee1c945674407880e1454451888b0a9e101420a423580722b645728535093215a42ad853908c211b42378ad715d22b7c4a8808f080e1f5c310823515c2194c2e18663119a23e444688f70876025c53e811302b60e1460187788a7312642ad833314e2131224cc49915be11b429c8c4d0989023e4a8808f15ad14e624c8adf08da131429b8a70898b00e45ee449995ca1e9c57187ad15c21abc01c865915b22b9431087a715c614843d68ae1093213ac38d85b91b221cac3b185dc893300e42738bdd07b3120c24e42338af615f46c840c98c8a18fc2c84039819200e456f823307b22b742b2844f08ba14e462684e715d2254456d89bf15c205dc0b687ad144a29f457281130e4e13141c48498898b1e740ad8a1a87b3032401c8adf0f8a1efc3d98ae115c62b9435783d9098a0adc38e86de898b08cc064803915be1f1457089bf09ba2b6c24cc0fd15990f6611980c900722b7c3e28ae109ba2b6c2568710846708cc570849907b22b7224cc23315c200e4227845515d22b545e8848315b6130c4df408f944a018c045c08b000e023a119c499137d032e4588578819300e456f89bf04662b8424c833315ba1fc42a280cb15aa00ec2628453081225440c280c8898b26fc1198ae109320ccc06589ef090600e43f8854515ba2b5c23f8515098a05c40bd8a7d144a02a4277c11302b913161998add05622b7c2e184bb1699032e4df823315c212641998add00722b7c2e1844d08b20fdc56b8951046a061401b83c91142234441188cf0196104c33244998992132c56e845515a908ce01c823307b22b7422787d715d10f664df8039122624542a584c709822b540498adb08b22ba429f84830a4e254435784b50932061436c86e107b606940d385910226102c395851084672e941998add137e00e456f803b0466114c2048951030a06942a380c981920f262ab84ef0aa9032611a85c51142234441188cf0192112c331423395be171438787150d020ccc56e86f715ae2ba428a87370faa2b94299854f113e228447888d11112233c1fa83c90b661a7446a88f3114e15e42f5861f0cb900e6219845108ae116c56b8ad515ba0f6401c82bd0cde1f8c2eb8ae30be626fc26387150e1e1a042d78579115223d402fc4ad10fe0fb201cc3d908b6117c01c805f0a8a2b744a889bf030a06941198acd098a1b7407e8ada898b1e7c0a8838b197908ce1c4879f0dbd017e22b8ad508b62b741ec8a690072117c4a88ae50ee626fc0c281a502a2137456d80fd159a0e1465e403987b2116c56e845715aa114422f844105ba286c31b863d0c7229a44a88ad70072137456d4039894a12b456e8ae50f522b8c55f809514fa14cc119851515aa00e4489870b098a2b3436d86610aa2228446888230196018c02f8a25022614bc3b58315064a0a3c0b28a648cc306144df44c58e162b7457287a915c60a4c67b87290a4e1d8a1ecc45b15ba2b841ec86610cdd0f6622b8ad515c2116c56e84c507b227ba5a3cb470a9d0f6625284330b620f641f64c038d862b321ecc5b107b2116c32c843310fa220447988e71166230c380876d1663176c314470195c22b7432c8ae50f5e0af43f685d70b2a1cdc2fc46e78df21a0415e85d71a4d0f6622b8ad515c2171c22d8add098a114456b85150cb210cc1ec853f0dce0af42eb8701090612ea53ac8e711020fb2380c4a50e0216c447783ed11e2220444f88e70a9e230c29986288dcf129448989150f5e1eec5728ae30e4e1e5c37385b107da220447388c30c5217542eb8a2e87b3116c56e845715aa2b8426289ee80630f640d880309177001400780848d571aac2c846618f5e18e4572446b913a22ea234cad9137e11a40498a7508d211ac56f80d515b22b744df8093098e10e433087c516612f7656a8a7515b12e8632c866f057a175c2fd88b30cbf23cc45385b10af1170635d827301ed024e56a8add08221134232846315b2254456f8185006e069c091810d0a622b541fb809311a222842aa87c51741024e11a8823119e032406580930872009c63480710cbe203c2e088e710ea0f425e8c527164919862198add0a6226fc5e8866f15be0fdc2aa88a111a2233c5ee846501ba2b5c209865d8cba06ec3304bdd95ba14c42aa88a111a2233c4118433137e2f441fb83ef0cde2b7c4a881a7046a00dc09186610192032c0498c6897a319bc56f8add15aa11f423a85c50076131c06080d501ba10442aa8047113e23c444483f5004e2f360368bc380ee203a5d3c03505592e962748ad497471c9c3cd4ba189d22b825bbc7f900052d6e337847c969f0fb4596cb2d00052d362ab8b478e06227c47888ee966313745704b2d98ee1fe2592c49d0d5d2bee2a184b28cab016403d46538caa160c3294ae995be2b5c57185ed0c2d2a662568ada94eb0f8456d4a71890612ca536c49d0b4929a626389be8d2f045c18a852f027918761928a248b93227443c44f78d123722222c243047e1fca1e3c697078e2bea137cc1704de302214fcc19053e302219ac61d066a111214ecc1b18220a7460140b5981a02d460442e185c21a5c2e4407580ea300a15dcc091822) (ReplayFast.packedGroup 6 0x1ad40ab8b25050e0c5c18581ff043e0e42592c1af0d0a0a2c0e782b9040a27e414c810b164930b65fb8bff0f763002615c88d1165309e1498b64984709d409580f698431db43f64c1f8ea21c543f44c1d8ea21fa260dc61b0fc522a647a88a918913066354817a982f16945304c1582860e3a52dc8f30d02296a609c7750b5e36fc4558c2898231d4430b4c0f821a134a606c49718171a2c6c48a55091e09c4169851098133624017849714aa0082470c8f311c1301e0928c05821603c2601c8f3114e31225eecd7b11891316262825a97a309d409580ee90cb23cc4324ba5997e1f5a5d0c5df11112d36027815702620b2c0904b2584ea049c12d89f393e603ba574c76f0c512b961d1839095c3005c03e40e381c6232a56ec02518c52b6e13a8c8e938b022404381ed138a04ca56bca271a712b562ed8acd842a079a565c3a90fe121d643a880e953308ec0d248ab9186215647388aa8d6b0a5c34286b51186239c42a8c6a9043208443788cb185129a63a8817a94b7229c6df49158b4a00bc24b80210b22014448a4a2584e626fe0f68dce922f011c03549158bc61442489c685052e1d9e16387670db923ee65f88d491f31a2c6c485d90bd60afc16182831bb523de0b280e5023609c2477c145013d234624b8510919f14a404348cd8e9e05ea45fc74f0d7522e63a78612885f1d6c217817a916309cc0b0465d809a1972134cd8904e609ec1648268914b1d541d987f29147079c69f85f891431774517487591ce21d41e748238d121db43b98822913f1e442ee8a2f03520764335821b0c9d223647988be9117013c066812d010d22262498877891a1442416c6890e0e1e046e448238e0e3722400c1ed01111f9610882d9122d1f8e3a786168fbb07f40fb829e890b12146e447db829604023ecc0451aa91f5e2ed87788fab0afc12f85d91add1de60258c848eef0ea40d34767909235fc12f472b837e073c155472589ea296a38dc04f01111c16294849c8e0704cc05741ff83f207fc0ec4701809a08440f146e7858e1b762ec85ea84b3165434182c10e8233bc12c46d9809601ea332c4bf1691198e2a287ff1b12297c06486618e5e1e72318c73b06c918be31785730c61197601480028cab052c163804d0422097c0528c9d10a519160fd820103b10f364738875079918fe0a881a48c7b09e43ff85ca8c6f1a0c13c86a28c3f1c3c062861f16c9189630d86168c430b9c0f4461f852a1ffa30ec0e909f612722f9cda1104d17ae026821103d5171e47388748b8b0ef44f245c389f2126a2adc2150c65155e4f9825c8aab10ac04645538052166407a855187a6153e1fa882a8a730e8c0a881a08a6b09cc3f24531842a013428a8519993e029228bc3a3034d145615f85138bb608540f543a580060e9443844fd8cb218b2265c20f057e07b40f244c98afe33da263c6890e0e2d92262c85901ea130644e882c88d3200400144158b3200a41468d9d07a50fd64638876879304cc04542b18c36186211ac017010d05ee2d08610818b1c3c049c7850ddd01ee2ed8213058e07aa037c4a907cd00ee2ee85df0f3900de04780370fb21f5456e8ae1007613244df403b811e00dc3b387d9007200ec23a87d515c226fc1588adf0b8601bc44f88f111de1c0c26d8a988077023c01b87d515c226fc158876715be170c037889f11e223bc38288890fb2024c29583ef007627bc1fa8483094101be4df803915b2023c01b87d915ba14c41e4854f030a05c40bd85130a2a254453e8a2515ae044c32a4037937e01ec1998add00722b642988ae30a2e153c45088d11046227c47888ef111201bc3f982bd0cde2b84158803707de171c01d87050e060fd4340859508722e842088413142a11da01bcadd00722b6456a809307ee11c456b8413087225440c28037018901ee0378ae1137e132c2648ad515ba11842368ae880df023c3ed87dd15d2105404787db15d210443ee8add0dee1db401c8ad907de11f406083e107c62b6c2a086dd09721c5434089bf08d21b2c0bd88e9144a231c03d881100dd023e0478ad500722b641f184c5098208d456e808f15aa26fc263803915b22b9429a84dd15c21fc43f685c7056219bc15e87370c4a13f43808595116622e447988c7114e21843738579168e1a6428c8acb0602187227ec235098a130456e808f15aa26fc26384dd0fda149c57082b10b8e1d5435486b70e0a2b2c47780eb04ea23c45128a67113e04f41e444c5811e1312260cae5046a2b743d78ae1011e2b544df84c709b9126606a80ba88771c1c3f641bb89fa12e2071c84f03cd031e47988a70af1023e01c8ad915ca038c3108adf09320af411a8add08c62b5c28a8471011e254429a89bf030a154c0d288a111a2208c21d877509822b8426482b107ee2d1c20984390376031a260c2bd0fc62b8c4a889bf030a1c3c38384c10e822b6c09b83d8893300e456c8ae501c6188456f847112a208d456e87730cc2069421dc43902a1038e11a8add15ca038c3d987a90f5e2b7c5718ae108c611c404789bf0a5e13a42608adb09062c92071c3ef046a038c20ac093137d101e08b82da81c700e4337823508f6038c06e8ad715be2b7456c8ae50a6a14542a988a111a2233c32e841307ee1fc469c89bf09822b6c2418bd081c708d456e8415144a038c0898406882b08d456e817b137d)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c2218c0c8973162c3a885a104fe093434585b108660fbc22a844d08b2115c221817b0c2e160c2ea81ed00521ad425283e510fe23d442384b90e0e1aec3f4828300e61e1235ac7510b421a2c42a8707098e1aec13186b500dd21562d884a707ca21f44798825021a1ad445580f10012005c0258be68cc7220c463883710fa23cc4128d89021a329c33180ee8b17162c13f844314e11ad644188c7106e21f447988251b12043465380f50cc70a4c13984d88b17093413f8c43087e110c22b844d08aa16c421983ef0b16198c2eb865b095201bc42a88810d5e239c5b186b490ab196c2eb85b117d62f8c3d489a08cc70f043458d89092e123c3318c1702f61adc3a586af14aa2d8c42a84d88cc71a2c2ef8a550a221994254810d0ee61e74503458b88660fbc5a8827f049a310c21f844308ae1164226845508660fbc01486630c2e162c4ea861a8cc716843458d890d6e1d2c3ad86af14aa126c5b1866309b20f1451788558dd212a442a458b8b4230f43458d8902f6185c2c585df0cc6174420281cb007a00fc102804f010e00842948a548cc7162c2c186f316ca198c1524c45876e1e745d54c4384fe16c421983ef17e3129c1f2887d11e6223c4ccc6fd181d158e01485628f2f0a4c25146659b12266213fc24d0cca09fc5f88796964b1154226845908ae0fdc2cb8b248f2f1c5434585b108660fbc2d0875109b61254272802907d221f444088f311ce21c446183cf0822115c30887e90eda1e5a3d0c2a501890df66c487a106f909fe13f8bf187ee165c2d8843307de00a44f5427f889a093434586650e2a16843a884e50d760a1413f845908ae110c21f84010806185c60f8611088a177c5d081d90f4201540ab8035043e01f25f3c123010d2e962d0874f09d21aea332c6650929202640480029697143c3b448b591ea22d2332c44d0926136c2748457005209342d8843307de19941f489eb110215bc47388c316c618cc221843f0b2e1a2c6c4879702f61adc3a58a5509b2084c15247978b062d9461482a48ccb10cc1f786650bae196c5a546658ede139426d84e908ae168422186650e961e5c256885590aa2fb25b1c76d0ee60a943774b4b8b621dbc4d0c6291186239c44083e893330a94169827090f30e5c0d3485597ce1f145f7483590aa15e235ac8c30c5119963b786110bbe110c3cb84ad07232fb45f887bf17cd093612686b50eaa09d43a2875307de10cc22a844d08ae0e44145843f088616c4332848f07ba14445a582750866222c088812701e62094479887d00dd199621983ef0cc91ad61f7843308aa113422b8391049a0a2c2eb85b10d6a1a2456b827510f11ad61f7843308aa113422b8391049a0a2c2eb8459106a1ad42d28ad70e0e1fcc45286bb02220c6418b808b024a26644cf85ed13412b5e2d88685094e2d5c1f28883118e23a45b186f70d961db43ba8ad696c71fa43f9876d144e0a5c6524b5f84e620ac07a483587de10cc22a844d08ae0e44126828b08b216c413a88350b4a21e438387e90fe61aec3c28397057206c41608025025607d407b82f71052239c42f4879858a21e241ac3ef0866115422684570722093435ac28b0bae16c4014859716ae0f4c38388710fd223cc3b688350f090a2e2d885a10ea2184430b85890d6a09d416288790e0e1fcc35d82b9051521e634284a704ba0f9463b88528d6b1ad438387f3062e1aea35ac5b10d0a129c35a83e5144e220c3f98d39118e1bdc3b688e90d9511ae2cb8c3f082607d443c846b0bfd2d5e2538de11a6a0f925aac14d03452d4e0988086849b0fbc22a844d08b2115c1c8824d0866196c5a98b5107ba2d5c219802516a92d5e027808702660444504c54d14112d5608688ab127a016c4fb4b5388662d4432d85d70e7e09d425f84970d5e1adc3b48b5f16ae1c9c3d78b62897f09d45fa8b610d662ff425f87af1a91080e101887c96a316c4332c0290b2e27aa2c6c597187e104c43c846b0bed09361c8843f0886115c22c844d08aa16343a5874f0eb61abc35b8275049a0f7424785110cca2d2e012812b01ee2e94412466580aa0b1444580870a9a045c5a4424d84ea126c531850916a20b14126866516952d465a98b510f8a2d522c6c3ef08660e44617844308ae116422686170b1a186c01289d5809622ae596806e8b1b1684308858d0b16185c344827518860fe41fd848f11561acc254810d09662752455c4b31155310e61e8c4105161aec2e88405039600f401f8205009e008404384870a52126a145c1af051531060ea81d7080930f60e881d3080930c60148cb0985f16c434286fd0ede129c3658c8107c930661608b67852a095a0d8c28b035e06c438d4b5d824e312a1c8c3f708aa113422b839116ce165c22c8b5c96cf1c542d087510c22185c3f985890d7606bc15c828b062d0e4627483f708ae116422684550722165c5aec5b1164b00a4282439189b60e44201840107ee110c22b8459089a11542d8843307de00a4455874f04ea0fa42828cb510fd22ae2d086890c22185c35d85830bbe1bcc0d78b650f3a0aa4150828b03fd0e461fb85b108660e443b785d70b2e196c6f088ab0c510e4622b844d0722162460c43918ede100c20083f7087e110c22b844d08aa10cc01483910e961d3c35b879704ea2d9c5b187c516b90e462d086110c2e1aec2ef8ba10f2e) (ReplayFast.packedGroup 6 0xa54515426f858e09ba1efc3c107bd227e01c8ad8836706a40d941b9835606e2207c3c3081d212e6c48dda908f16e43c0882d0756129414983e70296221c41d81088ffb1a2c38587f9128208442ec804d11f2079c004801710011fe62dc82a5113d12e60fd85b3164910be6c48ddb09b20afc149835a83f7002c02d85dd0b4207ec22b842f097216e452f83c1078a126a25cc05b089a24740fd843307de16cc5f841fb8b42016c2ee800b0d16362413f85b910aa1c2c52f8a09001a006c1e183c5089a116422b840108060224043817b085e07ec100874b053e144408b827084ff12540e6c6d308660fbc2d9827f07d1002e369805b08660fbc0058beb039a12e43fc87fd11ea239c43f884907ce0fa425284a70b5a1a2445386e70f2233da0e6cbeb001607342d283c10da6016c21983ef005e125c22a844d08b2115c220843d091e211c34485b9009a212c53487890192144400c8b5294d30fbc21988a7096633da453c29300de220e44188c710fb20dc653484b84ea07c4162884b16ae0972423c3ef0b661a142538a3d096a21f443f888311e623d4463888f108e23a45f188a70eaa29a43b68787052e1b52534c6851a721fa451386f7052e1b42453c6fd099a1b2c2a687b70ee21ecc1d18ba890a719643f447e5853233b2005c1cd0b4a0f04369805b0bba214c2dc88a10352002c226845707f20fec466861502f608143a581cf0fc9002e0e683c100b6214c2dc88a10016125c00c8beb0bba1694216848f0562247422a88a708b2115c220843d0a9a021c0bd812d0e96144248ec66714d1229e0e6842d00b6214c2dc83c1114209d4453891c90a7016c2ee81cd0da610cc1f785b30d0a0fa443f88f50ff2214c25c85a5085a2b6c158c74f05612fae0e6849497c707c402685d91acd2f3e3338c1c94d3177453441cd8da60fbc0e68bcf17c52f9e10d81d897c7016c22684571199073636983ef039a2f3e2cb8a05805228121b4c39b06b50736369805b0bba115c22685a10c2a01340f6843307de0b144258b5706d1072e2ee844d187a073410281cb08092d5e2bb857518f207a2425c85310ae23d4463887f10960fa42b981e896a315dc12f4ad783da048c0454acd8aea097a517c04d0bb20b140f881e91ad6095a516c5b905260a5444fc79106cd1f962dc8689058a17742d08591035206ac0ec889f046e1f92504c53f0a8a3722466c5dd119927562e8872093431db43da8b2a930b0e7c18048f185062e92469c72d0ed1229e02d85dd0d6e115c0bd489b8f22193a440c52b0ed121562dc801d003e2282408c1f31b651b363b886cc8eff1d2c3ad85108ea7050c0a8810b02051b4e02d8a1a8d87176402582c71ae51af64638810839b074c0e682050d7916ee0d585bb03711a1e14c8ca686fb23cc4538cd8869f10441e7428b9af20f4202dc3ef00b63754226845908ae21fc47a87f905160df41fb84b90d0e375444088e71186206c43f88f5108e16c4219802f069e375444188c7106e21fc47a884709521ad626a865d8bae013410a865d03ce07c4099434f8d16362402685db042a144c0f380a50c660afc0f6834f14ca1adc30b46879baa220447388c310fe23d442385b108661a1c2eb84a71baa220c46388371102239c461887d11e6223c2d88433194e043426986c30ab51a1e02685db042a079c31981ed0ede3042278c4f10d0e226c47888d28b17052c65045638bae196c57444bf809a144a1f2c6fd0ede1b4a145c3ef00b6375443f88f5108e1fe443e88f3104a115c22c844d08aa10cc145868906fa16941fb83e50972162c2eb865d024612fc099811101e609cc2b187070eaa1aea2b1c1110cb6282225fcdd510fe23d442387f907ca12e42c585d70cba048c44088e71186206c429887d11e6216c41285b104ea07c407b80f30002044425f87070ac6085c16080a50c660d5412b44bf84ea175c2d8865b0e7e18a425f83010eda1abc595465d810e022c02281ed1599162e0268c1b058a144a2b1c7851595102e32d862885170fbc02d8dd510fe23d44298457089a11542d8843306fa0fdc617828b0bae2d5c656840a8973011c639440b985e1d5456b43e5804600bc023800286fb0fbc02d8dd504ff21fc47a87f90cb9093634284ad05321b5202dc44d04fe016c29f8a7082d7362426c827104e60afc17f405b82d6175c2c5827f0b6210cc1f7805b0e0e01bc440888311ce231c46188371866329c14986ef0eda1e141a8863280b705ac2eb858b04fe09343458d890b6210cc1f784a707ca21f443f888311e623d4463888f108e20dc1ee84b90ea61d143aa8563091e1adc2058459088610fc52a851106fa376c02a8a67179e261415f8a2d010e016c0f4456388660fbc2d8827f094e0f94126868b00460024017812b0cc512e6126827f0b1605ac21983ef0b62129c1f2887d11e60f7444188c7106e220447388c3111e175c24b840b0c66115422b8443087e04346198ca709a60d4414986f718161dfc3f4440b894e043465386c309a50f762cb856282d712e41eb84b90b161d442d0827f049a1a2c21983ef08161c1c35d83dd04e60a0c254806f021a21f444188f3118e2094447883701e6133c6198123025605ac0278675819a021a205c45708660fbc2d8827f094e0f9444188c7106e220447388c30972162c3a8824d02f6102c2ef8675194e)) (q (ReplayFast.packedGroup 6 0x21ec1ea4dbf804e01da6ddc225017d310e2bd8c429b73196423e4dab944e36aa6cbca151b2d36de3c88a270cde0ccc6d8c70f0fe136b606080dd028a02726d5c70f0fd9368e066819c9b43090c1034d9f8e761a926cec0c1017536562b284749b0f052404e4ce38b72338a32ac2950ca9361606080c31a1d1b3637c86cc9b030fc41e94d7b8ad211f265ac659196935ce37b86ba9adf33040f34d698752068a171c36105c60d8a6b3c6f70d9d35865d1881a9abf213c4764d5d828a030c04e4d598b2a1bfc39d869c9aaf165439d865b0bf135561f88c3e9aa3129c64d4d4f857e35360258d609a9311344194d4387da21fc43983d49a7f00cc0214d3b872e050c0d04d399b2219443b6820f06c534d64bd839706b134be0a3839d06c1349e0a3839d06b934763a883449a231bfc3534cef8b7233ba687c56508f9342e0a1814b01aa0692684c419081d29160a3839b0e7a2874522815f0a1e1d82683c70f066627ba682c70f0ace27ba681c0c1013933d60a5809c99df177452f4b5396a62122675c1e3007e083c10880bc99c71e442ee82dd1b2133862dc87910bba089432b4cdf8a02140c16d4cc380961764661807099b31dbc36546018c02335e5d188b6901f203c5d1c5c707a904b603481ed05ba01ac09684110466302c23a86170a762e8a667c43907b9331615e847c997b31ec6054cb7818232d6208847899671bc421083de995b0fc41e98ca59b46134a651c76d06b932863c3866f0ca5327e1f885b109520fac43f8c9910e633fc1e94c9d942a021a64bc41108ed324e06e808a991f1d0434e4c8b89a6223c69983ea991322343164c85918a24020b1c56508ed04ee0b18503027531f6029840e98f710441ea47198e32174a63cc6f90d3a0df446a4c758d3a31d446a4c7789ce11f263ac5b306f931ce43188bc98e30fd446d85c7116e1d0461c86a498d716e43ff82a50f221fe426e8cf698cf1e3c0af4c6386621362630c29b028e04225adc56916b531766878dd498b31d845544c57942a315616e8c51885211e2625c5dd0b72199c3c08d90989335b425f4c479092079a621c57d0cad30be2ee86670f0e364260bc04f1b05304664083ea981b11dc23e84110cb217dc06388b298170af45f8c33308e91dae11280ba8ecb1dac27c876497df19bc199847c97d7013404e4a0d8f0e283220ec41d14a615f41ef4be98bb2353a5d4c7811ac52e8621685a296ef1a0c13b8c8e96c71e1c565437b90960dec26c48ef808e030c47749498186056c0a4894896af1d042354b538b8e0f4a502c80910f60f4a44dc5b9113523d63c0864e8b9330fc2eb85c90fe923ce14c825a91cf216c17b48e58952119e08784669137083c108889a918f1a0c6ae48ab8f021c3c6e4489d87de002c44e8599140922a60268808913b0fbc0058599005210cc4f588478b62286a369c123180a04ca331cca9193e078a271c5b90f221fe427186908c8708841c6458b90c621ea22bc5b90d1a1e246e4444d8bb2334a1eec11f07d909fe3ba81ca839b12b42c541cb85361b5208fc8a910fd016e64c84be80170fbc21986d3023e011c01288ab07ee073408f800b0da6016c1f78433004e113422b827f039623342cb83dc83971b4c08f804707de04ac0e581f518d1072e219800b00b61b4c08f81cd089a115c13f85a10bba072a13fc027008e1a2c1f7870b0ff2211c001885b10e230fc2d088f10bba185442a812b073618440f687370971073608f86d300161a2c02d83ef086616cc1f4887f110e326441d827f088210f42268457039a16943218663050621bc3adc26b0d730a4c6534663804a21fc413812b100d190e012868b0bba2334308812b0eb61d2c52a86628397072c30a412d80d204b403544b985fa0c0415f8273109504b60f684110c29047e005868b0da6016c08f85b908b2110421e844d097200bc24b89410c86178c247851100a2299433280870586084409681170226052454444b9897207ec1f7859700520f7625486b8823f12e4005868b1b12016c1f78433094e0f9c699888f07ba0f042d2802f092e032422c8423088210f422b8455091e12d408f84cd8dee303a08fc68b099a1fa435b874514aa14444258117023e021a266c6fd099a2fa43d98bee90df0afc36e82c88ffb052c61943dd89720f740fd44b9892a12e4369805b001607ec0148459089a1ff2436c86f10d9218e4378862908722744214885913a22122bcc8c70af111a64638468918b231c462489391ce224a414c8e71051235e47388e4915f23d45bb48ad91ea235a439c8f510e5217647a885c904f23d4413400391e6000a2bcc8ad0af11fd6457857880071fd400149158782245214ec65b05391f563ea82c89347108c4d146c383e61b0a47bcd8911ed2c962f08ba0908b1294422460b8052182a1f2c5af07c92b660128c068c3f0a4c30f48f98dce23e23ecc7d9009d15ae3a0856a8563168415848f18d1623c22b1c5af0ac509362d9824c94d31dbc5b14a6580a22d4a134c27904d118c62ca863090471dd441148a18b7222822aac02f0aa929366c48a648dd700bc52640bd8bba1baa039c781017900fe2ed8072806300fc0184a2b8bb2325a4bfc7c712fd1fe63ff87f88ccb039433249418782305a416c5b9105909c66c4827084d7362413544d99b1213623d1c0570f45168e1e085a2914f) (ReplayFast.packedGroup 6 0x9562cb802904a90e1e1c08423059b07dc38d407f9c46042c6ce8897044a086410f8a15059a0e141bf8373071601fc25284a90dde1c4433e8c7680ff225c32d85b10bb21d4c41b883318fe35d441383eb0702165c1f885790cfe25a434183870e1600ac01683670b6e19f40ec8479050e104403f8a3e92d300a4526827301e90e1e2cb80290b6209563698254870300bc72242cd912e36747118a15044a196c2d8821f0432083c08585d9009e001c6c1801100660b3425284a91c8a00a44ca8123070e0b241c083790dde25a438880ff0cfa26d21c3c3871c8d26562cb85b1010e021420881ed0bf622cc45b888d0b8e18b41f083d0870f165c01484a9094a196c2d8820f0bb2265414786890e1625a41508387153f37242db81d903fa0a242bd81b292d30a3c385865b041e25a441b86ef118a27463b6862a932b16c408585d901fe26542bc8dcb10560f84077824f153d25a632d810b02020a3c38586ef06ea25a43448b650b6e19f24b4cb6f02e625a2147c029051d0b366ce804f112e388c50a8d8300222d3400382250cb616c410c820f021639142cb8e1d057e0b24166838106f209540918139062a0c341888089083627442bd857f19ee327c6ee49d18b2e274433f86830d76327c3854e1d809e360c0088e1d1c8f0a9471a4e1d8b2e001c2d8810b04aa048c70e4e0f8e160d9a12ac5d9009e021c042841103da17ec70788b31aa60df412a81069c3b00a42d8810b0bb2274435f899582160a4c12880ef104a2234315876d132a0e3a4e8c597005216c42ec85791c39265612a8251132a0c644e84e45884611e41ef859f0cf9388e44b8d9d0bb2013c2d984ad1c461d4c41b88c51c8a285405c80111c8e165c2bc867f0d021a1414182c91095391e02780b9000a35d4211871b08f20f7c0f686590b26169439d85f89c8b083c112876f1bed388e25685b31b3a013c44b85d9142a02ec6c1822500221dbc7148e231c730b241418e318d16212a6cece31024a225c0858d9d0286281e01285d903e6012c70c8805105620dc42680ef020207a41398293057e093c5034d9d912e00947218d9d1c71390e10782250bae39060f98e3f809638f6402884d03cd38e60128ce1112d38c644b85b31c7212b471880bb0ea638ee70c88369c73083c112876f0cb638de0f98e338096038a718c897004a04940608ce183e62f9e0258003101a01a244bce3102a2225c027861b026603340038084912f009402588af10fe38c40a883a3112e33842d880d5000e32cc7198ddb17cd001e00280071b0538ce1f88be69c63225c7178ba1009e186c2148a150e360014015802d1b0602e410c821f070a0e2c7198e309c6b1ffc1384e33894a12a437787130e220762718ce2f085200a430d804f0216285438d808b000a048c6c180f10c9a1d4a717c10b004a049470c8e1d905603c26b3c2a518ab0b24503c7ff04d5225e44b8a0701aa1daa503c897095a281c3a988371c32387462a4a078b66225c1128d67059212b408580bb140e1db470e883711d2041c70f8293050638b6345826a9c3b386450a4d679c521db4503c2dd0ca5225e50381511c3a0b242ed876f0b6612b444b8e1f0e9e1684141868b04d60d141498d669c3f1be434086ca912f12b43b785b311d223ac462889701aa02ec107862b0cb211f423c85650842043470f4e1d940e05441d1876f1c39387e37e83f109a5387612688eb198e1a1c06a8be78aca0692503c76f0b662f9c70f874f0b4238b416482830d16212c13586bb021612b400884dd140e0e2470e4e2d8ede38a2715c65908221f8a714c10b049a20e43f24e1f8b661dbc37c86811c3e23a425686ca9c3f176c34085b30af216645d08e19804a012c2344be78ede129c2a686fd02223864268888f11c22f9c1f2867f1c3d389e1648e25850609aa70cce191a95038e2ed80e30c55388e37c86810b2a1b2c2bc88e89c43165c24a4e1f8d0a0a0c14982c904d53876425826b002e0e1c05f4e1b809e03346c14e1991d6225c2684e178b2e0a2c4ba476b82a21daa70ac42901150a2e2cb88b3116e32fc2e3828a96a320dc4198d7519922d442fc4e138a421da21dcc3b9039e0eea708c1f11b79383e2fd88b31aa632fc08181430176083c0f24e0d8bd219f2705c1ed007d382620880869c0f05cc0b689e09b6b1a146da4e058b2e0f4a701c5dd0cce3642624cc4910ad33663bf8cd90a2138061f68c810d95320e64183ec9bff0a5c34284ad04be21646648cc711c6318412680d50ee22d6a6fec04b004e37ec6df857710921de26fdcdd718d937e629d84bc99b310940bd4be78dfa3362110ca4904422f9a40fc04d042a18b440f80a49bef196c31543658e6e0d943aa4a299ada0fd41e783d3082228a430c4df58f0a0eaa6f9c1f31b7e311a6f8cde508ce0e8a4dfc2bf137d37be29587629b0f011c0618d869bdb104c01383d48ad715ac34e4deb85720eda6f4c0c101ba05140514de7942a1c6a6f2c14b052a04226f1c0a51bc335f41af4ddf894a341a1b4c77306d1377625784b10a21376e25483ea9baf201442c47478eda1dbc3a387349ba71a0c25386fb11e60a6466488e30da137462cc83f113d5373e2cc8d809b6b0a5c2d884ad1b6a09fa6e5c5db0c5a11344604dc788460f7a6e2c0dd1b5a043c0a2881b19f2040a6e1c2950ecd370620980271012))) (q (q (ReplayFast.packedGroup 6 0xbc0a380cb0b7227fc50a84230afa1c6c0438a6508ee2ea4193831d073a1cec554853d02bd35462f187490e69032e2d98681030220ec065434d9c720e0403f8125069a281e09281470216281a1a6c04b03e616542ec85b30d0211340658d8d11c623fc40a884f069a35441a381e69b1b17640258d8d01950d3634085b303e600942ca85d90096032c0388069109e104406081e708f22fbc1a683390cb21cec37c87cc9c8b1a1414b825e890b38d403f44838906121271cc38100fe108416e8e391199390e163825c9c731bc45d083c11c6a33bc71bce3b030138d614a84a31c4b332c1464e238ef61e0c2884e1d831e062c2a580c108ed374e3b981598cb6056212ac2551081155e3418279058e155c07b41938326063c0608143000d260e4c188249af7196432d8d7a9b9715e442b828c9983104429ac5d70426012c0f98c9e87cb3304038438187ca14d425284a91a0e14d425483810aca035423e865908ee108c6e585b100fe1dcc0ac43818a6a12a41c083331c5e28542118476870301fc0a385350952372c1ce8dd3009e00bc50a8381084607dc0444dd3892a2b66092810b0bae374c3188d5700ca062c56c88409ba722dc56cc82915b1372e5d084211c5e058e06a81629b4738644154901859e09c2422c04b1852189e40488ca8a6b16c403f8845120214d46d180d50ad211dc23e86270845368e29a807f108a175c2d880b7106e23143268a15084611e46b9c65911c129260978b548c4f19640ac4535920201fc1f288451492169431380d50ad211dc23e84110846196429a46278b62042c05b8837106631fc6b6882707da189c326804f005e2854211871b010e07b40918d4701e129263b6890100fe0f9442289ff149203542b483b308ee11f420886590a6a10ee3aa843a8a6b0ecc2b480250eda175c2ca8d73106e20cc6ba88270bee1cdc3f6870f021a03c407a81230a6935ce1d985d70b621a6c39b85f7116634cc1f686271a93012c0f988a2949319344ffc02f1b8d240603f88450b621dcc32d8a490b4a1cec4ff8837120202dc06a8d73198b329c61986ff067a1f324ffc65b0ee6175c4ff4a4980fe211432d87730b62292406a8d49106e33146b9c56508ee05642114d498cb601fc3b985d70b6227fa662c07f07ca16c44228a4901aa196c3b985d7194e30cc149829502860d443ff80070c560f7c46084110846326445a86311a9e3892524c65b0ee6175c05b883713ff2314470c2130c55211603f8ba11966108432680d508ee001c2b281431c7630ca326c025024a301432680b68d371db41aa870f0ace1fb21aacca706aa30ca1f2c5b100fe12b414d869b07ca169434087eb04fe23ac6638c61194e159447043e580fe12b42d883e5108a0ccc4708cc711d609fc340849491c30a6c630810901aa0ecc0a181a4908b01fc1f284ad0d3616c424a87eb8cb6175c14d87750e76387c37c88e911d623844628cc711fa18ac08483410f990f9614d84ad0eea16c46538cc711d609fc12683e51aa21b3c33f82830eaa35ca34dc07f053612b43ba85b11742108434d8c0b092a387c3efce1911d11a6e01284ad021a329c35f8cc7024a23ac1f2899482b3084c71b40d18426176c068407f80fe289c0ac869b02a204cc0668cc48d3701fc524807f02b2368c34d8a150216165c01487df0286031441b83f506d51f7e2d8807f02b2368c34d8a150216165c0278a271b0602ec0088033006a083c10c87df13fe38e46a487850d121c1c6e587eb0fda15ec32c884506ce0de470e4dcb944e1e1434487070fd61aec33c8289050e07626a4c7e50d0a35224ffc59700520dac438837d0d021a0c54f47df8b62165c014875506d627fc4388dd3153d1a6e0ac802f00fe1a6c11287871886371a34dc10b1b9605640178da30bb2013c03f85b10fbe050c0628837106635d441384230e360f7c23c808703da164c2d28659024617e42bc869b01e5031661981030202129425682930189374e341837c8fbf16c40ac802f009e01fc5138d830176004401980350432108c38d83df08ee11e4043857f0b4a292c19987df06460c44425838f04f2374c1504dcb82b228526d2c4a90929303637a828c93ff165c2ec87370eaa1a041be8c0d11aa0ccc37d89fe9b4701fc0ac8d9d9442186c670c429057a185a662c5690345327e6b7807092d325a407b4c779c322f364158c04949308946504159804a38bc0a881591491294602581f317992926717807f132b15a406a8cc4912f048c0d042cb85920b2c0744499804a33821c3c5830af60af4210861084ab20a4078407f80fe05441d182550266368a12ac07f02a2225c01281599c86126203fc8971b3a1764027810b1c4601fc0ac87911492194c2be8659142a02ec05c8143000a371c014859704aa1d4c08084a50526294212ac837106635d441386d3010e02142088da482b301fc711810b112e36742ec804f0b62196c50a80bb017205640ab80050022004c0198035070e00a42cb8255094a12a454f899503ee021404484110da6153c1ea4a9f854a0b2471a49958b2e050c4ca829305420e2408088370af219fc341870b153d2dbe0fe8289036526562cb89950d121c2c3778b6509ea16dc33e8479083622224cac0290c7a1a0c07a8969835a032a12ac5970b6217643a98837106615e4413867f04aa0a94388c2c904e1) (ReplayFast.packedGroup 6 0x35d441383d506d6355c3698c138822210e0f6808a82c7094409687ff02c616e42ee82dd1b22210c141874f0b42215426c86df0d75210e1a6859902c60b740148bc507aa104423c80d51c5e28520b1c251025a1ffc1a685b102c60a0c3a785a10d761bdc38583f1095204346454163869a16640148bc507aa10444218dcf02c5210e1a680290b322f141ea841100fe051c305884318152f16438887b000606b402586d3142a2d4630d8e14908701fc1ce8773069a00a45a8810b0b32084c2ed85b107a60f541f08411108a18cc0278a150c36232423b80890116210c2a5812303252d4605b864d1066285430d8429104e27f6369808a8f33354c05b84a3094a309a0c0c0290b3227aa096c799025a060406a8b5a90731c544f7412d80fe1e640c0856901aa11f432c80d11186171c096418180fe060441b83f5025b1e641a6812d101f165c014836b07aa104c50a479f830220e413f4799895a01fc1a6812d05361e7c3cc80d50aca11dc2088597005227f46a980030212012c0a18ca28f3301fc1a6829b00521dc40c0883719f211a44348d2703c234ba26bc21316422ee411e822887231a0439d8c78825b09441a6807f09ae28843cc84d7072217741a6802900fe16644ca8b5117de302c0608a1508220494025880f02592d4601483f10df6129c6e781111949135e1c8834d00fe1dc426b8b51095a0b7406a88cd08fa10942b2855d07420fc424d8bc50a0e1e6a5a8c4d7072201fc16e88cd1c6e10a226bc3910b660d34014807f0b32135c5a888e907ea0f5420882dd01aa11e25a8c68116a1135e340807f0b66135c5a8c29b0d99135e03f8d9f11d50e4612885b3069a01fc1c88a2109ae1e6614185a1068a1e6438a44d78bb600a42cc8681018e21c46e78cbc872301fc3ba82510b660d3426b82830e9e16841a286f7072203543cf84e708ee10a4256829b1c3223a43674391869a01fc3ba848504a216cc26b85a10e9e0a0c1a282130f3e13742738717095a0e42471c5e100ae34221c8c39d16662eac1c8823d07791e7e03f834d0f330fc472844d78bb61dd401485990d02334c60980c711c621c470f83e107a512163cf85010f3109461a684851b6a37ec12884d7105a285433783a108f9135e26b8dfb0bb201fc163804f069a165c5a88133019a0a545aa856508fa11dc32c84111946050c69f8869116e17dc2fd81ed010a001405c820f06b21eac1b14d3f80522e8a651c565019a04cc0cf4b5580520fc42cd8ca696a3094426b8db500fe0d342cb848500520e7469f8b550cb22d425aac6890e1628b40a382c70216390c080820f19f2194c4348ca296a31a243858a2d028e0e74163810b1c8604041078837106633e42348cc910d2077412b835d16a209cc3b6873716a934fe0a3860a96ab310c35d42519bf60d3426b85971b6a12146ff87550e0e2854128856902660ecc23b81a316aa1fb420d814302a61dec3058888805700ac69f425180fe37ec1a684851b6a135c6ff8a15028e1c1c3aa85d70b62165c014821304a20ccc23e86591c9a1db431588c30b8e0daa726c213058e051c3f683971c870a542518d359a620d62128c2c70b2e00a41f8811107a621c443d8cbf10ca0df40d681e501e203d40f6812304e6094469a4dff89ae175c6fd807f0cb61dcc50a8dff02660a542d882c7042618ac46188cb19f221b4653835b06c615941cb8143034537fe3b985b1073a051c6ff4e2b9a62128a6ffc2c70426343e687835e9bf7135c1a6807f058e07cc02585d91bfe07a2687cbdd0c5517062eb865b0ee617ec615862a89af12142e084d70bba10a41584287850e1aea26bc5c10c36135c09980cd1c29135e03f85c10426186c242874f1b6a0d3416385db09ae28542148ce10562022c23b8773073a177c18c830d171228a629d879c89af16c43a785a10d1200a435d86f70e161c1c1f881110a9a1dcc26b888f112a22341fa862b1c560f3a2e0c34d005201fc0258dfb090a36d4721834d005216843a7807f058e28a42e08e4d106e035416e8295194e343a00dc01900362282726c577009635b40f5820f017928a62ee874f0b421a24412882b0dea28a43858a2d0d7609cc12b4e43809601fc1a6807b1bff36fc42445c18d12049407881110e1617026dac07f058e36d46ff4d9f998e0602514c02907e228a26c6c2c71c8912161a6802900fe166434182791b1a390c24280cd052a0a3442b86f507ea23546cf836a9c87186c721802910ae21641fa84c107aa03dc2088123142a022a1c0c3f10222154a1a6c34d07023932728c5b3053639264418dda9a17159c0d34d05891614421c0c3811c9236241e0807f004a012c6828d0b114238640f985d900ee20dc42481e903ce0d2c61984949b2b1dc437e86ce9a17341403f84951c320a6c43e4d05870239241a6807f1a16393c0f98d049a23165439d8d109a0b16542ec804b004a38640018077106e22cc42481e903ce0d2c1a38c3302121294682873b0bf217fc32c84111b29393e1e086f119dd342e1a6807f0b661a0470c829b095a20dc47486cd193604241d985671a1539261a68e491c9b013c725c1330dd5392603f8d8d1c8f0a5470c8837194e12526c6cd8d00fd38e62ec81e89b1b1a0c163827904ba2ea670c8856869b0d342d289ff1c7201fc5038e3700fd0d3671c83810bb201fc2ca834d009e)) (q (ReplayFast.packedGroup 6 0x315a12ac01505ba01fc0f7802511fe32dc5f34015825a01fc2d88015024604ac093804f142a10a44ca8479010e196400280070bb602e40a18151041e0e6c3b9826f1a1d038e10180f0802b16c403f85db002a084c16180e3142a10a423c86590cee0af41cd87731a1e050c0a380bb1c36064e01a822881c7084c01281ef009630dc1f2884d0822204c03480c108f2196415e877301c500562d8801501aa1e640c9842908ee152c2b2810d0952203c1f88d21099d064e00a80d502a202ec10787990052176c03f81ef1c7d005603f8015073e0af41c0807f002a0e7c085802503de38645f3883702e6031200ac12d00fe302c0278ba1142a10a4014847908ee19cc15e854b002a1a240c98665054a126404380050012001c05c837f04e1064e027810b04ea0b144688827105220fc42f819310020bda00ac04f021616843b78e2904aa063c0c981430112360c05d8603002a16fc5304c0b804a31da5e1c013002a22825aec0251c3220ac40349e1908227464148c0487cb30dc02581ef07c923fe0258bc300e123460858b5c8b17123c46844a785360dae25386ce82c704344f6412d80fe09ec09681630b2a0dac06a88ff03e21dac1618b5b1916162c63748ff825a01fc0b1836b01aa1d042eb85950b62322c43885c71a6622dc407856513c11f4e2ca841303ea31c41ea436b80fe058c3a0812d04f603540f889d10ed60b0c5ad839b18de217447f836b084611e423b86590a96159437f87d286d701fc09680d513a21dac161816303e209ec5ad8c6f10b632fc1b549d1825a03540b189d1009e00bc4ff84230b3e11e423b8089048619f42b449d180fe058c3a085d70b2a07c409680d51af617e403f812b004a22dc414898584f603da473c10d1a15058e096807f04f603544ca873d0f3200a42cc8163085211dc2b286ff114f0434353886381ea172e0d688de82c704b43cc859900fe265439e80d504f604ac0b1876b191607bc1cd887b10c60c020b1c12b0052035413d85cb0736058a2e5c12b02a207bc05d820f0bb6012c0f385cb10911e664ca80d500fe2e842108cb3025611dc00385650332065c0a8810d0736265a3cbce19105603da053c1a1014e069a31ac82501ed172e41480f68933148c09e4381942a31421b5c1f10586012c71c4163986e0b0c0f78cbf11cd04b603f812704f6042c09680290b3203bc415882707ea20fc1ea841102c60e640a38e1c82c70dac03f827b0216049c096802901de20a442f822502c632840f8874113090dae09680290b3201fc13d810b024e03bc41583f51aea058c01483d500fe104c50a8e1106d5058e09680290b3201fc13d810b024e03bc41583f507aa1044414885f0702302c39e839f06020bec0ef8468825b01fc13d812d0e82165403f81f1024e17640b185f90bfe196420884790182126450a4163824e058a1a6c82b104e35d441f818f0316152c06089e084a316a46d04163916e20a4646412d821601fc0938ba1004a386441580ee80ff01fc1a6802904a204b40b185970b960a0c2ec863501aa1e5c43885c7000622dc022804b02661e2c385856508fa11dc4f0865908221cdc2fd834503da01d46cb478b96aa182c453878a8f2f18d406a834d02c6165c014869b184d16ee11180350b751a6e0148d808c6b04b43cb85b904a2172c1a681630b2e1ffc03f81470c161c2c31a879910e118d6096879713a21e243c785cb04a20d340b1859700fe051c305870b140e2854027828300520f5434d84110e6e11e423b83450c6a157c03a840f14ca21da4e8c12d0b9609441a681630b2e01fc0a3860b0e161e5c2dc87ff1b9204b41a681630b2e01fc5038a1500520f5420883a108ed1e5e09685cb02c60d3403f85b10bae1e5c06a8213192e328c3aa8707076615a445287ed0cb22742651c5d70ee637da64bc8c30b8e165c01488c31a1a203c6134ad998f611da407c3f11bb51e5e09682510b960a0c1a681630b2e01fc0a3860b0e161e5c3aa83450af6203c4388d53016e128c252861e8f2f058c2eb85b1025a09442e582830ffe01fc3b9865b073a084c0a38d0f0c560afc461826b19f21e5a326c7730b6205622e5c34d02c6165c32685d90b9603545ad8c8b0e7621cc2e38891116e27842b283f10dfe12a460749e188fa11dc32c8cdc8b97058c128864d0bb20d342cb812d0ffe3624014807f028e042c503860b009e28545f7873b0d3621c443d8d53197e06b425180f50da60a4c13985cb114e09ac05784cb01711a6e03f834d02c6165c0a3860b04a204b45038a1517de0e7408585d90b721ffc01483d307aa104423c86590ce21a6c05b84a3094a0f841498b650e260ef44f0469b906e20cc6ba88270bf21b4c421464d869a058c2cb812d00fe16c42eb864d01aa322c43888730b8e22346a988ff116e2b641d9856908fa11dc32c84110bee1cdc34d88e095b31dcc32d873b198a2b643184c8b8052373c613c3d515b3159464b464d869a00a403f810b0c9a0f1c0c3815f101e21c443d8d53035a128c60280f5024a09cc0278a15114e360a407c34d101e058a326c64d00fe051c0b185d70b621dcc32d873b073a2b6450a8c2718f321c444688e0984f058c32d807f0ee6175c2d8834d0b2e00a41e983d507c210443148477111a152c47e87d08c9b058c2eb834d0b2e00a403f80b70c9a20dc4198a1507ea) (q (ReplayFast.packedGroup 6 0x175c2d88b7d095a1a041ee4b7d99ee1a4414986831b95117e01783f7091601fc21984950922175c3b68bf10b62117c5be8bef07da1ac469b4b7d87be16c43b6859300fe10cc2eb84ad0f0a13d432d873b0ec6102c46188350d060a945be80fd1421117e2d884330bae005c32c845f0c52021c04488c3118204540f68d0d116a03a46ab83ed095a1e825f8c3f700fe1514017848b07be167c2198017094a31345f7808908fe090c33e84bb0f092fbe06080dd142a13540a28837103a08540514be5848609240444b5d944e1d543f646cb8df21b2c35087a917c92d6e2ec8cd4969f17845294afb875229d606e81a493fb1a9446387370e76289c3c387ec8eaf1774333891d0c221d5c24e40c78b66031a4e9c5d70cbd272621c85b11baa343446182150bb618ca205c5d7081527062d88dd519ca18ca202c4391baa339431741c38782070c0e28404937b17746c84231846206fc116499b8cb218ba4cac469106d1b1e2eb84390b6208540f888ab109232fc64c8d0d106a22cc46083ed1b7a18cc25286c70f4120e6199883892d300a413c868312d118d6001863493271a0c41a49038eda18a2458ca75103522ae2eb804d042a07c40f343c98c360f22430c029104a21c462983d50246207e208808a8a27175c10a81f11c7901fe00a804d00fd12662cb83b580520f520c7c5b107c901fe00a8215076a01fc0148077115e206c00a85b1087202940a2849880ff01fc1da8015103e01342148015042a00a40018077104a20f440d88491b5a11e423b82bd0a96144c2b28127021605141cf818e8a2700a40868c5301ea0b9c289481f802a013403f861b0852005410a83b5005220060018077104a206c6d689fc80ff00541da80290cba01fa332c7ff0cc91fbe107862e8cbb011c03c850880ff0e641da865d002a011c01482150bb636fc03f88c31b0a19642d8862c8cbb00541da80470052197400183a3104a319232ec10d008e00a410a85db1b7e000c42488250a2a079c62980f503da048c45846018d06170640287f48933206446085d70b8200521dac3b50bae005410a83990c0200bc21184990b621e2c316881f1182051464c80dd0cb91e2e32c865b17e112663008015042a013408684990b6212a41f68dc519f621fc0a28c990cb9180600a8215009a175c2f4c02503e638f22e0c0a10c5a03046bd4509808e08543f743b5884200545d08047004a08541cc83b509321594061807e893312a42d88b4e876b005423b80c100fd0e6621c8014870309cc13d8e3086fb32c41bcc003104909b602680a0818b2614403407f814201dc40d4037808e07b403482150bb635ba00ac07f025a005401b812b024e013c06680c503e21dac47f8b5b0052165c39f81af0aca11dc23e84110cb218020d7c029021a1a6c3c5887b04e609b2062c07f002a031401b812b024e03346bd81af0b2e16c41f2856508ee10441da41af80fe00dc095812d11fd03162d880150bae01fc01b812b024e0334027812302a2386c05d80070022083c10c8087010a07c42088423040e35ec2cb81af0bf622cc65f837d03ca132c33f82c5109500de03f8015006e07c41c0812d018a0b0c50a837911fe2d6c2cb873f07360bf442f8861105235d4629856508ee11f4208865913350dee1078dd886f301fc0968015070200dc0f880c5142a0b0c1cc814711fe00a42cb860b17de1cfc17e89d110bd0d362dc88aa818b01fc00a80370702013c0968225018a1dac05c80bb021600440a183790052165c650873f073e17641a6837a818b0e0450a40378b620e0400a812d142a23fc2cb8037018a104423b856507cb203c4e4869a818b0e0450a8015006e35ec062812d11fe165c03f83b58bae07c46a0803e86ff30ac65140378702031450a8015025a23fc2cb807f0732042c0a3860b006e104423b86b10a960ccc0c7873f0ee6240a01bc0c5028e042c03f83990702013c50a8015025a23fc2cb80290bae00dc05c801103e20dfc42088b7031e17ec2a58db886ff042c67c882912ce09cc077403780fe04b400a83810b62031447f8597041e0e640f880370b8206fc0de81c1040e0ed201bc20f03e208a42e08239046e00da1bcc49707ca044c09e40c58702013c00a807f06f2104450a847908ee03140a88569000e02ec04482191c1903160858015025a0e0447f859700520de4208807f03e20dfc0a180c518090dfe50a847708f204b447f804f002a01fc00380bb010e022410c8523093217a4284867d09360cca1bcc07f002a0e040f8812d11fe165c0148a150bae0de46bd880086f307c450a804f02160de405c80bb0022050c062837b91a203bc345827306f50316412882b1aa635d46de80c486f307c450a821906f200240168007040e0dfc1c289bd0d1609c21bcc219021607c450a804f06f2360c0ab837f070a265410381af132609d471643798432042c00889c1040e06bc4c982750d16212c1bc84d89327274c04189929383042c4ca8d970a06142408b89bd0d16199425684bb138126f608582c51379265650a8d970e3614b409e48ff8b4a27fa1dac3b5006d23ce1b0835f05260afc138483f84ea0b0417b480199ae17ea3ccc275183119ce14d8cec87cb042c247849515f612a44ce4381802a04b41c0841316b90e0603f801503ea009447f42558d0a23ca00ac07f002a04ac12a4015802a) (ReplayFast.packedGroup 6 0x15342f6866f1369032e5d080cb0bae00bc1ef85a5016a005c2d882ff025a10e40a582170f1618b446188c9105232e44d180a502460004602822085ff0c8c2528433002202d45d0802f07be15ec2d280cb05fe16c42eb84910b3e16a42bf8017044238d40a380e5089212d42b3808903da07dc16581fd066a110c0af807c8acf280450a80df01b2366410b829f119618cc3b68cf6896b023404381ed03fa2852224c27b027a049c4d18c8d083b20a440d4221816a2e8401783df0b4a005c3758e4b024607c41104323886602d45d080cb0b62175c1f688871a1a366441d88c3053a351217fc29b0b5e1dd434084ad0f3e1fac64180dd0ace10cc23b40e9853a18a2065c02f0922121c1ef857f0af602d407480e501960a4c14d832309ba0d9c3c482ff1bb90c8e248802f19ee1e243c7851105ff10f420e42cb86220c8c13540cb805e0f7c2d28ba1016a005c06580870112048c0f685d9044204cc25188371ada12d2110c2c30e8209ec17f885b10be32fc4148d7901ed032e01780e901ca124424383df0b4a15fc2c98ba1016a088406085d90196062e09e80dc8197048c099810b028e128c27688371aa6000440e883d03160e7464a8015088e112406582ca844300bc5d080b5002e02340f68221094620dc6b685d9096b09b422cca1b00290b2e288878105a23542136c2111361088600b86ea8437052c0fec5d9042201346d38ca881d300bc1ef85a50afa15ec5d080b5003a005c0498a41052a38d40438767019902d600b802f008602d413687910b721a44074857d0afe086c67b82a90542292c04980d9010d03a601780b504da010c3c885b907ba1a4407483df03fa12a427482cb0dde23541498c0c83fb00bc1ef801704da010c3c880b50b721a440498087011a03a41ee81fb03fa116411042cb8d06165427484e504f227f2110c0170f2216e43488093010e010424482cb09d21bbc37982a1044112262dc85d10b9e1bcc6c842cb8f2211c450a846f05950f762d2868907be33dc6e483ef092a0a4c37b84a9021a33cc653426d81d2010c25685b307ba12241f783eb10fe221c699883b111e2d6c0058495186604340a184d3099e09b437b86fd0a9613543378aca89130f742d984ad01d2010c01783df0b2615ec2be85a50d020e44226887f07da11162198d6287bb16cc25680e9008600bc3b687870f1a1e541ee83df0b261694340873b0df2346470f43dd8b6612b400b801107820fbc1f58c7f11d2093470f8c0900160f662f28a52816b010c24480b50f221e5425d40b5816a136c05a848901d2010c00e802f07be12542c9857b0afa15fc62684dd07ba12ec29f812d1886083c2ec804d07b10f766358a4104f228b44fe8ce705190f6609686810b661fd465c8dad08ed02d6244802f096613cc05a8a6d07bd02d60218489096614fc2a1826d009a03a42ec8537094a005c01782cb0cb202d42c985a5188611c4337873b041e02240f688a285970134329820f1b8a11ea05ac02f07de010c24484b7096614fc2a1826d009a03a400b85cf07f611c40438093021a02d43fc86b3149e223c65f800305961a2c52642cb857e35e4165426d802e00446dd421b84362f9432741fb8b2a231c6738b76816b12240748043002e00bc05a83d9021a13cc29484b5011a021c3c887ff0ff21b9412086f7149e224445681fb059607f4526827d062e190c0ec41fb8b2a1d0413d86a681d3005c01780e9010e045437885290112186c09e80430782024c6778ba107de12b42d983eb10fe34cc63f88ad111e23a40fd8495133224720fdc487093a09ec34084db09d21394365866716c503a606e8ba100860fdc22c8a1511ca338c41b8c7f1479024e243811501d1010e0218ba101260fda05ac4870c39024e0498043090e005c017849d0a52023404381ed0c36030413d80b5104a205c50a8439042a09b205ac0c1021a32bc0798001024e033421c82151976351a049c043092a00445d081fb0952043424383ef0b620fac4438d331076223c61984d3099e050c37b854b012612dc2598793016a06e615e8c1c816b15343d789c91c35024e021849517420fbc00881fb095204342d883eb1a66223c26986f7110e20ec6538293099e121c00b83c1016a1a2c04986ef16ca1e4c27a858314a63022049c043092a2e841f7801103f612a408685b107d634cc44784d30dee121c443883b099e02d42a58ca705260fec1fc86f10dfa1d4415e85bf068a185c22281b91061010e0178043012623fc00583ef095216c41f5887f110e326441d8c3302860f7210fca151b0506e6254810d0372087c21c89fa8b7f30cc0a180110952005c2df80bf09aa2bea22fc5bd16c902d66538293002e1a1c07486ef022a1e142a686ea812702d402185d70b2a117c03f84a907de16c41f588871a6620ec4478ca7181e0a4c37b86fb0dfe024a22fc43308be039c00b802f093a14a40488c9c88bf1a0c2d884a91a360fb205ac489094a010c01780b507de16c46ed84b310fe221c29f8543193220ec1eec3dd01ba135450a43dd802e004435a8d82816b00bc0218489094a005c03f88ff086612745f788ce8087005c008802f07ee01fc1ef84330af615fc2d4859f0916117c1ee84a5189a137429f8bef0086021c044847f022a090c07480b509760d9a1eec45f005e0fdc1ef857f0af6164c03f8433092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d46468025024e024c5a649fd989a0b4c3b684e70ddd27de0088ae090ef1c9c3ce42d3831a0ccc2d7876f09ca005421982d30df21a042568e0085a7139400a8433031a0ccc4f48d0d11860b4c2d7876f18510b4e0c685af06661dbc272801513ee27ec41b84ad13d23434461843313fa21fc22e843f0bb618cc10782d300fa279402742d38abe15642b2801114a20b4c16a887694a31a2c13882930216041a4fec43318521d4a4fdcc7f13d127de0c683330ede09324d7c5a10a221dfc2ef8610849b27a4640824c831b06344d749e9895a16cc66d89dd07d9279602589e3804a22ba3cfc15115c9075e28781130f3d07560a68876839307240eb81d5039e1ffc14f811493c321fc43985668057033401549dd87de2726219801493871dc47228d7104991cce14b87710e6639124d7ca1b0e891b0602686e7109221346bf84730d82241a063c68b0c4a165406349a3883610f42f28c7c9333108c04949178b661a143fa490787ee23fa2f7c68304f200a42f740c78cfe1ffc37c80c71a2d24161fb89fe8bdf1a9402685ee919f1a0436648418b321a72365c029009a11a21c8c1450216030c483418d872206342a584ad120a159231dc21106c10e46272818d066616cc31d8ba1092a1e2c1c8463b831a00a4256804d08d220dc26a856488e700a4402418d8b720634385868908e61e4436544738aca04ec199839d031a1a2438581450b72152c08582110c76210441b8d5319f235b441e886908e6049c48b83610eda0d9c19888ce922f0a0c344829312ca09ac43788549083135417784a50526045231dc145052a0b1c69a82ee831b15940a283330a9606343c8839d0c76030c0c848019b0e35f46974191804a042c09289e1032118ee2b2818d0f2204ec3c481450abe0ccc312879f0c7610a43b1810b13711e7e1ce83b918b118ee312879102761e240a282110f3e0b7431d876315291e7e108862502760e740a2879f0ec62aa454a88c704720704113479f8422177430d86150de2186c014804d100106360c6879e8c4b1cdc39d873d05ba10a4312418d8aca16e42a58c4d01860514012810b024a063441e88411aa620a417780ef052609e43ff8cf6920f04940c649058186051408581251b2613523cfcc4d0f3d233e4d288c713551e7e273879e918f08e41de479f8abe16e430e86f30fd61e7c4ff47eb88aa11b46c844f78e1613da3f3c5d911451eee16387e68cc707b4026861b04220b0c331479f9b921a3c2504795852a10523c6c14b1b120b1c32a8ca90aee206464c85ea8f0f15ec3c3478b8b2a38823c3c57d0c9d1df60928025122d0f9e25283e68e93166452d474589ca0052399ccc910ce0d72382c5e30efa1d2434982d10e691b8e63985f88dab223431446cb989a3722360c2c70d6b1a0c343c27904b919d60f681fd0c35190e30886190cb207b41098e328c3b15ec2bf8dc88c071bc430845f58d1e14422e8c5b3095a0fac6968c608b7f16cc256829b18221b522c3c6ef16ea2dc43608b6c8b070a4c14d86ee8acf166429fc02907a5149e50889f7138617d430b44b7919618ca25ac3b3034506ee0dd84b6890f165464744498c06181c2c8428b85162fa21eec5b305360fac64086ce87b714bc3b1409587de0fc404a83db11fe088671d8ca6812b0fc41f7804d0532088447f83dd1c3200942088421106e01dc2ec81f314a230cc424809503cd0886340829b05260fc41f785b3095601342248ba113fe17645ad85950af621fc41988350af2333c1f688e51866212446d82a30136050c6ac822088930a6414d82930b6612ac70c8025105620dc4748caf15ba30cc6a5827b02861db416483a3071d0f762d2868b11fe009408683df1c322d7c2e643db8b6612ac64d832391d6331c65342ff8bba19640684221875230bc3c385d91a020e3a103c093005e0f040108207095200bc2c085871b120f7c1f780dd010e0224091813303da09d416280f3104a06b441486f51132217c3cc825504ae097426784d305ee0a4c34187c91be9081e01783c101260084254890714e214fc2a18905028a087a096c1330ce9032e09181270ce9024e065809307ed04562dc8b648127032c1ed83ef016a007400b802f07820bfc0438089024608840f684a9012604343458115025a20dc4198d6d18fe209c07882070b22084469e42078b5a376a08ac017019600bc17f80870442002c0088d83028602e410780b50112043425481ed02460f6c24381150536041441b8833107635b441388ed01e236540008d4703ce17643ab4115802e032c01782ff010e088400580111b0602e405a808901261a2c08684a9022a0f6c2438207058604cc14183270596057c1a285430a921b8c1ee4207828608dc0f683c1040e0a4c19a810519de34ac1bd42078d1614a41e082cb027a065c0ca82070d661c1c135839b05b61ccc4f186e114bd081e103839b13d227744f287bb0f5e0b6c39687311431081e34582070d6e1d1416d826a840f0d143f682851c46081c5a742ff942a12a406080b5029604b441b881d04222faa051c217014504b60a5810d0205032e05a8017005e2e841ef85a5019604b4110808d03da0bfc21c821a85ff005c01783df0b4a032c64e8221890e1c12096c0cb005e121c1ef85a5174202d400b849d09e613ec294851d0a4e11640a581650dd604344d989af1372) (ReplayFast.packedGroup 6 0x22c0618215011624fc4a7806712b10c0630b861b042a030c4b087a712c508ae11586170c360854061895c84570c8418f808b018625dc4a1806712a505a60c68055042a0634199865b00ea059c1b982d300aa15642b2895d139a05dc2778a3682cf063403a845b05a601542b2833302ce083c1ba836d060205a42eb85950e76196c115804d1a92228c0f6808b06420c646008b610ede296a115c73b0eca2adc4c6816d142105a60b38239031a01540b4822a836f15fc30886150e521d8418f41698602059c11c807506da0dd40c6845b05a6159419981c5038206dc1df84df02d215fc308831f0c2905a61998167047215940e083bf036e0714180807506da0dd40c6845b05a601541b883670ede1be44c88abb018605a430d8a770642185a26fc0550ab2063419985890bc20dc41b3876f0df2264455d809708962f821b8c33309c21c7467b430182ce08e403a818d08b60b4c02a856506660c042d0822b03820efc3a787e302f60c5c2c484e70d750c0603a816704720db41ba818d0666196c03a82d300aa159411581b7028a2ae43b786891c1d059e0c6807505a601542b28333042a059c32d895d152205b44e64167831a015410a830100ea0b4c2b2833302ce137c1b884e50ede1c2c0a28a910f5a2a4a272c145152d137e2d08055009a063410a85db00ea116c169855f0ab20e543b684df09ca079c0f687e30c2e1854162874b0b12178452a827089cb0154026818d042a21344278cb91196198427284390141198602a818d0a4f013410a84eb88720292272c2150bb6025c67e44df842a176c25f8a8912aa213c04b88cb19f9059e0c6807508b60b4c02a855f0aca0ccc15f84bf197e216c0b383050fc5059e2d084df02f6185c2c4816705721c5c35d44df857e0e5c39b84df09ca0bf40f7808b022e04f2272c1230252022a26fc39703da29b2180c18d00aa08540c6807505a601542af856506660514180446d8e76196c59e445b88c2113c03f4301928a030c548865b08520c0422d808b06421d84393872d0bbe1ca454b839515121d1c16282a488b7186c3b081670e4e1cb415a839486032a5430b873d0c350b4e236845b00fd08be21c8a8c82b310e45974075866606342b2805500ea04ec0ac407580aa15940a48333031a0e7410b85590f3a143c0ad807504622a2a03ac149042e01d40ebc10b134905660a48773073a085c5558a9700eb231c11c81c1045d01562ac818d06660b4c02a870b00ea056462681d682b3159403a814705a601543858159032227f42ac818d0666139408583010f3a1c9c287817b02be196c4da4301866606343b9839d142e27b450987b907721ac43a78a1885f70b1c14141d78cc21bca03ac565066601d41cf81d7032205644fe855f031a042c17d865b13ce137c11f808b0a4e2d2c09e42fb8aca01d4093819100aa12540148333073e075c0ac89fd05a6157c18081ed0116185c09e87370cca09d446882c51052217c17d43018aca01d4093819100aa1254014810b06660e7c16989fd0ab213ac13980ef1052217c18082f70e6e0b140bd8665164913ae02a85a10aca049c0c8849500520ccc1cf82d30e161a244fe855f0ab21aec39b84e5091a03c400a8829087e217c4d7830104ea199226fc565024e0ccc1cf89fd05a6157c4f383bf0572275c4cf82750cca04f203ac1d7032201540ac89fd05a6159460d810b009e1c2c344818d0666196c26f8123010e022c49e817d13ce0c5c18f80750d75137e0c683330cb6042c385868909be267c507893d0f621ef40b98a13142226d41928315071209ac4eb89df049e276226fc10b13ce267c190831d0a4d075e717856480ab0b4c2b281d70526015415284df02160a340928279004a27ca26fc1d705a601541528683052606342d8828d10ae176c2bc85930b3224120acc46f08ba005202ac1910aca0ccc0a3839d02b201520c8c461089e00520acc54b0182064450a4055866615640c6856513b6057c287879d0232044c3b9839d03ae27f41698055016605641098b2082b30ad41dc83bd0e5608fc3ff89a90116281c30b4055866615640c6856513b6057c287879d00aa044c3b9839d03ae27f416985b1002a137c27586f30c3a291415a8745077a02e411f88bb02b21852522c9ed12e605dc52349fd88da116c00a49db83ae0b4c2ac8565031a0ccc272801508ba116c3b9839d028e276c5528aab0dbe1e7455387270f722aa24edc147056a0ee43a283bd13ee1cac11f87ff1352185c39d865b156d26a618d830910951d1615a88c683af1d14199818d13fa1dcc2b281470ab2294c0eb89a902be143c3ce89da83af294c22a845d089e116c199818d13fa1dcc2b2814705a6157c2ac82950ffe075c480815f136a26ec358879d0076141c39384a10c052406072890083af051c39e83b9024e29140eb813c94a7042c2b24a518e621e724fec565021629442cc89fd05a600a452d855307de294a52dc27304f609e462a4a53802a1174227845b0866063416985b10abe159419980f5104a20a4446885f0816294c2bb867f0d0618cc001866503c207740258a5b0c360e7c39e8a6d824e0bf252dc2bb0e35294e2d88c0294a327f40c685b106660fdc00a8433089e2944412882b111a102c70c85a294a30fdc00a844f087e0b4c2af85590aca139c626848b0dde13d4288866504f2)) (q (ReplayFast.packedGroup 6 0x19dc02a877307360b0c0e8823b046e08c41488b89170a2b3c3df81ef170e10a43fd872708861e72148c39b0ee6337c5288bb9011e1efc0f78bbf03ff10a4396840701150746161839b04261dcc5908b07025f337c528405583a607440e781bf0bba19ac02a821d01ae286c05e86530ca202ec2bd82910f361cc439386130c2207fc11f819107360b0c5c28b830f7e2e1a02ac12f0736084402a824501be08ec12081ef157d015609782c3073608440268565047208dc02a842903de023c0f1814b0eda3264433835e80ab177433588ef05860e6c30b86150b42168c56781ef011614bc02a872704660cfc44e893d006d168e30b872d05b613ec02a4565825e0b0c1cd8211009a19ac2ee81d303a2073c0df85650496255c58381ed0c8a05cc0f18cbf10b6168c589806305fa1cdc39e817a8b4719ac58d891b03a6073c307860d163e33bc3df87b916322c7439080368acb04bc16182110cd617741dc823f0b4607bc4a78abd0aca143c27d811b022e015453d80971586113c0cf45a38bba10a430a808b0af6066c3a3412f8cd607e409785a30852037c30b824b0642022a2d1c12f0bba07e433585a3006e1cac24f88ee8b4708ec0fc866b0bba10a423d833f88521c5a097c8b9047208ec2ee81f90cd61cac10888ef004e23d444e84330c9610f422086490b4624f401b8717084a0cfc1b780c30bea00e4493892917722ecc03087bf148e04bc5df45f58db61f2c3e1893515ea30044998061065218242fa8a728db724c4578892f17ee01843e08a6f17f604be09783290c1214443478590867f17743d687a70f560cfc3db87b516f224ac5fa892d0db618242c847a7804e177439580390f5e24845d6896d0f4e01845d886090aae33ba3d7c7a90f66248c492896f176e030c03083290c12290c2fac591025e17d23d6c9a10f5a2ed43d98bae8f5b1ebc3d68bac927b074c0e786ff0e460fc45cd8bcb0f6a2f1a2d1c7710b4616cc6e88036926f13a423e48f58bba19ac0fc88ef117208ec395849f0b32009c01b847d08f60fbc20883d110e2009c40148ef88421bc430a48c784722a6245cc1f90cd61f4c1088d8713ca206241ec83d16321f1458d483d8f921f1c59a47d381c20ebc1254745839e06fc3a247b188fe091407081290292056c50e47478e2e19423a2c4ad055a0a6c0a58a9a8e57168445c4729977a08e45a145a383a6073c38e86f90b451c5e23f8615113a1bc2362c44b083211fc330c89d07ed174e0e981cf0dfe1c8c2d1cbff17f22d0c3e5823917790dbe2d1823b047208f41b789728b472cec4b18249048a2cfc3e58b208b1f074c0e787230dfe264411d8b428b0f185c18a808a8b0b00dc210844f08c210e41f88bc08a8f1cc451442918a92151c3294135873604d41dc8b190496084406741358586036c0e781c7085211fc045861708f6002c09a827b0ec20a443968b488acb177416d872d0e621e1c309455f82de09c22acccf706ce12cc38744b5826612d228cc433195113be09981a289cf366c35344e5805e1c6a270c133034d137e2eb804d042a079c45581ed02660212237c0370e2a11ba051c14b014511be51387f288ab00bc0498020881b168414188be877f00945e843a793d20e464f2887e870b148c25e43739bc202721b8c37112da25bc3df897086e30dc43e587c313190dc64c387c113110dbe4c587cb131d0db6042846501190cce20085d2860316e433388f485b3009c3e942d78dfe1c8c5dd823f15ed0b4e10785d913610aee1f784111c2e108a0dbc7ff1095063637b86ff0ad22b2a0c1c3c11496297a0bcc41108f505ce16b850f05b105be15f8d77059105b6014846882d300dc1d381a482cf013456a415d8b7a16dc0ec40758bb627944608628808300f402080b880ab185430b87610b4100de0c6856500aa01d40b3815d006e0fbc22a8dd5110e366410a8439009a149c70380a0806f063403a845b05a601542ac856502d205b401b817302da05a40c6807500fe059c22d82d300aa157c2ac85930afe16840b7861b011604c42ed808b024616c42258969081a0aec044416f80aa063403a807f086615942a588ef102e20f41c8403780fe00dc30d816e82e705b40c6807500fe116c16980550ab215942d186f1006f030c0928025006e05be30a85e1089505b60c683330cb6063403a816702ba0b4c02a85590aca0ccc2738c4d02da05cc49e816f02f2252c277894282e7060c0b98215136a2734507838b0f62284a0b6c96f13ce05b410a8aa516360e2c1c28bb90ede1bba0b4c18d00ea01fc21981b702d2063402a821500ea15942738c4d0dde0a940a282c5009a08ae28c84be82d306dc0c680550aca05a410a8333073e01d40b3815d0ede2c842738c4d13da2ef45d5816d0d8a2aac1c28586836f06dc0c680550aca0ccc1cf807502ce05740a2810b135506de0c680550aca0854199839f00ea059c0ae838907162bf462689c701fa2c5a0b4c56506660e7c0c6807502ce0574085893682cf11bc22e807e82bb0ccc0c6856500aa01d4169845b02ce0dcc1bb8169045636bc2af821502ba16142c4857f0b1e06dc3448a610ede0b14588415d831a01540b482150666159403a82d308b6059c1b98377045636bc1b7855906021dbc58882c504e204640ae430186e636bc0ae866502260b140938a30845708ac1808321063e) (ReplayFast.packedGroup 6 0x2a2c58a82490176025c4ab418780c202cc01d80310cb629443ce850f0e4e084c0e88187037e1cec0fc824706560bec58341f982be051c54841bf837e2c7a0e8c0310cb6074439f81bf848e2cf20c3c3af065e2afc0bac1f302650186059803b00620e5c1ce839b01c2061c09a8a510f3a018439787270246084c01281f31ba614d455e81f9158d04d61ce8397090a14042a4853b0a8a068c05d821702b21f243e18175152a04d45494175842e0cf44af86df08722bfa0acc0bb12b62a3c04b8b28816700ec11d823902ea0e741cd8159006200ec11d8239047a02cc0918025037e29443ce872f0e4e07fa148c39d15a22bcc19d87c31506065c57541ff8cb607cc6e9853515a22bcc0fcc5ad08260b1c39d8940837f08f411d853b0a8a330423d4175806200ec11d8239047a02cc32d81f315bd02ce32d818712de06fc0fc813301662edc39d817514a22e1417d832a82eb152429d8aa502ea2eb2059c0b30e4e2eb43ce81750a922a920fcc73f176e1c9c2978768837f061c56f8a43117606fc528806105d62e120dfc5490a76151455281a30292305a0c3c39d073601640acc061014f152429d81a280c329443ce80558e4e0cba01dc7730062196c01d8055047608e411b823d17aa263c57a8bb900ca0164045405580761dcc018865b00aa029c0ac8061011601640c38217167e091c590418789ca0fc461e8bc9048e2e720acc7730062196c1218213167d018603080310cb61dcc0538213159201944b140a781ae092410b8b3e80c300ec3b98213164d015601d87730062196c01b8055048e090c12480a702b22b9c5e98b27173e25e403081f506721f0c52b8b8b062a2f6a0acc0a70062196c3b9803b00aa092401b85d708260fdc24a8477086605646ab88b30b621b520acc1f30061029e018865b0ee600ec02a82490486091c0df80a6826b0f6c35740a78116135c02cc39d073604ca02ac037167e085c06b847f0cc211ea01dc2130ee600c432d803b167e118c2288159002900ee3b980310cb608ec11c8237047a263c57a8bb9073a01540c88461089e00ec5ef8059012e2ae202cc037032e29cc50980610986108c1d08bec80ab1dcc11c80310cb608f45dc839b073a08dc57a81f3046204cc053403b964608f45e4403180aa19dc0188037007607e402c853b0f3a02cc27c8617097a064411887d280b300c402a877300b216140c84059807607e401880370cee0154109877303a6073c3f1858f0e461bfc0608af917b21ca4032839d079100ee018867700aa1dcc1cd82c3007608ec11c82370462064430b805903de022c0598b89025f1cb420340b38a7621da02cc08f0a8e2b3a01dc2c300620154109877303a208fc12283b90aba066c70a81ef157a294456440318cee01541098773006208e411f824500760dbc59d8ac9167e1efc5a28059058607bc0ff8b1080b308e41d7832102fe28ea01dc031048a08fc11c867700aa084c01d83af016602fc02c82c7025e2b12059ca51015a15242a280bb018605244a24059806200ec1d78055090a091411f82390cee084c05f82c70ffe04bc4ad80b3084a10a40308059146904be24287ff025e185c2128429026a016618c8a6700b104d60928a370f7e28e2097c4850ffe1dcc1948321063626a43ce826b0022005c05785490526200403e40bf96122c2c4aa87bf02fe2c3c1908a30807700c4122823f047219dc02a8213058600ec0978abd161607bc3df842901162c3c23d847f0a5e1c9c3b0800a807701541098ac503de04d2018c0550ee600c401d839b05862ecc0978b82807700c433b805504261dcc0fc80b3082210842148027017e08c401d8bb317ee1f045fd874f0b32159201dc0550cee00c40fc80b3084210940c3803b0f3a17d4395418780aa084c33b803103f202fc11d8549034a0e740a38aa2817f2c641ce87d2816707e433b805504261dcc30b80b306521e742a4854508f6035c11d80e102922a3a018c67700aa084c1488031057e061c242873114a2140c2a4854505be02fc23d80d7047603840a4839d151502fe0fc867700aa084c3b985db082210842148027009607ac424884f1932171c4658867017e1f2c6e640bf8ffe084c05f842f05060d262cc83d4830f00c415f829103f219dc02a82130ee6176c1b780c1015a012c0f58849109e171c46580b30822108401383d50ada1664315874f0f961efc5df40b386de03040fc86770fc611ec23f85d30cc102b6214858680630a440fc867700aa084c3b981d3039e061c1b780c1049608c41a48bb912522e2449387c50f7e0b1c5de8bbf0eba0ca43a7871d0ffe02b40188153030a27b2056c0c1155605d40d240318166238c23e847b14aa10a4056803110950d2602a82310ee6084c1b780c10cee1f2c3e18b2b172e300419d874f1572174c0598936830f0a440fc867700aa18242a48187073a231c3e9418780aa19dc14881f90c1215142a48485042602fc1a48b1b170a08ec163847b0ffe212c210818705050d2602a8677052207e430485490a8a02fc24282130f8a1efc1a4860d058e2c1c54e823b12d605d4463460d8ffe09c442586df064a2c74553823b028e068a05fc2130022005c30687d31516052405f460d802e004411d82311b050d265548bbb170e0d2436f8b728c1300ec3ce88ef0e5613e42fac507094115965e283d48523))) (q (q (ReplayFast.packedGroup 6 0x2fc064803b006208ec11e821d0c82191c2ec804d012e0e6c0638017003a01540918059026e07cc01281e710922134686881300e21044209847b08f2103c51e853b0f1229545208dc280ab031c04b839b0076087402680310bb2191c320823d047208ec064805d015e07cc0f38cbf1166015408c85d9009a07cc0f3884919f211ec3fe803680ab1cc402a41198822007c00e85d90232047416f826704ca16444bd859318b50466208832f02c21cdc29585ff0ec6164c35540c7812e0e6c018803b0bb2087411c823b00ba031c36e88f904da0afc0f9805901160cbc3938dee818f025c01888490b8e031c0f98059006208ec02e808b022f104424c8422818f213440980970076087402686470c8208f411c823b017e032406381170a76068c0918059004a05e4038411780ba046c4268813109233e41cd804d019200c43cd8119033a048c02c8117061a009416f80710ffe104420984d908f21ae41fb4119806204640ce839b0246016419283db004a1a24038884b08260b1c1e085a51222164208cc39b0231046e1cd87310e4e046619782910f822b4c19d8a84818f025c1cd823d047202fc02e8549018e1e6c3988727065e065c14887cb0f822bba063c549028632644338097073600ec10e80310c8e190411e8239019201743c480c7058e0a5469c40c782ca13ec08d8113065e05843b18282812f00ec10e804d0062176411c823b00ba1db4063889f12a2079c04b8c9914fa219c2a4816506be0d8408c82c705361ffc47940c78076087411c823b017e017401881f103e604cc04580af0846069c2cb80370d3621c424f8cbf11f102fe02e803b00620e7405f823b04720874063815903e205241ce805d03f2088409d8aa3128e06144d54159829204ec53e40c783e6030c4a840bf873a017401d8031017e2afc338824b03e6037a05fc0c900ba00ec0188245048e02fc06383570ca217540f9804b129e079c0618849002a171c67c83ef187e30d41fb40c7817e00c412382450192017401d822108f611f406381ff08620fdc2a681f31589031e11084ff0a9210c40ac854d07ed02fe12383b9048a032402e876d007607e4110847b08fa104421183ef017e05dc2a485410f1e1d1405940bf8062165c01d85d9048e0ee41228307063202fc01482c707a2031c438826b10ca0a4c6974177848a091c1dc805d03f208840e880af049205dc3df817e8493017412283b90062091c0fc82210e4e0c2418d87630f3602fc34482c7109505fe4b0817f147105de110895b146a05dc4e542219bf200da0fcc4270272022a0e8c95d166a06144e640c980ba00ec31c864b0192074412581f904420ebc1cb854508661db450d804d029232a46f1881d057e0b1c43582490d261e6c3ff4249872e0d8414988f304d60c64057422180760324325805d00621cfc0f882c3158e2af4393876909f60b6a0fcc05d0076192c31c81d104960e5c06485450062286c0fc83af0e7e07d45638727037e1d943b4800b09f614ac29787b083f3030c0f9894e83a3017401880df03e6091401c839d01c1032601d81d080c30524061815b1295017601d80310482090c02e806103f207dc10882c314360322106c7271101032623d82bb08f9018602e8061046e08fc1218241007600c40e981cf038e2c6c48d8b19123220f43df8b1d163e1c9c10680c908f614ac3b186ae81931104064879b0dad083635685ab0e461d8c1fb852b08fd07e601d82111436090411b821101660174121803b08f607fc29281f883ff142c2f2879b0b7219420fcc24300ba0904018847b0422005421883d680bb018411b823f007600c402e818703ee1cfc0df8b1f03a3084450d41bf8e4e384a0c3c237047e090c120803b0062071c1068a1b04222c6c4ab844f037d017601885d900c208dc11f824103da1db40c3804d04da08444248c99162a255c433809706be2a2c16181f70186065c519805d00ed061e29d8037046e090405d8187009e02e40028191010e0e140cb41878062071c1068061046e08fc12182410322061c58d8957037f2c4c2f68063163e0c9c5194187806217640f68037009608841a381e9004a01e209ac9e3106501860f68031073607dc2ec804b00c20ce41a081e9109233e409a8c33006d04d61cd806106720e7411f8243048204d419381a6826b04d418881a6826b04d45c787c1172504d63e187cb172902ce2a485450175029e1cd839d0e4e0c9c3cd8549034501861cd839d047e09040598727064e0184053879a80c30e6c059831300c21f1c3e58237026a2cdc58486df066e2c0209ac39b01660c4c39380610f8e00c42ec81ed03ee012c0f3884919f208dc01b85210ec604d419d8c32826b1abc58640b380c21f1c3e087cb07360e7411b81d3039e2ce45a080370e421b7c581833d066e2a5458781970616273a030c031073617640f681f70096079c65f88b3046e090c120895d00c207b439b83270bfa018c51b406180620e6c2ec81ed03ee012c0f38cbf116628ac1218237167a1cec24a810d139900ee01885d70cb600ec03081ed0482090c11b80b3073604d40fb8a510f3a084c6e9804b16161cbc39385ad03ce0b1c2368941197e22cc51540b380c208dc11f82430062196c1098b1a80c300ec018865b016601840c385490a8a06fc10b80d7017506fe0df8245048e25f454841bf9636) (ReplayFast.packedGroup 6 0x35b42f581e30ae607b436685a10c29034e069821101be030406e839d0292043c16380ff0ee601341b940ff821e03fc06980df01ba05241ce80c1042216e42ee82dd058e04545c2804d06e61db43d98d9108ba2e0a08ac10f05ba1774069842902e6186c46688ef0c4a16642f7410f81fe034c06f80dd02920e740608211003a013404e881b021e08b47278111805201da087c14902762a2a07fc0d301be03740a48211003a0ef40e082270276075a06fc0d30422052c07f82dd0bba16e407080d30852037c3b68d9108661104331808b11de0cfc291889d006e12f41f8819b032e2a8206fc0e10852037c06980ff10d6219440e88fd0a320b742ee85b901c2034c214801d0ca211e423d8061006e043c45081c3044d043e01b854b0c4a1bfc3e740ff81a61dcc02680fe81bf0d8414a87ff01be005c47940ff842e10e42d888210149036e62e80a481a710a450a804f01a61dcc10980e101b613940f6861b007e03fc64c810f10ce050c06f40db81b603fe08880d30b6210cc10987731852230c4658d0d10da0454161836901fe0fb208aca150852051c1e4411181a616c42198a1501c2084c3b9804f085230a45ee80de81c310a41ce839b0791037e1af82c705861ffc30d88f30012022206dc0d3021e050c06d8659002a0fbc1098773142a10a406f83c9073600a4070856d07a621c4161886506bd043e0278a15003a087c0c980ba81c3084c2ed82c31a1d037e00a80db13fa034c3b9801d073a051c06f84db09d203841dd810b024e27b44d589970a92044c0af40e1809e28540a384290c36042c014808b0112048c098800709da057c2a4858281bf0054087854d073a007462085c481b7034c3b984290ff600dc28e80db028e088425e853d0a6e12a455a40db88521fec28e8037002a034c3b98a15003a0f242ae839b0742126c2838c4109523112069c0d308520b7450d87fb006e02f41118a1508f216e42ee851d093e0e8424d86890b4205ec3578115078a31041558a6081a716e450d82dd137a1e2421487fb0bba013c50a88ef005e180c30d80870a3a1d841108bc3032e087a064c2810365025e2d08689117d023e25289ee80c7133c68f810280c306ac113403b855600c638989ee803b007401d803100aa01842088063011e10cc22780970192011c2ec821103e636a40fe80c302860ebc08c81a28193104421180c91952050c0a483af09dd032601485971ac1025e01d801d00aa0184018873f073610442ec81f1058609b465f885b11660bf44ba85970256108a047c03b0ce200740188653047208dc04b839b03e2023a04bc061012e00c401d8671003a194c2ec82370472018c02a80d30b2e108c0f9808f04da0e74064884881a700c401d801d00c219c43298239046e034c04781f3022e21c402a84230052200a069c01d007619c4030809708c225fc1ce80310ca6176411b823900c6015406488490dba09b415f81f3022e01641fa80af065e058446d88f90e6e09cc35340c988c21764329820f0822171c08b81f30232069a04bc03b003a01543388653009a00c42ec806100c611f404b842303e60094063c07904d9025e030851f006e00c401d85d9046e08e4208801d00aa165c01483d510e2171c1fa8cbf116e236c36e86e704da25d415f81f3017e058402c8097026502fe1398d110505025e05f803680c719c411d84530ca5018601d801d00aa00c403082450482037c070839d03e60562030c03b0ce2007401881d3039e025c030847f113a002c1fb86ff0e46018c06389a116561f2c5fc40c7818e03240698bbd047e2be2069c9f5047e1eb2064c1ed0be227d45ec40c797e62ed42a683ae80c7073c0e987230dfe00c439d839b0eca0b5c5eb85f117f9018601d80970882007402a8031006e01841cd873f00c6052425e83b909f614840ad8aa880c70e6c01d801d00aa10cc0188561018e011c0fa8187011e08e42ec82111b522b04031819b1445031e018873f0736176410881f1058609b465f885b05fa048c06d823f046e2c1c4698b1e80c3025c03080c7026602ca063c03b003a0154018843303e6086a030c0370076025c220801d00aa19c40188149097a13ec291852102b602cc061894900c217b44a640b383ee022a04bc03b003a015433880310ca602cc11c8237006e025c04580590a46023c0f88133017f052425e81110a7a26aa04bc03b003a015401885d903e609b402ec84919f21ff202ac671043a286c329401d80ba147402a801d019200ec059821101ad017602a801d041e032402e803b0422025c06980bb0ce202cc0cc824a816719c423d4097803a084402a80c90076088433880d708f5015600e820f019200ec33880970a4a015204bc4ff03fd0156018805508620074064821107ae005202ac01d041e032402e80310422013c06780bb017202cc00288bb01120164089852d02be04cc06381950e7e046c571401d8192017401d8031017e007404b817502ee109c02a873f03e204720bbc0310076017406480bf003a025c0ba80550e7e07d41068ac682eb036c33880e108f601540df873f03ea2b1a06dc0db0115025e00e80bf00ba00c42ec80c7012e104429681190e7e0476563811b8e4e1da208cc1230266012c0128c9e818f07c40ba4097803a02fc064805d012e2afc1228247033611ea04bc03b0736015633887d2803b)) (q (ReplayFast.packedGroup 6 0x212465f85c710b622cc17c82fd01da048c09380dd00a2165c1e985f90bfe0fbc65a40518846024c375838100a20b6a0bcc1f10bb216e42f187891b22195c32c820f03ca32fc42d88b305f217e413d8597128105de0f882c304ea0be442d86f50f3105d613d85950822108c63883b482b713dc3c7888881bf16e434680de829317640f8826c806302b450d814b010200c40568a1b0866056a018c031015a286c2198175029232a440d8cf9186505d601880ad143602040ba84230b2e052c3054175826603740568a1b0866022c0a5867482e7002411a40318cc202b40538a1b0866020401884a5029601343608ca902b61ffc40d881919f201dc64c8109005221bc1498423012609c20b8c573187605862fc84110cb211fa018c0ad1436052c01880810f1600dc05680a7143610cc4f786f70e161cec3dd87ff009a32a440d881911b201dc64c86a7005221bc13984230126212a018c0a7015a286c2198081006203fc0adc1f103f9056638981c8806300dc00e8031076d037e3c48366815b02042d880df042e328c4618d0d02b210cc05684a507d902b604080df0b62085c65180a7015a230c2e38159001623fc0a9870b01c105662d8808101be085c65188c91972230c68685c7015a10e46ea8a0107de23fc2cb802907e200dc56c41538b2e1a6a097c70b02a5037e2d880a7015a020400e812f13fa19f438485cf11fe037c00a88c3086634341f6880f011d054e2db859d066504be50a85b1015a02043b9811d002a0fbc08b88c3025d045e2e38d0d022e376c01b847a823b10cc005840b11fe230c2cb83e50052171c01b8c7b08fd046608680290b36040a056c0810bae02b408c88c1116a07c46ab4119823202b404085950ee616c465180df0816083c10b83ef0866285402780b9000a384438d88b708220f342114119815a02042ca81ed1b7a22cc65f803e815b02042eb85b1015a07b46ab821306fd02b62d880ad0102046408e812f8426328a08ec081118222d431884110872379a08cc5b1015a1dcc040840b1192230465c88b5140218c4208808901161f640a38132815b16c41098081004600bc05684110012165439d865b0bae1dcc0538ca311862304465888d1052264c41a88b510da23f43ff8d5703da03443e687d111e61a640a58a150116048c099817101e5037e3b98ca30816085c4e440d1873a016464940ad8b2a335c31840a7810202b41cb839d0736016406e80a70cb6037c068802f0232165c37c86810e761a743a488d481a3175c10980d11b16045208cc5d70b5e00bc2cb821301a2230c4608835193222d434281e5050607b440f8a3e81bf029c2d780ad01020ce419b80df1186235c467826f014e16bc056833701020ce406f88c311ae233c4608c991a1a0afc1ce80dd07360b1c34582831096005c26f89e8822b1b740f281ed1b2d029e0568397073a016414d80a70f7a0464191811482330374069c037034d029e056839b01a60a6c02c839d072e020408c80a70d0a097c48980eb93f6215a053c081015a0e5c1ce839b00b2034c08c811d01ba268c05382d105061dc4097855d0f3628645b480eb14f104be056839d01ba016443c411d815a0e6c02c839d01ba268c06980a705360e5c04083130116069c01b81910dfa04546af886e814f0e6c141868b073a0e5c3b8816110960cb407280e70e9a1d7c288855d095a068c0538543171904662ec89a301ba0afc163826f0d160a0c0b0884b065a07b400b80e501ce1d343af8e4b010e14442cb8029082215742ff81a3117a22a40a940d381a6020208ac77106d502b614d80ac81ff00dc0a1814914e9038601b89ee815b02b43b8814b095a18ec4348cf90211034e37c86810e76165463a40ad815a0afc069804f01020a6c4f484ad110e343441d88c30212050c1a5821f01be286a069c771002216cc4f4824d095a31fc4748e1f0d1609c442582b3174d02b606980ac81bf16bc65140d390d234344f440ad942a1dc404080d3041e16cc14d89e906ba34340a188c3015a02ea069c771023102b6219840b1435020621480d30ee2038406f8a15009e045405681ed0e3603fc00282971b1a33243998867028602041ad40ad815a045407080d30ee20474109803f1932219c08c411d81be034c3b8842905ba286c00a87fb07de00dc37e811b895a0f7208cc29b06b503fe05680df142a038406984290e3603fc004802d0232177416e85a30c2a09c442582e10b41046606f8a1508521c6c00480d301c203fc04580ad022a1dc400e84850426046432c8617025e09c419a8b108233084c06980ad022a0344465886d05360da2056c42901be285430d808b0246139406980ad052e3634147885705621f8c46282fe815b037c50a84290c361c6c004808b022a03840698771003a03fc08c80ad060e0c3416e84d9090a084c19a8b2082331dc442583250632185c5c4848505b9045606f8a1501c2034c21482bf058e0b0c30d84e50e3603fc045800904de212c37c86810b3209cc19286a30c2e23543a482dc81bf034c3b8821101be0b0c087829b1c5634ba087c42901ba0f2207fc7710b1215fc34586150c321be432c82dd0e6e034464287cc81bf034c14d80e101a61dc4108835b10d635b425f80e101a61dc4108835b10d635b421480df0aee17aa070c39d01ba038206fc04d05ba1774434886b11ae) (q (ReplayFast.packedGroup 6 0x8242ec81f30e761c8c54388a3006e1ecc54040ab8062195c327843305ba07cc0fe40518422142c280844b045a08ba01cc03100a210cc50d87730b6200e432c807481531c2c4f7403980a2286c040868d00a202b401c8a1b0b621dcc21980310bbe02ac05486028157286c2d88773086600c421080a9804e211201cca1b0b621dcc21984f9006200743968727017e009c068874b065237441cd8037015211fc3078039076e0ad415c826b052a0b045b5403983de00e2054c031003a035405580a9077604fc094834281a3142c27c84130862196c5ea40bf8ee60204393872d0a16141c27c85010062007421089af19660ca4012812b028200241cd8557148e09c415a83b6815b014450d85b1086600c41f7889d07d221fc05f8c99186d014600a850709f21404018801d00a20fdc1fd84b3095202b405f810d025605044ce40bf8b621dcc01880810bbe108437883290c8502b634685b90bc61e2422b865719ee0adc11182ab03050206326803080b316e40404051802a0fbc0188051187e171c45b8059015a178c3c48d910cb228aa056c65b1455016601885ad1ba616e2028c051002a141c27c801d09420162053c2730aa5020616e87891379016628585070a021dfc2d080590d1a13e420084030e160d14142883114c60a7c22f40598a0e170a028c0150d1a00c402883ef0f2a0a5470c82c71bfa20dc42b8257194e09cc5d24051806200541f78c3f10e2009c0258002806300c405380d2806300c405f8a1500a2020409880ff0b2e034401b8059029a067a02cc051017e285407f8031026201641638081073a051c05640ff884600bc53240ad852a00541f7804f142a165c0148e430946083c41b80b907ea001470483d0814f02fc05680a70b721e2401885e30cae083c00a83ef142a016404080ff0b2e1e5406884db09ed03fe05f804f00b20b1c0288e4b073a051c72140d3806202fc00a83ef009e016402880ad014e02040698e4b07ee051c085854d01b312a403140d3802a0fbc50a89a30b72165c3ca80d109b6056a068c04f035d02fe02c82c701021b0402e86dc80b302b404080bf057e016431280d1009a1b740a58849109a33e42398c33120d034602880ad017e0afc02c86250506029c3ff803101022854027801501da0fbc2cb802907a621ec0d686d301a2083c05c8041035e004445d84010fba1362068c0a700620144076801507de02042cb8029017e0afc02c80ad0c4a0a0c1e98871197e354c0278a150ffe176406881e50012001c0f684d912ca050c0c9810d0201034601485970bb20f4c438887b197e06b43698114817f029c3ff80510102176401880ad01a6004400b89990b2e00a406c8a15002a087c05c83ef0286088c1e980d110e20fd408684a91aa6236c08280bf052609aa06cc0e51331034602880a70ffe0364135828301021654140827d0062176400e80d101ca0054200840303b103960148211009a22a4239816d00ee21ec426882b10360f5413686d31b5a304a06cc0a70062034c02880810bb2007414982a70662034401480d904220134239816d00ee213441b881b04da128c6d681ed0e0503660698263014e0cc415380e5002e00240088051006202b400e8a15002a087c20084030fba07640448d970366118c0998c670465034e05387ff00a200c400e884b04e209cc1418293054e034c00a80ed07de154c08684010806202a069c051050609f40188081003a0844026814b01a6043405f8ce90fb5034e068802902da01dc0018837103621c408480a507c2159a068c03708460fdc482847701b2292a02cc0a70ffe0144018808100b207b40698423012603b40688211009a1b74424884d1932236465c886702f21364138827305060c0c1868d1101fe340c04540d380b207b405387ff00a200c405685b9010200742cb802901a60044004801701ca061c6cb8a15002a087c09980890286057c231878f0a86182c67b82330912100c13181b3053d034e040859700b207b405387ff00a200c4069801502fe21c41fa8d5311b6056405f84d9032b0a4c5aa415980a228540fc8031002a013c05387ff015a268c00e84010806202c16782d11bba05640c984d90b760a040ec419380a2007405384030802202c14f8261005a259c099836c82ff0fbc29f4177805a0a7a069c029030d016602880810bb200c405380d30b2e06540bb805904221b7465f8c991166219c2ff817f0822034202cc081014e00c402880d302ee06542cb801d142a013c00a83ef03220dec05c8041000a06bc200880b1b2e01640998697060e2b8a0bbc1950ffe064c0bb41958052004400b8187142a005405c83ef03220dea0c9c0290b2e0a4c0c3804f002a0fbc0c8837b00822d5420087dc832300a42cb8b52830f013403c86dc81a7029c3ff805100620204211809301da084436e8849193233e4433817f072e0e7402c80d101ba05dc14987db021a034a0bfc7ff02f21364138817706060c3c57141798526052c1ac417789b20c2c13840ed805e108c3ff8a15009e005438d808707f60fe43ee82ca80a300c405680a701020e6c39f82c303e205dc3ff817900a2052450a804f002a0dec05c80bb000a00440a180ed08460fdc0658c330972217441940ed802a0fbc0278a1503e21cfc2ec85971c2e182c2088037019611ec25c86590dc501460f882c30bb2) (ReplayFast.packedGroup 6 0xc403d812b0736016408d803919de034c48581131211046e0188025035d01ee0188025023601ec0ad877302f210cc0e841798062012c040802500b2278c0e4800310fe005443881ce82b701ec02c811b006202040e4804b004a11644f18bc510fe073a03dc05902361ffc03d80811b121034385815b1142393c0b183c5084a126a0adc6e50dbe00743b98213066a05fa08dc031009601ec04080590ee2056c345840d056e0ab40df81c5036a06f43908485042613742568b3280f7020402c80310096074c34582830e9e103448084d904d61a5415f807b0ee20a6c08d81bd090a176c10981790e3e07aa0dec031026a06f208dc1d301021d3c02c868b081a240414184d90d2a09ac15f807b0ee21bdc1f7811a80f7002437b80810b4200c4025807b0e162154279810d093612a42ed8213196607ac1f78cf083a700c40258081004a01640ad89e3000621fc43881c9039e005422c84330ee607462d88844839f0fbc2b38e4f07ee16c46ed41c980620094025800310e2278c40c8e19106e056c0408059029608443fe8ca90a4e33d401b843305ba393c060856707de11f20adc0310fbe056a0e1c30f04e1050616e85dd0842180a069c12b0b42362467780d3121213cc0a041bf8d1610344ea88f0837b073422c41af808e26540e641ab8b8e060a063c00310e2060a040c0810062012c2ec80c7035611641088df2835700941f783a5187d031e01881f30bb2012c04080250356031c22c41ab8062012c01283f71c3212a40868837020e040c03b8351188d06a62098494833b16c4724419b8aee17e461c8659082211d423f84330182027a0b2c5d71aad056e3b886f9053612b436740ad8b2a37b2055c4a5020d016602c80311752056a02cc05900620a54163825f10b202ac0238025100902ae0b282c7052a02b402c825f10ae35b44e182dd0bba00c405e820f009602ac0f1819983da1caa0b2c29500b21b0c01840ad80b202b40b241978b2e17220c9c3ef187e0fda0c1c5971bd905ee344870b1459058e16e88cc82b70b1c02c868682b30fd41e94137804a308a056cd6b18d9016601885710aea1a0c02c85a101561d3c09b8871015a056c01383d5082205640bd40ad815a0fbc02c85750aee00c42ee82130ee61b6442788cb0c6610cc1cc40ad826e21c42b88031015a058a09bc0ab00b21a0c2bb8031197e060c2ee82dd0e5607b409b4183997e059636c803082c71a0c723803082b71084018860302b30b743b986428253085c06fc4391381016605585750062374c09480df0aea15dc018804b058e07a44248d0d00b2286c00a83ef1bb60fda09fc025030d04a606f8577006204a46aa8871197e00c409bc2c71b6504a6018841301be15c409b8129116d04de34286830e1600dc2bb85710bfe17ec3dc87bf0f822ebc5768305062e2e441298b588253104c0138ba281bf07cc01840398a1e00e2055c031073602aa056c02707a502ae0f780ab10b632fc37a87790aee32aa03dc689007200c403d85b9015a3624069813f01be222434482830b16009c209859707aa21c46a98cbf1a9e1d6a056c07b0b721a2401c8031003a0b1c09485e5087a04fc0ac8019029a02b46844129807201ec16382950062007416f813701a604a40d5891f029a0aaa0acc295027e06ac16f82ab123d04de01c82c7052a00c402581f30bb21b0c0f485711092171c6f6858a81bf1a24018801d015b0e6c05680de80f700c43b9804b0426176c0ac839700f617a409b407b84260a54163871f00f504de01c86890f3a1dcc0ad8159003a05341de8163072e176c109803100960a0c0b28009002e039c01281370a22126c2f08d09001632ca09bc13700ee21240f389bf03d50596217884b10d60afc6b681ea82c71dcc01c80310b6222246e984190bc2190a0acc77300721e740ad86890062058c2d8870b1ba605642064163803a1dcc01c879d02b6058c344803102ca1aec1398283004a043414a81590aea13120b2c2130ee6007437b818302ca16f4370822902fd060e1098773003a0cd4372817f89522cca0b2c5db04261dcc3448cf7094a05940bcc2130ee62e0458287c10f8608c45bf89fd16f50596018804b066e04340f58a1910921f0c44984d082c7084c3448b2104520cd42de836702c61c2a0adc68900720e6c05682c305b62e220acc7730062012c10985db05be0b1c03d8b891732213c3e088cb0c550536344870d050d04fe1e185e50b2104a62ee82dd01a6184c0d4820481bf07d439f820b15c5034e2ee88a105ba0f0c1e28cd8815b00741db80610e1a1aea055c12b107d018600e8dea80b30094163818680a317646a440398072084401c850102ca014403080ab0ee6052c018804701a6178c3b685730b5a142c27c80591b22104c2188659155e0f8c556858d0fd61ea455840ab8b5a052c346850b09f200c42d885e30f12243c4868591015a083c055814b0062011c069c43301a302944f18818815b29743c38ab308260b72055c059082610c455940518072052c2808165003a01440308039029614040b287890bc616e43468031003a02ac11381bd036a33dc25280bf086601640f980ac817f22c465440ad8a1613e41048413086229fa030c039029614040b28031008e1a3400e83c1042201442dc85e30f1202ac03082270b2207140de81c1036a164c37885a501be))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac438869b006e05141d1822f112e03da117c279054a296a116c04d0a4e044440d422b8eda1e442d88527042a176c6cc84b6841b00dc39b873b0f0a36aa0b8c03707de17fc2fc817108220f2c32c850483d7013410a822a83830b7444d41b583da059a09fc57b099102fe01d801d0eaa02fc0ac85930b4a04fc29f88711a6627a438a875502b2164c2d2853f10e234cc2ce857b0d1608b401b814d0866005426d84c70806087414f414d87ce0fa42d8882c827f00ec00e80bf0eaa05642d280290af6164c0dc83ef002a10cc50d85d70b6204fc41b83f518fe231440e83d503a610440d484a5053a208c314413f8372175c00e8715027e129405b83ed19ca082209fc01d107102fe05f829b026f220c4f4412f90e2041669989e8817f0074383803b05061d541a285930b4a0fc429f88711aa61a2c08680bf0f0220b40ff84a507420a4c3f68105028e0eca05fc01d0e0e00ec1418755068a164c0c785a480af21c4699821e807707ac0dc801d027e083401d879910ae0fd424a859700520f4c1f78d06807706e410681eb003a12542cb8295006e04fc38380290076128c41b80bf13dd00ee0f5801d0e0e1a2409f803b0b7a37243bd8783098e06d409b8035041a00dc1d980d51492222421f8057017100ee01d801d03d61c1c09f820d006e1d5410e822f025e07642018d06807706e410681eb003a1d5424a8597006e04fc41685b10bae1c1c0e083ad029a1fcc3f6857b0cb21db4263802900760fbc63c83d28463125401480f6845f1c1c3448755045904be33c812e845b169c14486ba843b0ec433d87f2841b07ac00e813f041a20b209fc2c7043a04dc252813f0526329c41b883318fe332456681d2843b04fc00e81eb0e0e1a240ff820d852a061e6538d2d043d04fe252813709b60054219813f0f32215c63f83ed0b62116209fc2c7026e136c00a8433094a04fc42383ec827f10cc14a8137003a07ac383887f110e3434664883b1186097c2518a1b0aee15d41044137837204dc43f8c990dcd04de09f85b103d610e41f684a51baa0fbc0dc801d030e04fc2d881eb08720fb42528dd507de085c0dc85d7003a1c1c40d88c3041a0fc447f8025008e361c2348209105604da106c01d03d6341a0c3c5c7030e23fc2cb869b1a0d061e012804700ed04fe0dc82c7027e0b1c00e81eb0d121c1c0ff8293105a12940dc8767030e15d401483eb07de23fa0f5c1b912260b1c0758e44839719643fb41b98372083442b8d8d0372087400e87510b421a2435d8273058e06e4106885716cd06e610e81cb041a20ac00e868b03a2103413981b9021a03d400082130586176c0f582279092343410f41b9845a0a4c113801d043a07443458273081a072c106886b105600dc24a802901ee03d4091812b024e03e410982c303721db43c1835f072e239c0d088f7019906e600e821d006e06e2116c01d043a07443a8868b04e610340e5820d10d620ac43e8037092a00a407b81230256049c10982c304520d641b18397184108a60a1814b019a067a113c20d106e0a6c1138229021a041a114c29b03961dd400e821d03a21a2c139840d041a21ac4158037092a00a407b8123024e084c16183631a760d6a113c29b03961dd400e821d03a21a2c139840d041a21ac41584ab092a00a407b80f501f6084c171421d83960834474801d0dee1c543838775094d072e00e891d041a20dc0e58495085a1ff465383a705261a2438381fe8397072c4388d33041a20dc00e821b0d121c1c62585b90f0220b45048483179e12cc01b421b839a27a20e5c029003a24742088667041a23a41ea83cf0ada15c41f88037183e1db43c084ad0395083600e87510b420fd463f86bd043a00dc38a821b02b21254014820d10a224745e781ed0822075c3c0812b044e27a2106c01d043a086c3a885a102b235b400e803f186e083210dcd6d003a1d4416382290bb6084c10d42299ada0b1c00e87510b4221440f68701043a00dc38a8bcf13f61e02113c04d00e1088e6638106843b31fc10e821f8b6212a41f6843903a5087663f801d0ea2087466d801d0ea2087463f8c4b086601ba10ec3f10281086e36c81e5041b07b46704069804a030406a812500d1082e50d8459044a1e4405d84710ca508263aa8569114a0ecc32c89030fd90816204844a83ff16e43c0836683fb286c0f1ca15143d075e20883d50b2e10a20e9c3ed13ba0faa0e8c5a11a39072616e85dd0b42072421481d083930b742ee804d0b42009409581ef0392074635b861083931044210807107e221d2050c2151baa16c421c80a10c5a10a4060865901a5044e39b873d022505e64f0817881a70fbc1f880d282d72b2c3f481270e6e05aa0e2c07100d21044060847e837f11fc005847a837b1bc42168756835f16d4336859f0e3105fe13d866882f316cc1f5407b8bba01ea061c0c30ef9056e0148e0482b31a2c14187150d75046e51086670fd1044e2ee86670c05034e01b847e817f0fbc0ac4081841e078a03dc4290c29018625280be80b300dc095802513c611a443f882b07da261425280a880730bdc17e82730e6e1aea018cc530406376a00ec039003a0e9c018403980f60b0c01881ef01020094025807919d5007603d808100b200740e9868b01a600e408d83b700c2215463140d3806201ec012865c807302040e985a10296) (ReplayFast.packedGroup 6 0x189a06dc00d003a1e443b68215142a083c32d85d701b6038c459816511fe1254005821f095202ec443883b0ea5038e2d88d33111a18a4219807f043e0fda06dc76d001a00743c88215041e16c406d80e302ca003400e87910eda1e4c10a8a15009e083c2d884f501d210cc21f840b1186171c414815301fa01f40ab888881fb00a402780050da6021a074c597142a013c2d8801d00fe02e41f28401000a00dc38d81bf048619f2071ca15009e16c432d85d7003a22cc45b888d0b8e18a40a98433006e01fc05c87fb08020014166867c81b7165c014800d003a1e4450a804f0cb6175c3b68dbd116622dc44685c7105218a4219807f017202ec1f7801102a20e241c1856711a21a2413840238872036a00fc0271b9d00363c08785003e003405f80230026009409584950093087c08680e280270f0401d8d89017e1a240278907084600bc22a821f021a032c43f8883104e0a4c00980f280471e14006803b0f0206e400f80bf0ef61e0c3b680290b2e008c2198435086e00541f7804907a606e42d8859707ca02fc438887b0b8e34cc65f8865035a22dc0e980e90246049c7058a15009e0054045836d0836109c0ea800681d300dc01480bf01d203c407d80fd04620bb4172835c81d306e42cb85d701d217e40e585fe81d300a405f80f101ee03f417880fb05d20d72024c5d70b6207d40958c3f08d631a443887430e720124699819703a6120427840238f0216c43c2800d0372165c1f28029003e1db401183ef01d206a468384a51a8503a63c08785001a06e400f876d005216c42cb83e500460fbc0748ddf03a503a63c08785001a06e400f876d005216c42cb83e500460fbc2eb887f110e34344398d99118618a40eb829c804700dc2cb85d70b62053443f8d0d10e6230c61f83d10c5228542088659037d003600f87810b621e140068295030e0a3442b8c7f03a61294683801787de10541fb400d8eda1e143c0801f001a005c15e80230256009413d8796804709ec1098a150586029c011802919660fdc1138cfe814f10a42d880d70de22414053821e81af16641f280b7806e1412053c87f104e32ba00bc5b11b3a012c012884513ca2024219887f10f6073c00a400d803e1e042d8877b0f061e143b685d70b2a02dc01b870f048a1ffc11f802901d209241f7889d080610042b388711a66354c65f81d3001a2d5c6a780d70022005c0738101052603f4053826a8203128c06a83b31b06050c08088e70a52128206bc7ff109609c440582730526035c10e83b101ea128c19288e6801b1e042d8801f047e1db43c287830ef602dc12483ef0ace21c469981d310ca22340c0889d01d200a401b824b049a188c006827b130a05d407a82eb05e603f41ad400d8f0216c43c285d70b2a091411f876d003e1e0c3bd80b704920fbc0c08037080610042b38871111a2274125841b084e29541268623142a32fc07480290da6003440582bf059e0454003815f105d003611f80290eda1e143c0801f0f061dec05b824907de159c43d85b10bae16541228401006e2274438888d0b8e22dc125841b084e295440485e701d21b4c0c0870f082209343118a15009e21943ff81c703ee08742d588bb010a1cdc6c1800d0bfe050c52f81df06c61ba40e18964849b175c470424b942a175c6b9847a849300a42d885d70b2a00542198d07094a0fb443f88871a1a21cc6cc88c307aa02b43148411053903a601485950bae16c4412882b1a66223440b83f503a60f542b380ad08220fbc1f080e8847f1e143c085b10bae1654122876d0f061dec00f80b707ee00542198983047d091634182951b9508fe3c0801f0eda1e143c1877b016e0fdc00a843f086616c411f8241048a00944224245884600bc248888b1a09090608580f302461bb4092804f0846327211fc7ff0f02007c3b687850f061dec05b83f7002a10cc2d8827304f608fc61488c3118233e464c84a312ce0a4c4cc8d4f04d508fe00f83f7002a10fc01b80d50766292424584911c4502de2ca85d70b62087c08684a907ca21fc4438d0d104e20ec4618ca7020602dc149829506a215a406a8d890c6618ac219865908f6108c20b841f004a295431e8cae8253159c1fb401f8f021e1400f80a3843e34b43fe401f8f0210e42d887830f0a1db409484a507da052c11f8d0d106e230c6f28109048a028c2eb801e82531c3c01b87850f021db409489ee847f10e410b88c513360902094c3ef0bb604a200fc7ff04e61e143c084390f1a052c38780370eda06e411f827b0a6228840db826b06561fcc00f86e90891091e01d8295051a332c3ed401380260044139863d00761362122c217087218ca051c7810f0a1db410b84390146196431788c31a1a20a412240a38f0a1e0c3c08439042e052c01b85b10eda09044158245110e34346cc88c30146029431980c1008e175c3628a1e848b10e42d88dd507da0fbc25280fd0c3e15ec07a8023005200946e342418872085c01b85b118fe231440e8dd50c66028c1f785d701821b1423e423f842e052c1cb827304f209ec3ff83b30a6209ac14984a31a620d8211ec59907e22d54086860b0526154c0a58a5a847700dc38787e881a3007439e873b0c4a013467182dd0bba10cc44d823501a108e62cc822f0d4a1a9c34186f70ff108de1128a1b142a02e211ac59902860134014816d0006)) (q (ReplayFast.packedGroup 6 0xfbc63483f684c301342e0425f802a10cc6d283ec80bf16cc4f1805e84b3050c1ca425399ce18da037c06f0952348a0c2c01d041e085c0c2424d8b62087c1f6870f094a02a2125c293072908fe2d0874f0e5601f430c423b835a237c351423187ee32ca0edc125180a10740ed422b8cb22ba415e401f857a3674510801f031108a6014803d03ee04ac06e421b8b660a6c25686d111d223ac63f8cc70435089e25280e0844300342ac417f8b2a05fa10ecdad1429051e0a3822883ef00a44c2403187e200c2065c12b0195077e1b2874e83b7011c6ae41d5985a1fa20e7c1f31985072e2d7827e838f096401d41138e82044a03dc2dd00f505663aa815883870b4c11241bf8eaa11ba0d7c3c108a906ae3ca803a825b013c09641979c6a00ea0c5c29914590626006823a830f0ff40d741858bba0c02020c041002905f600684f682eb003424141698ffe29320afc00d0d2105360068cf6827f00341d5411d801a0d9a08ac00d14b104060068dc881fb003409f40e3801a187205ac43f11c502a600686ee811b0034379407584e6012c02cc12b004a18d2029c025004e209407a4027804e000a01cc4d30be603d2006c0390096003400e87910eda014c02c807480a700e4025805300b3278c4604053801a00743c88053011a0fdc03f8433006e016401c804b0bb616c43b6840b0c52108432c8025045e000c23f88250482035202cc00d003a1e4401c8059011f0e4410f40758bb608546894069965a087a02cc49500a7014c006801d011e00e402c879107de01fc21980270456197411a4059811e1664006801d0f22014c1f7807f08660fc401b8039004e16c43b680a9009608bc02c8003178a2034412807507aa03dc32c841100ce01a4282408f801a00743c8805307de01fc21983f1007216c4385804b006e278c43f808f07d902a620581ab1185014e029808d801a00743c8821f10fe279401c4083845e154a029c0390096014c01c802702da04945e64053806e003400e8791010610cc21c80d502a2014c05d40838072009c006801d0f2216c41f4887f10e60d3c006801d0f2216c41f48d0d118600dc3b68083113a02a4046855a815303540a8847b017619643f740838072003400e87910b620fa443f88731a1a230c4438037004e1db404180a901aa11fc32c86290ade0f4a054cd99008e34a2046c00d003a176c3c84083801a00743c885b107d23434461876d018211fc32c8b3080a70dd431f40398072003400e879100fa014c232845300fd01f6228846300fd014e029800d003a1e4403f83ef007210a432d85d70eda16c403e80830c56045c4614083801a00740298791007210a432d842708b6106c3c984f5041e02ec0ab815106ee0e0c0418371130e1d8c2a688888107020c5d6818513cd020e0c4817d171e29ac0ed808315d501f632d82150809014e006801d0f2200e421484110eda10cc2d8840b118222d4318811c808711fc44e847a807300e4006801d009a1e442ed8215011a1db402984bf057e0b143ff82a504e2010c2398d1480a7003400e87910eda213c4658d1280732854006801d0f2216c402985db009e02343b680b900720fbc1f880d300fe00dc32c84330c52230c686882907da1294014803d02a2024409180cb034600141ba807c812300a401b8985015100f60938c048073003400e8791142a16c42ed876d007201fc21983e91a66343444788c30c52196423f854b127600da01cc00d003a1e44029808d017228542d8804f113a024405a871b010e00f401a81ed018a00dc20087fb0c8a181c389852901b604f401c83c70d11036e0a88168807314a40148123003a0e7c602813d105219941e3885f058a00e2062ca15009e007444e8091010e048c01840b9942a0074027802f1742139404383ef07ee07b4091821f095221fc4438d331932209c41d888f0172002c06287530176083c6a340b98dfe303a05ac04f01720e2c60b408d801a00743c885b1016a014c046804f001a00743c885db0c361db40878a1509ca022c0fc871b0052048c1108091113a11fc32c862913a2230a05ac08d009e014c30d800d003a10cc50a871b01230014003838b01710236006801d0f2210e4006801d00a61e4410a85db0eda043c67e800d003a01343c88215119232e40a280a480a7003400e87910cb6175c3b685b101b618ac4608c9901c606d4006801d0f22036c32d876d01c6101404683f1006e0fbc21c85b10bae18ac4618d0d07da1294054808d0b2e003400e879101c61e4c06d865b0eda10141f7807f0896014c21c85b10bae18ac46088b5119232e44618829132618c415283cb1bd202240458009024609a407b408d801a00743c880e30f26036c32d876d080a0fbc03f844b00a6143404885b10bae18ac46088b5118600bc05a88ff0b2a05944c981ed153e02240c5808c81c7003400e87910b62175c3b6865b01b618ac46088b51186343450a80e309ca07b40b2821f0929038e006801d0f2228542d885d70eda196c06d862b118222d446185c70f2613d42cb815301c605946de80e9087e22245a6800914c903a601b8a15037e007403f80e90802086433e40e3801a00743c885b10bae1db432d80db0c56230c50a882903da022c01481f10da5036e006801d0f2216c43b6820f042a013c50a80db03da13940448029000a02e4219840b03ba) (ReplayFast.packedGroup 6 0x3434442883b1186014c50a80950f16175c2b18b5b0fea039c08386c901ae0a1c31440e782160ea44fc40d7808a00dc01385b3002a10cc22c89e91a1a230c0298a15012a12b4443883b0ea6158c2eb88850f16245c43f8b5b0e2a07c43fa868b116a217414986c90c5218cc32c86b1041e10444fb85ff04e205ac39b89390fe5025621485db045611fa029c3a7004f013402983ef004e052c14d84ad021234b466d4053812a014c01385b3039a2d6c419409b8296089c0844095808a125401382910399017e33783b30fe1016e00e803b03522034438805b02b2060c2d2405b804a0252029c02700a605cc41b81cc80a7009c09a81cc804f011401b80270d02014c073805f009a12b42d980d70bb22d6c04d887f1066108c15184d500b5035e118842902e60b7401480d7106e135406e40e7808a0fbc256817907ed017e023802500a6009c3408045006e16cc401805f10e210cc07385950bb20982073c2dd08ea10441a48420813f00941d280ac80a7009c02285af095a10e41f6887f110e21cc41d84d5052e027c02983ef0251027e2d78b5b021d019e02389e280cb011c0328067013e03ec079405380fe10cc2d780270d02011402985db01ce013404d823081cf22ac47d817e8137166423987f480ef03dc01e812301ba1dda029c037004a011c09582150bb614240f7884d109e204c46584fd0389009e0228037004e241c01484ad00a60134457883309aa01ae06e81330a2d014e0228027120e00a4026805307de2cb466d405380a616cc2568045004e241c0358597005200dc2ec880303e2098403b88af1166206c424887f0386079c1f682a31942026c39f819a80a716cc256804500d610e41f6887f110e343464c883b118613544558052818b00a41ea854f007901b6418884a80d701140138907005200dc214804d115e21fc41984ad0b66336c1f684d507de10cc02dc0dd08ed009e02280270f1612540238dc080a7175c2d785630e2a0822013c047004a011401b8495004e2794406887f19b6017c1f7843308720b742ee847d08ea0304208806b00da04ac0cc404580b601143408053018a0fbc03884590b66165408f89e8818b011437d80530956303c082888e80e30fbc1f88ba0808b014c086804500e219ca022c04500a6031434582c9050609ac1498136818b014c08687e500e334b44f4405b80a60e9a022c0530956016c34580450bb201c44f4887f110e326441d8ca70ea60a4c4f288ff1332108c0178a15001609c438d84cb017501c6029802907e2165c09783d2808b016c02984ab021a011421083a713d223fc017804f10fe34cc1f780cb104e223c07380f2808b011402983f105ba089450d84590ca628342d983a708520312022c05307e2016c2d78195008a012c2148a1500e2002c01880cb024e0544003407187e212ac08681bb13e1016e029827501d60952029c4ab021a01c41f7805b00a60a6c0a587db037220dc63f8a3d0b2e046202dc07107de12ac37d8c0f111e225469983f50ace28f2029c07107de12ac086805b00a6041c41b83f518fe056c51e405380b60a4c14c868b1c4e0a64149805300e2058c4cc8a3d04e221fc15f85d9009a07c464c81e880b7014c03884ab021a01340e4883709aa041c02d810e839331fc0b68a3c80b70134029807107de0a4c14c868b032a266451e827109b221fc15f805b03910656255810d005205b4415889501ea039e26982730dee1bf40e8405380e2011c0298a3d13c621fa038c0e700e21a0437d821a80e301c4073829b021a1f6c41b817311fe165c5aa41738d962e82073c4ab021a05cc0738293020e20ec47685b31935039e0b980e70b2a088c0388195047626644ff857f0e2108ee07381730b2a1a0401485d90b660982111c6fb0532094a0cac5950df61a04255810d04f605fc11d88d511ba00040148cbf0dea088c4cc89ff04aa0a4c2bf855e82e7039c03888ff0b2e05cc134868b05060b240ca826a84d312ac0868299020e1b2c41b417381ce01c447f8163805204342ec804d100607c42398825109a314c31080f481cf01c4255810d08522e84026802902da20ac41b8c5301ea1354083812304e6043c06e8293053209ec0b9868b09b101c60868071053638ec3ed40958256317a038c053008e0094255810d012a01c434086fb0b2a0aac11d816304e6039c14981070d7e20cc09188ad0ad5039e13c827304d209ac00480e70afe0f7c20f849c80e30094255810d00e2058c158868b050609ac14982ac85630094255810d05320ab64ca810680e3169401284ab021a04ac0fa80f10d7e20944158293053232fc35e868b02de01c4138841100120f7a11dc23b01e90aae012812b090e172c078416385920a6434287d4812b011c25581630df6278c04a8891181d058e029842119660094255810d052e058c0a0812b0d6e1aa42e686be852f011c21c805e80a7011c086805305361f6c148c16d106d014e0238025095604344f2880300a620cc41288d504e613540838c5305260a64091812b05920e8c135832d0cfe1a2c39b86fb10810a3e1ef868f08561272118c02f04610a261f78458850f19640df42858b3225a2140cb2d1ba909fe38580a881432e842ed804d00522024457888711962064050427d95b60b14624426f849e03d2129c2530519099e13c8d8f0d690996023880484c7))) (q (q (ReplayFast.packedGroup 6 0x4413a80270e1600a40038597013200dc01a803d0866005407483ef0aa201da04cc027000e00d404c89070b2a1b1c0038027006a07ec48340a1800e165c2eb86831ab6197c46a4099800e00a4021c04d0a2500f613a85b10052001c2cb8027006e00d44f583ef01c212941f6887f104e22d401e80f700ee037409188431b79009e0088035021a010c15287ff004e013c050802f0846024c06584d9043e09cc04c40a1800e01b62cb818e804f004400680430ffe0a940038035004e08bc2ca87410142108c049843904e20afc25f81eb03e2013410a8849028a1f9c46c865900d90286008823c80870434003803504ea010c013804f00ea01e6017842300f1026610180f280eb165c61883f100521542021c1fb000d009e003803500ea16944ff83ef004e375200dc011023a040414980aa800f0044003801b0073089405e401b8022001c00d8035009a00e43fc8e4f0dee1c2c3878473045e166439e88dd0d4d00e602682c504ea00ac42b816d046100ae00886b502f6095a003c011003600d401582a5000e00445d084db09d202a2003c011006a006c01580a1009e00e42d880430106159c0c0810b10f610cc0668151035a001c21480cb03ed010e00880390b3200a401a801b0056028411785b1054a00dc1f7807f085228540218433057a1cf404c86a70dee02a425283ed10fe221c413883b03ee00f43a98123033d0266008801b00560a942d88039045e00d4050804f08520fbc03f8433006e28540218659017200a42ed88d511ba223465f8003098218b40fb803d03ba032c0a880988173004401487ff0bb60afc1388009019607dc31a882503c23222050c0110bb6085405083ef01be136c2748a690f4100e600d802b006a12540148031016a0044152870b015212bc25886650efe222416a81148063013405083ef050100ae01a82c50bb6006c2d8802b0d061ad442b85790b3208c2015c01b006216c413a8495005200ac01c84a503a621fc4398cc919220f4a01cc011003600d424a80290e1600c40278275058a176c05480e10526002c12b885710b235b426088d1085228540a880bb000e083c4e2402b8022006c01a849500521c2c2d08689006216c413a82c50bb60fbc03f8429142a10cc06986590cee038425283ed10fe221c6868cc9104e22bc41d88c304ae23443a9862d0526036c01581dd023a06c40ae82010366326404c4031858a013413e84bf0d06213423984948037004400d80310072393c04ac011021a0fc40414039802200c401a810d045e00e40278071010600bc2168079819603cc101821e80730044086801b0ffe0a9401a80750de200bc2168ba1012610e41f78271057e12fc4248d0d112633440af8a4f023900c6008801b0ffe0a9408680310ff2393c42a86f700520fc426c84a904e600e2018c01100360a9401a80790952087c443883b0ea6004410f887f104e32642d8804f0bb610a450a803101721d441c3813e80630434014803101ea0bd406582e7013101e6008801b054a1ffc01a8075085a2e84049843907de09c426c82bf0d6612fc08e88491a1a334203ac04d021a00a4239816d109a20ac25f816705ca03d200dc0350036004403a85b904ee0b14341825d0dea235442c84c1186210b408986a10dee1bfc0ba81bc80eb09dc162868304ba215c63f821e8037004403a8bc3003600d411b804d012a01e42164095821a081c03cc02906f901d601a810d00ea00bc216807910fe087a03cc275058a326441384bf01e6013c065407584ea00a4618882510561bd41fa8c911b0101b60c686a680a716c468d821e808b00342ff85fb0e6e214a01ac0110256009402281f5006a01b411785950e82014c3fc86f7114e00dc27185d900962f9c00180c11166058434f405380a601b600880350b72011409580750ff21c2c6d1810d004a03bc6298273128217540364075808a0094095807503520b140e74075821a368c1df406d802205a415f8811039e21242098829100d0166412882b1a660fd40c9818304bd011600880250256012c01a804500a6393c1bc81f680a7012c01282c51bae1ad2022c011006a1a2442a8045054a01d426c40458022012c01282c504ea11a44158857077e095c086817a806b00440258035045e016201ac011006a0a94025802513c616c432e887f03a6087c252827e806b012c01280790fad0036008800c804f21fc64c88aa8023011401b8027012a0fbc0758011003a0a6c25689e90ba221fc4438c9910ba20ec084814313ca03340a381a5096a048c1cb82c303e20bf41bd8741001602ea008c02700a6013c25689e9110e20ec3a9887f193221cc44285b301d602541f7804508060fdc2008b5b142a00a444e8597000e305c05d83d1002200d410c84110bb2113404489170cfe132c03640eb812a0fbc0138045006e03ac00e81b90d0227a42df887f0eea27940fe40eb812a0fbc013804501d627a443f887313ca159c11840eb812a009c00584ad13d221fc44389e510761d4c0758225142a02ea075c4ad004e27a4443883b0ea63434461887f13ca16cc04a800b0bb6009c0228037085228540f187fb01761dbc6274095804e005404a84ad13d231fc47480eb0d02072c50d40eb812a009c00e8015008a1c54070848d088612ea06bc1330a7102560138015086616cc022803708b212b44f4887f110e) (ReplayFast.packedGroup 6 0x1e0088001021a091c003800b0b2a1a0c0098027003616e401e86f70dfe003c51385890032004400685b90cde1fac3f8403d80020034254800b0d06001c2ca810d048e099c31b8253057e23541498d53186637c460a401b8bae014a00cc011005e15fc147400f8022047400d82931c49002e01380130016043412384a90002004400688ff07de003c0a280630a961534513843a801f0044000848f1332268c2dc8689074604cc72580dd001e006448a81550aba068a015c00116dd009e02680070052165c1f88a048027001c2ec8025021a07cc02689e304ca11a4419884d1056329c13781e880170004003810d0bae009c21c801311fe08541f7800b0b62087c254806f110e34cc68686f71076223c46188e51be2133c3168c870411009e00380290b2e008c0268215005211cc0888003109a206c10e81b510c1008e02380c6800f00040868247009a001c04a86f10046009c012861b00f5009e13c802680470434123804d000e0254015800117420fbc10a810f028a008a015c04d000e09e4012802786f232ba003c001000e009c3a78140804f000400684a90e9e0434123804d02da11cc014882b106e213407a80f1020e040c6f8827302460a4c127814312f60e4c0f68080800f00043a78007021a004c6ce8ba1021e15341f7814501b1004e026802500d1001e000810d009a05b423980291056213407880f502ce14540918a248003000401e802700260fdc22c40018022001c3ff810d0026000401e82c3005607c42dc801d08b201cc1f7837b0952212467c8893099a006a003c02b00021e64003803a807b004400080270026007402d870f07ee010c3ff81ff052600f441b809a807b000401e802a80b70004015805d029100ae0068011004e004c2dc8001003a06e47018e4f08661a0c32a8a1a804f004402d80370026000401582c3004e165c00e866f143611640c487f707de1cdc145405b802200ac1f8801300020b0c01381f10b2e007401483d310e232fc1bd807280870044000801d0e1e1e6414a803f90b2331c04d402b802200040a5802700260074014803f0e1e00ac021827b00ea1ffc1a681ff094a0a4c084883710660fd4413856703ae19bc11480d280870044000801d0296009c00985b9105a04fc2528293021220dc01ecd6d029100ae008803f000200743878027002616e4015804700b604ac0fa813f04c6354c01e403f82c6009e008800d0026000400e85b91c06009c44e8458804f00340088013000200742dc8e0308660b0c0a58ca9103620646bf8c990f3217ac3ff8573004e01841a6402780220034000814b002600742dc8e03086632a440d82c3103232642f585731a1a203a009c011004e000400e801304f600fc01b870f0086013c03683c1005e108c0498077142a24141fb807509ca11fc2bd857f0b0216a42cf8243023a0084019829e80ef009c036803f046101b6021801304f6009c000801d005201b403b83ef0ace21c465f8c2480ef004c000801d004e09ec021803f0052166403687410bae28542d88015086627ac03b84a503a621fc4398827116a075c0fb8ad702e101de008801d1a0d01d60008295038d01b650a82bd014d010e000814b058610e40f5403f802609ec013810d007e013c03c810d07e2154a01fc0a30001004e00081b9002600fc1f78027120e175c10982c303e206440f2403f802600040dc8027120e00a40218015086616c42eb821303e200fc424884d109e171c65c88cb03ae0a7431640438002010c0dc4049802210e400e8cf91a1a375412683ef007b0a4c04d401380220004013803d0146004a01ec00100da06e201ac047042e052c275402b84f60b62013c001186e21244148027025600944c24027802200040dc85d703ea00743838027006e06a42d8802b006a38840224035802200040dc8059025622cc45b8d330b8e074c0c984a50122097a015c1b9008e085c0a5843900b6205c05240278256009402440078dea23546ad40018022001c013802b045e16543a080350ff207c437b8075114e000401e40758022009c01a8c6a807b004400685b902be12943fc86f7054a1654117810d0d4e23546a98cbf0206070c0b78258806b001c0fd802b802200ac0138035007a0a943fc80110d12266435984d8807b001c0158027006a125c017803d002200d4027802b005e009c50d8a150416108c3b5808702ae04f201ec01104ea1a242d285b917c628bc4248cbf052605ec0c58d7f112622cc0a6813f021a32444ba841107be0fbc527402b8022009c0038597005200ac117874103f608e43fc88d50dee000c453804d09c61162015c0110052001c2cb80270b7200ac3fc815f0dee1c2c252810d195900ae00880270b72001c1628275007a01d40be802b094a21646638753041500f60088275004e001c03a817b145d009e0038035004e00dc04c8a15007a108c48283f709ca094423f403d8022009c04c85b1000e165c01e822f0e82028415281f100ee21fc0e984a50f4202a40b286f709cd01de0088007007a07c41178029004e00dc01a8827116a059403b403d802200a40038597004e02642d88035142a00dc385803d054a02a425281d303e221fc4438827116a20ec6de875301ce03c409181271ad100f6008800d004e1c2c01480070b2e00dc01a803d082201f40eb80c51596171c45b8980807b)) (q (ReplayFast.packedGroup 6 0x16c400a8433002e12940e988871a1a20ec4618352802f0044002800b1a0d004e00280090b32003c2eb80ad0826171c45b81f30089003e0048011000a001c0008029178a007a005c49f0013000c0008007017d001600e8003802600141fb800700061162002c011000e004c01b80170016042c00180050512020a002c011000e00340098017000608942dc804f0d121c2c08e82a10552286c22c8055046e01046218401000a00ac0ec4003800600040068007002e28540278013005e241421183f701fe1c6c043857d0afe00542488311064e1e8c39a848b08861442001c001000e00440098037002e002c0858009142a17640148597000608bc1068083001e03d41f78683104a20ac00a82a51a660fd46ba8433049a075c0b8865b0035000e00880070012165c0098037002e002c0858a150b62176438580270cb6000c107821900460fbc44e840101d219f42088117116e230c2fb862b0f4a1ea450540038022001c000800d0012009c32d80130e16165c0148017142a16c42ec803700460fbc44e80e9082201f41e8811710e222dc00181df0bf617dc0ea81dd0f522cd2011c0270062001c00a84330012009c32d8029002e008c0eb80090b2e00a42d885d910e2171c4468003116e18b40ee85fa8047008c01340318822008a013c01100020034009870b006e2d72011c011000e000401480150866005c0048a1500261ac400d85970b6202dc3858689006e002c08585d90046209445986d301ea17e405982730e6e19f42ce86ba8047001c00880130e1616c4699822703a5006e0038001002e002450a85b10bb207b404586d3104a223400181dd0c59005e000800d000e004c0048025002e08940f985d9009620144268d650f3e04941318458802f0004008800d002600dc0048017003608342ca8023041e014432c865b144e36c2011c011000e00040068009002e006c2ca822f0b62175c012804b1c32180441582c904821e7a00dc0130929005e00485d7002e083c0258df2802f002400b80198096027a00bc007004a00242098017024a042c00985b100b203c200bc007001a0004009803700120e8c0a880d50f3e068c15f8123039d004e00380110002004c00c8017044a12a4027810d08b2082c0398e4b07de050c2a680628033004400380170012165c30581430415005e0038001001a12a4009804f0012087c50a887f110e21cc41d8153194e1d4c0178423052613940438311063a0e3a009c007001a002401284a90722087c0e9822503e615cc0258e19100a20dc4268ca70ea6359412540098012004a005c0070002035a004c0070002004400b85b10bb61c9405a8019009e285430d82310852002c0fc8089024604c40048ddd153e0a14385808d047d00660128e191056301c0008007002e00dc1d180d50c7d005e00980070002023c0388a150c3636740878429001613942a6812318a612a40d688990fc1004e00880070071002e0008b50800f0044006800700160074387814b002e1ffc00983f7003224142bd857d023a0a4c04d8837103a32a4293844480330044003801307ee005c3ff800b003a1c3c0238025003207fc14989950135006600880070016007438780350092206a009c00100360064009859900161764072401b8022000400680190026001c005801d0e1e00dc056841310e221ec40b8815006a030c02f4019802200340008029001600740038037030a367415e81db0eb1005e0088013000e002c00e870f04f21a0c14a825b002e00fa009c001001a0044003800b003a1c3c0a5803700761d540ac8283092a1fb42bd80e30052124c1d9813f094a298c085813b05261afc4d689a7136e26ec4d989b90a360fcc1578533168d002e0008011002608bc005800707ee00645d089ff13321e2c106857b0afa15fc2c08a9f14821a9446a86f513a60a34516829309ba03f200cc0010022001c00980190b2a083400d8c6b00020044003800b07ee004c00c8595041a006c54f8009054a1ffc117807f00461bdc353800100220064003800b07ee004c2ca820d00361ffc1528a9f001201fc011870f0cb6175c21c85b1045e235446d88dd1a66205c6ba84c107da18c403285f88047004400380a9023a12c42bd820507bd006e0088025008e004c117860480330044000800d004a011c003800b07ee004c11780371966279470c8009103220ac42b8a9f01ee03d435a828d0246049415f829301f20e8c0d3838d01823492009c00b000e1252005c0010022002c0148007046a200c11688d5047203446db400b8052004c00c8a03002200040058007006e2304419801b02f60bbc035401b8002001c2ed82150b6210e431686590cb606fa00cc0010b42186c018807a80270064009400b80020a0c00540198052008a009c0010022011c003870b005200dc04b89e5100609cc40c882501ea03dc08581230746069c0d080c1028605540a7809d0a4e2c940e0400f90c61a92003c0110002043400387ff001e08f400987fd014620dc4198e4f1ada2074413886f003208444cc842310961764026827304da087456b80f28033004c3fe80671065004e0008011001e08f42548007021a2a7c15282c9045e004c4198827195e00944cc401380020034233810307463052007c0010022001c3ff8283001600740a587550e0e1aec2c9860b0b49002e00080111acd) (q (ReplayFast.packedGroup 4 0xd3425285d9004a008c70c804b106e2014084884d06963532004c01d0012005c00380050016003c006801100021ffc0ff82a70662286c22c80550cde100420182330fba076401680c88013006c00c8008803b000c0068017002600140078001032e017a00dc0170002004c0068005001e046a00bc00b002200143874013806e002e086800b0952004c002800d000200440078007143601cc6b18e03041e175400b802301d9005e00480030d063332009c00f002216e2007c013002e0fdc0048003001a001400080070022005c2d8870f006e004c1f781ab0ace21c40078401080634cc6a985d703a61294054829309460ecc3f687f10e6e1964231867b0b1a05dc09640178022001c0018001002e004c1f7821f0036067443f8433052a279407640178012004c1f780570acd004e0048003000a00440008007003a16c43878013002a110c00b85950bae007c6c487ff0426008c02789ff142a00bc211857b0b3e1c6c0d78175044200cc3ee4023804a390200fc003048a002200ec007002a10cc00dc0030b62087c4438d0d1076230c1aa8c28802f00040088005057a28840c44013800e0034002800100060044005870f006e004c50a80170cb21fc40c483b306120c8418f831b032e02bc0db40178022002400280070006002c00782490bae) (ReplayFast.packedGroup 3 0x17000a000c005800f000e0044000801d0ffe1c141a681ff096212bc1498009030e0034027802f002a0fbc1ff87dd0026128c41b8c7f07ce10cc1ec8019010a1554067851114aa0b3c4054019802e000c002800f000200440058009001a00541f7801d0ffe0d340ff82930026128c41b8c7f07ce10cc1ec8705026204e46ee4013800a001c0008013001a0ecc06684e0802b0014008800b001e00040038009001a00bc02783c1003a1ffc1a684af09621c146c480150922111c2888a5502620b3c01080b1024100360028011002e003c0058003003600743ff81ff0526)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529911 : (runProg 6 (evenMask 217) (s529911,get4 s529911 0) p529911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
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
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u35 (R u11 (R u1 Z103 1) 11) 35)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have u75 := (R u11 Z512 11)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u104 := (R Z5884 u40 40)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1121,(R Z5034 u76 76),Z1121,Z1121⟩,⟨(R u104 Z1861 104),Z5871,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2760⟩,⟨⟨Z292,Z3645,Z292,Z292⟩,⟨Z1319,Z5203,Z1319,Z1319⟩,(R u45 Z2095 45),(R u49 Z2895 49)⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z3890,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨Z1526,Z5438,Z1526,Z1526⟩,(R u109 Z2320 109),Z3073⟩,⟨⟨Z793,Z4881,Z793,Z793⟩,⟨Z1594,Z5652,Z1594,Z1594⟩,(R u113 Z2510 113),Z3242⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,(R u104 Z1962 104),Z2795⟩,⟨⟨(R Z323 u3 3),Z3761,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,(R u106 (R Z2187 u74 74) 106),(R Z2969 u42 42)⟩,⟨⟨Z665,Z4536,Z665,Z665⟩,⟨Z1542,Z5463,Z1542,Z1542⟩,(R u109 Z2358 109),Z3103⟩,⟨⟨(R Z826 u76 76),(R Z4919 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1633,Z5726,Z1633,Z1633⟩,(R u113 Z2553 113),Z3263⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3471,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1220 84),Z5140,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u104 Z2011 104),Z2828⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨Z1448,Z5318,Z1448,Z1448⟩,Z2249,Z3005⟩,⟨⟨(R Z722 u74 74),Z4762,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1561,Z5506,Z1561,Z1561⟩,(R u109 Z2420 109),Z3176⟩,⟨⟨(R u84 Z1009 84),(R Z4946 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5767,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u20 Z2641 20),Z3279⟩⟩,⟨⟨⟨Z261,Z3602,Z261,Z261⟩,⟨Z1262,Z5170,Z1262,Z1262⟩,(R u104 Z2067 104),(R Z2864 u40 40)⟩,⟨⟨(R u104 Z399 104),Z3850,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1500,Z5370,Z1500,Z1500⟩,Z2274,Z3033⟩,⟨⟨Z774,Z4811,Z774,Z774⟩,⟨Z1578,Z5582,Z1578,Z1578⟩,(R u104 Z2476 104),Z3204⟩,⟨⟨(R u21 Z1037 21),(R Z5004 u76 76),(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨(R u35 Z1770 35),Z5836,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u113 Z2713 113),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u85 85),(R Z5047 u76 76),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u109 Z1899 109),Z5879,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2777⟩,⟨⟨Z296,Z3654,Z296,Z296⟩,⟨Z1332,Z5210,Z1332,Z1332⟩,(R u109 Z2122 109),(R u113 Z2921 113)⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4148,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨Z1530,Z5449,Z1530,Z1530⟩,(R u109 Z2324 109),Z3080⟩,⟨⟨Z797,Z4896,Z797,Z797⟩,⟨Z1598,Z5662,Z1598,Z1598⟩,(R u113 Z2515 113),Z3248⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3415,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1177 u85 85),Z5080,(R Z1177 u85 85),(R Z1177 u85 85)⟩,(R u104 Z1966 104),Z2808⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,(R u35 (R u11 Z2198 11) 35),(R u106 Z2978 106)⟩,⟨⟨Z685,Z4552,Z685,Z685⟩,⟨Z1547,Z5483,Z1547,Z1547⟩,(R u109 (R u106 Z2362 106) 109),(R u109 Z3137 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1642,Z5739,Z1642,Z1642⟩,(R u113 Z2558 113),Z3267⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3521,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1227 84),Z5149,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2023,Z2832⟩,⟨⟨(R Z378 u40 40),Z3824,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1474,Z5326,Z1474,Z1474⟩,Z2261,Z3012⟩,⟨⟨Z732,Z4775,Z732,Z732⟩,⟨Z1565,Z5527,Z1565,Z1565⟩,(R u109 Z2424 109),Z3188⟩,⟨⟨(R u84 Z1013 84),(R Z4958 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1724,Z5785,Z1724,Z1724⟩,(R u84 Z2667 84),Z3283⟩⟩,⟨⟨⟨Z268,Z3609,Z268,Z268⟩,⟨Z1282,Z5182,Z1282,Z1282⟩,(R u104 Z2071 104),(R u104 Z2869 104)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3855,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1507,Z5393,Z1507,Z1507⟩,(R u106 Z2282 106),Z3043⟩,⟨⟨Z779,Z4834,Z779,Z779⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,(R u104 Z2481 104),Z3208⟩,⟨⟨(R u21 (R Z1048 u17 17) 21),(R Z5009 u76 76),(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u35 (R (R Z1788 u3 3) u33 33) 35),Z5857,(R u35 (R (R Z1788 u3 3) u33 33) 35),(R u35 (R (R Z1788 u3 3) u33 33) 35)⟩,Z2734,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1143 21),(R Z5052 u76 76),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1924,Z5885,Z1924,Z1924⟩,Z2781⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨(R Z1340 u74 74),Z5218,(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u106 Z2173 106),(R u113 Z2934 113)⟩,⟨⟨(R u10 Z578 10),Z4266,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1534,Z5453,Z1534,Z1534⟩,(R u109 Z2328 109),Z3086⟩,⟨⟨Z802,Z4902,Z802,Z802⟩,⟨Z1603,Z5699,Z1603,Z1603⟩,(R u113 Z2521 113),Z3255⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3422,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1181 u85 85),Z5090,(R Z1181 u85 85),(R Z1181 u85 85)⟩,Z1975,Z2812⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨(R u20 Z1414 20),Z5280,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2221,(R u106 Z2986 106)⟩,⟨⟨Z705,Z4708,Z705,Z705⟩,⟨Z1551,Z5497,Z1551,Z1551⟩,(R u45 Z2384 45),(R u109 Z3147 109)⟩,⟨⟨(R u84 Z923 84),(R Z4929 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1647,Z5745,Z1647,Z1647⟩,(R u49 (R u35 Z2587 35) 49),Z3271⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3553,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1239,Z5160,Z1239,Z1239⟩,(R u104 Z2059 104),Z2836⟩,⟨⟨(R u104 Z383 104),Z3830,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1480,Z5359,Z1480,Z1480⟩,(R Z2265 u42 42),Z3023⟩,⟨⟨Z758,Z4788,Z758,Z758⟩,⟨Z1570,Z5572,Z1570,Z1570⟩,(R Z2457 u40 40),Z3195⟩,⟨⟨(R u84 Z1017 84),(R Z4967 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1735 u33 33),Z5808,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u84 Z2674 84),Z3288⟩⟩,⟨⟨⟨Z272,Z3632,Z272,Z272⟩,⟨Z1287,Z5188,Z1287,Z1287⟩,(R u104 Z2075 104),(R u104 Z2876 104)⟩,⟨⟨(R (R u10 (R Z481 u9 9) 10) u42 42),Z3861,(R (R u10 (R Z481 u9 9) 10) u42 42),(R (R u10 (R Z481 u9 9) 10) u42 42)⟩,⟨Z1513,Z5411,Z1513,Z1513⟩,(R u45 Z2312 45),Z3049⟩,⟨⟨Z784,Z4857,Z784,Z784⟩,⟨Z1586,Z5605,Z1586,Z1586⟩,(R u49 Z2492 49),Z3218⟩,⟨⟨(R u21 Z1085 21),(R Z5015 u76 76),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u35 Z1820 35),Z5862,(R u35 Z1820 35),(R u35 Z1820 35)⟩,Z2750,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1163,(R Z5056 u76 76),Z1163,Z1163⟩,⟨(R u104 Z1953 104),Z5889,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2785⟩,⟨⟨Z310,Z3732,Z310,Z310⟩,⟨(R u11 Z1357 11),Z5224,(R u11 Z1357 11),(R u11 Z1357 11)⟩,(R u106 Z2183 106),Z2950⟩,⟨⟨(R u109 Z657 109),Z4326,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1538,Z5459,Z1538,Z1538⟩,(R u45 Z2333 45),Z3095⟩,⟨⟨Z813,(R Z4912 u76 76),Z813,Z813⟩,⟨Z1609,Z5707,Z1609,Z1609⟩,(R u49 Z2530 49),Z3259⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3428,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1213 84),Z5100,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u35 Z1996 35),Z2821⟩,⟨⟨Z349,Z3814,Z349,Z349⟩,⟨(R u84 Z1431 84),Z5309,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2240 u75 75) u99 99),(R u106 Z2992 106)⟩,⟨⟨Z717,(R Z4743 u76 76),Z717,Z717⟩,⟨Z1555,Z5501,Z1555,Z1555⟩,(R u109 Z2410 109),Z3167⟩,⟨⟨Z988,(R Z4935 u76 76),Z988,Z988⟩,⟨Z1655,Z5749,Z1655,Z1655⟩,(R u113 Z2612 113),Z3275⟩⟩,⟨⟨⟨Z247,Z3560,Z247,Z247⟩,⟨(R Z1257 u17 17),Z5166,(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R u104 Z2063 104),Z2840⟩,⟨⟨(R u104 Z392 104),Z3845,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1495 u85 85),Z5365,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u106 Z2269 106),Z3028⟩,⟨⟨Z770,Z4804,Z770,Z770⟩,⟨Z1574,Z5578,Z1574,Z1574⟩,(R u104 Z2466 104),Z3199⟩,⟨⟨(R u84 Z1022 84),(R Z4987 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1751,Z5815,Z1751,Z1751⟩,(R u49 (R u21 Z2688 21) 49),Z3293⟩⟩,⟨⟨⟨Z286,Z3639,Z286,Z286⟩,⟨(R u10 Z1298 10),Z5192,(R u10 Z1298 10),(R u10 Z1298 10)⟩,(R u104 Z2079 104),(R u104 Z2883 104)⟩,⟨⟨(R u11 Z518 11),Z3881,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1522,Z5416,Z1522,Z1522⟩,(R u109 Z2316 109),Z3053⟩,⟨⟨Z789,Z4875,Z789,Z789⟩,⟨Z1590,Z5643,Z1590,Z1590⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3236⟩,⟨⟨Z1117,(R Z5026 u76 76),Z1117,Z1117⟩,⟨(R u104 Z1856 104),Z5867,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2756,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3324,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1122,(R Z5035 u76 76),Z1122,Z1122⟩,⟨(R u104 Z1862 104),Z5873,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2764⟩,⟨⟨Z293,Z3647,Z293,Z293⟩,⟨Z1321,Z5204,Z1321,Z1321⟩,(R u109 (R u106 Z2110 106) 109),(R u49 Z2902 49)⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z3891,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨Z1527,Z5441,Z1527,Z1527⟩,(R u109 Z2321 109),Z3077⟩,⟨⟨Z794,Z4892,Z794,Z794⟩,⟨Z1595,Z5658,Z1595,Z1595⟩,(R u113 Z2511 113),Z3243⟩⟩,⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨Z1174,Z5073,Z1174,Z1174⟩,(R u104 Z1963 104),Z2797⟩,⟨⟨(R Z325 u3 3),Z3762,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1378,Z5263,Z1378,Z1378⟩,(R u106 (R Z2188 u74 74) 106),(R Z2970 u42 42)⟩,⟨⟨Z671,Z4538,Z671,Z671⟩,⟨Z1543,Z5472,Z1543,Z1543⟩,(R u109 Z2359 109),Z3104⟩,⟨⟨Z827,(R Z4921 u76 76),Z827,Z827⟩,⟨Z1635,Z5727,Z1635,Z1635⟩,(R u113 Z2554 113),Z3264⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3473,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1221 84),Z5144,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u104 Z2012 104),Z2829⟩,⟨⟨Z355,Z3821,Z355,Z355⟩,⟨(R u21 Z1449 21),Z5319,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2251,Z3006⟩,⟨⟨Z724,Z4764,Z724,Z724⟩,⟨Z1562,Z5507,Z1562,Z1562⟩,(R u109 Z2421 109),Z3178⟩,⟨⟨(R u84 Z1010 84),(R Z4948 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5775,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u20 Z2646 20),Z3280⟩⟩,⟨⟨⟨Z262,Z3604,Z262,Z262⟩,⟨Z1264,Z5171,Z1264,Z1264⟩,(R u104 Z2068 104),(R Z2865 u40 40)⟩,⟨⟨Z400,Z3852,Z400,Z400⟩,⟨Z1503,Z5371,Z1503,Z1503⟩,Z2276,Z3034⟩,⟨⟨(R Z775 u75 75),Z4812,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1579,Z5583,Z1579,Z1579⟩,(R u104 Z2478 104),Z3205⟩,⟨⟨(R u21 (R Z1044 u17 17) 21),(R Z5006 u76 76),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u35 Z1771 35),Z5853,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u113 Z2718 113),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u85 85),(R Z5048 u76 76),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u109 Z1911 109),Z5880,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2778⟩,⟨⟨Z297,Z3677,Z297,Z297⟩,⟨(R Z1335 u74 74),Z5211,(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u106 Z2164 106),(R u113 Z2928 113)⟩,⟨⟨(R u11 (R u10 Z566 10) 11),Z4212,(R u11 (R u10 Z566 10) 11),(R u11 (R u10 Z566 10) 11)⟩,⟨Z1531,Z5450,Z1531,Z1531⟩,(R u109 Z2325 109),Z3081⟩,⟨⟨Z798,Z4897,Z798,Z798⟩,⟨Z1599,Z5679,Z1599,Z1599⟩,(R u113 Z2516 113),Z3250⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1178 u85 85),Z5083,(R Z1178 u85 85),(R Z1178 u85 85)⟩,Z1968,Z2809⟩,⟨⟨Z336,Z3769,Z336,Z336⟩,⟨(R Z1388 u75 75),Z5267,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u11 Z2199 11),Z2979⟩,⟨⟨(R u10 Z688 10),Z4694,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1548,Z5484,Z1548,Z1548⟩,(R u109 Z2363 109),(R u109 Z3139 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1644,Z5742,Z1644,Z1644⟩,Z2574,Z3268⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3522,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1232,Z5153,Z1232,Z1232⟩,(R Z2029 u99 99),Z2833⟩,⟨⟨(R Z379 u40 40),Z3825,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1476,Z5329,Z1476,Z1476⟩,Z2262,Z3020⟩,⟨⟨(R u11 Z741 11),Z4780,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1567,Z5529,Z1567,Z1567⟩,Z2435,Z3189⟩,⟨⟨(R u84 Z1014 84),(R Z4961 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1725,Z5787,Z1725,Z1725⟩,(R u84 Z2669 84),Z3284⟩⟩,⟨⟨⟨Z269,Z3610,Z269,Z269⟩,⟨Z1283,Z5183,Z1283,Z1283⟩,(R u104 Z2072 104),Z2870⟩,⟨⟨(R u10 Z471 10),Z3856,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1508,Z5408,Z1508,Z1508⟩,Z2285,Z3046⟩,⟨⟨Z781,Z4838,Z781,Z781⟩,⟨Z1583,Z5597,Z1583,Z1583⟩,Z2484,Z3210⟩,⟨⟨(R u21 (R Z1049 u17 17) 21),(R Z5010 u76 76),(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u35 (R (R Z1789 u3 3) u33 33) 35),Z5858,(R u35 (R (R Z1789 u3 3) u33 33) 35),(R u35 (R (R Z1789 u3 3) u33 33) 35)⟩,Z2737,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1144 21),(R Z5053 u76 76),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1943,Z5886,Z1943,Z1943⟩,Z2782⟩,⟨⟨Z304,Z3727,Z304,Z304⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,(R u106 Z2174 106),(R u113 Z2937 113)⟩,⟨⟨(R u109 Z648 109),Z4270,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1535,Z5455,Z1535,Z1535⟩,Z2329,Z3088⟩,⟨⟨Z803,(R Z4907 u76 76),Z803,Z803⟩,⟨Z1604,Z5700,Z1604,Z1604⟩,Z2522,Z3256⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3424,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1188 20),Z5091,(R u20 Z1188 20),(R u20 Z1188 20)⟩,Z1977,Z2813⟩,⟨⟨Z346,Z3810,Z346,Z346⟩,⟨(R u84 Z1422 84),Z5284,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2237 u75 75) u99 99),(R u106 Z2988 106)⟩,⟨⟨Z711,Z4718,Z711,Z711⟩,⟨Z1552,Z5498,Z1552,Z1552⟩,(R u45 Z2385 45),(R u109 Z3151 109)⟩,⟨⟨Z934,(R Z4932 u76 76),Z934,Z934⟩,⟨Z1648,Z5746,Z1648,Z1648⟩,(R u49 (R u35 Z2589 35) 49),Z3272⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3555,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,Z5162,Z1242,Z1242⟩,(R u104 Z2060 104),Z2837⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1485,Z5361,Z1485,Z1485⟩,(R Z2266 u42 42),Z3024⟩,⟨⟨Z759,Z4795,Z759,Z759⟩,⟨Z1571,Z5573,Z1571,Z1571⟩,(R Z2459 u40 40),Z3196⟩,⟨⟨(R u84 Z1018 84),(R Z4970 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1736 u33 33) u42 42),Z5810,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2675,Z3290⟩⟩,⟨⟨⟨Z273,Z3633,Z273,Z273⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,(R u104 Z2076 104),(R u104 Z2878 104)⟩,⟨⟨(R (R u10 (R Z482 u9 9) 10) u42 42),Z3866,(R (R u10 (R Z482 u9 9) 10) u42 42),(R (R u10 (R Z482 u9 9) 10) u42 42)⟩,⟨Z1514,Z5413,Z1514,Z1514⟩,(R u109 Z2313 109),Z3050⟩,⟨⟨Z785,Z4858,Z785,Z785⟩,⟨Z1587,Z5606,Z1587,Z1587⟩,(R u49 Z2495 49),Z3220⟩,⟨⟨(R u21 Z1086 21),(R Z5016 u76 76),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u35 Z1821 35),Z5863,(R u35 Z1821 35),(R u35 Z1821 35)⟩,Z2751,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3385,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1164,Z5058,Z1164,Z1164⟩,⟨(R u104 Z1954 104),Z5890,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2786⟩,⟨⟨Z320,Z3737,Z320,Z320⟩,⟨(R u11 Z1360 11),Z5241,(R u11 Z1360 11),(R u11 Z1360 11)⟩,(R u106 (R Z2184 u74 74) 106),Z2953⟩,⟨⟨(R u109 Z660 109),Z4328,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1539,Z5460,Z1539,Z1539⟩,(R u45 Z2339 45),Z3099⟩,⟨⟨Z819,(R Z4913 u76 76),Z819,Z819⟩,⟨Z1610,Z5714,Z1610,Z1610⟩,(R u113 Z2549 113),Z3260⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3430,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1214 84),Z5101,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R Z2001 u40 40),Z2822⟩,⟨⟨Z350,Z3816,Z350,Z350⟩,⟨(R u84 Z1435 84),Z5311,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2241 u75 75) u99 99),Z2994⟩,⟨⟨(R Z719 u74 74),(R Z4745 u76 76),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1556,Z5502,Z1556,Z1556⟩,(R u109 Z2411 109),Z3169⟩,⟨⟨(R u20 Z1002 20),(R Z4936 u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1656,Z5750,Z1656,Z1656⟩,(R u113 Z2614 113),Z3276⟩⟩,⟨⟨⟨Z251,Z3598,Z251,Z251⟩,⟨(R (R Z1259 u9 9) u17 17),Z5167,(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩,(R u104 Z2064 104),Z2842⟩,⟨⟨Z393,Z3847,Z393,Z393⟩,⟨(R Z1497 u85 85),Z5367,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u106 Z2270 106),Z3029⟩,⟨⟨(R Z771 u75 75),Z4808,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1575,Z5579,Z1575,Z1575⟩,(R u104 Z2469 104),Z3201⟩,⟨⟨(R u21 Z1025 21),(R Z4990 u76 76),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u106 Z1752 106),Z5816,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u49 (R u21 Z2694 21) 49),Z3295⟩⟩,⟨⟨⟨Z288,Z3641,Z288,Z288⟩,⟨(R u10 Z1307 10),Z5193,(R u10 Z1307 10),(R u10 Z1307 10)⟩,(R u104 Z2080 104),(R u104 Z2886 104)⟩,⟨⟨(R u11 Z519 11),Z3885,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1523,Z5429,Z1523,Z1523⟩,(R u109 Z2317 109),Z3055⟩,⟨⟨Z790,Z4877,Z790,Z790⟩,⟨Z1591,Z5646,Z1591,Z1591⟩,(R u113 Z2506 113),Z3238⟩,⟨⟨Z1118,(R Z5030 u76 76),Z1118,Z1118⟩,⟨(R u104 Z1857 104),Z5868,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2757,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u85 85),(R Z5045 u76 76),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1868 u99 99),Z5874,(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2771⟩,⟨⟨Z294,Z3649,Z294,Z294⟩,⟨Z1323,Z5206,Z1323,Z1323⟩,(R u109 (R u106 Z2115 106) 109),(R u49 Z2908 49)⟩,⟨⟨(R u11 (R Z535 u9 9) 11),(R Z4054 u76 76),(R u11 (R Z535 u9 9) 11),(R u11 (R Z535 u9 9) 11)⟩,⟨Z1528,Z5442,Z1528,Z1528⟩,(R u109 Z2322 109),Z3078⟩,⟨⟨Z795,Z4893,Z795,Z795⟩,⟨Z1596,Z5659,Z1596,Z1596⟩,(R u113 Z2512 113),Z3244⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3412,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1175,Z5077,Z1175,Z1175⟩,(R u104 Z1964 104),Z2801⟩,⟨⟨(R Z326 u3 3),Z3763,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1380,Z5264,Z1380,Z1380⟩,Z2189,(R Z2971 u42 42)⟩,⟨⟨(R u10 Z682 10),Z4540,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1545,Z5475,Z1545,Z1545⟩,(R u109 (R u106 Z2360 106) 109),(R u45 Z3121 45)⟩,⟨⟨(R Z828 u76 76),(R Z4922 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1636,Z5729,Z1636,Z1636⟩,(R u113 Z2556 113),Z3265⟩⟩,⟨⟨⟨Z194,Z3517,Z194,Z194⟩,⟨(R u84 Z1225 84),Z5146,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u104 Z2013 104),Z2830⟩,⟨⟨(R Z375 u40 40),Z3822,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u21 Z1452 21),Z5322,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z2259,Z3009⟩,⟨⟨(R u11 Z729 11),Z4769,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1563,Z5508,Z1563,Z1563⟩,(R u109 Z2422 109),Z3185⟩,⟨⟨(R u84 Z1011 84),(R Z4949 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5778,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u20 Z2647 20),Z3281⟩⟩,⟨⟨⟨Z263,Z3606,Z263,Z263⟩,⟨Z1267,Z5180,Z1267,Z1267⟩,(R u104 Z2069 104),(R Z2866 u40 40)⟩,⟨⟨(R u65 Z449 65),Z3853,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,(R u106 Z2279 106),Z3035⟩,⟨⟨(R Z776 u75 75),Z4818,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1580,Z5584,Z1580,Z1580⟩,(R u104 Z2479 104),Z3206⟩,⟨⟨(R u21 (R Z1045 u17 17) 21),(R Z5007 u76 76),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5854,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u113 Z2719 113),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u85 85),(R Z5049 u76 76),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u109 Z1912 109),Z5881,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2779⟩,⟨⟨Z298,Z3680,Z298,Z298⟩,⟨(R Z1338 u74 74),Z5214,(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u106 Z2165 106),(R u113 Z2930 113)⟩,⟨⟨(R u11 (R u10 Z569 10) 11),Z4250,(R u11 (R u10 Z569 10) 11),(R u11 (R u10 Z569 10) 11)⟩,⟨Z1532,Z5451,Z1532,Z1532⟩,(R u109 Z2326 109),Z3082⟩,⟨⟨Z799,Z4899,Z799,Z799⟩,⟨Z1601,Z5697,Z1601,Z1601⟩,(R u113 Z2517 113),Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3418,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1179 u85 85),Z5085,(R Z1179 u85 85),(R Z1179 u85 85)⟩,Z1969,Z2810⟩,⟨⟨Z340,Z3771,Z340,Z340⟩,⟨(R Z1392 u75 75),Z5268,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u35 (R u11 Z2209 11) 35),Z2983⟩,⟨⟨Z699,Z4696,Z699,Z699⟩,⟨Z1549,Z5485,Z1549,Z1549⟩,(R u109 Z2364 109),(R u109 Z3141 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4927 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,Z5743,Z1645,Z1645⟩,Z2575,Z3269⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3524,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1235,Z5155,Z1235,Z1235⟩,(R u104 Z2057 104),Z2834⟩,⟨⟨Z381,Z3826,Z381,Z381⟩,⟨Z1477,Z5341,Z1477,Z1477⟩,(R Z2263 u42 42),Z3021⟩,⟨⟨Z752,Z4782,Z752,Z752⟩,⟨Z1568,Z5543,Z1568,Z1568⟩,Z2454,Z3191⟩,⟨⟨(R u84 Z1015 84),(R Z4962 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5792,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u84 Z2670 84),Z3286⟩⟩,⟨⟨⟨Z270,Z3612,Z270,Z270⟩,⟨Z1285,Z5185,Z1285,Z1285⟩,(R u104 Z2073 104),Z2871⟩,⟨⟨(R u10 Z476 10),Z3857,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨Z1511,Z5409,Z1511,Z1511⟩,(R Z2293 u76 76),Z3047⟩,⟨⟨Z782,Z4854,Z782,Z782⟩,⟨Z1584,Z5602,Z1584,Z1584⟩,(R u49 Z2490 49),Z3211⟩,⟨⟨Z1076,(R Z5011 u76 76),Z1076,Z1076⟩,⟨(R u35 (R (R Z1791 u3 3) u33 33) 35),Z5859,(R u35 (R (R Z1791 u3 3) u33 33) 35),(R u35 (R (R Z1791 u3 3) u33 33) 35)⟩,Z2748,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1145 21),(R Z5054 u76 76),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R Z1946 u40 40),Z5887,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2783⟩,⟨⟨Z308,Z3729,Z308,Z308⟩,⟨(R u11 Z1353 11),Z5220,(R u11 Z1353 11),(R u11 Z1353 11)⟩,(R u106 Z2176 106),(R u113 Z2939 113)⟩,⟨⟨(R u109 Z651 109),Z4272,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1536,Z5456,Z1536,Z1536⟩,(R u45 Z2331 45),Z3090⟩,⟨⟨Z806,(R Z4909 u76 76),Z806,Z806⟩,⟨Z1605,Z5703,Z1605,Z1605⟩,(R u49 Z2527 49),Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3425,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1201 20),Z5097,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u35 Z1989 35),Z2815⟩,⟨⟨Z347,Z3811,Z347,Z347⟩,⟨(R u84 Z1425 84),Z5302,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2238 u75 75),(R u106 Z2989 106)⟩,⟨⟨Z712,Z4720,Z712,Z712⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,(R u45 Z2396 45),Z3153⟩,⟨⟨(R u84 Z967 84),(R Z4933 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1653,Z5747,Z1653,Z1653⟩,(R u113 Z2602 113),Z3273⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3557,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1248,Z5163,Z1248,Z1248⟩,(R u104 Z2061 104),Z2838⟩,⟨⟨(R u104 Z388 104),Z3842,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1486,Z5363,Z1486,Z1486⟩,Z2267,Z3025⟩,⟨⟨Z760,Z4801,Z760,Z760⟩,⟨Z1572,Z5574,Z1572,Z1572⟩,(R Z2460 u40 40),Z3197⟩,⟨⟨(R u84 Z1019 84),(R Z4973 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5813,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,Z2681,Z3291⟩⟩,⟨⟨⟨Z284,Z3635,Z284,Z284⟩,⟨(R u10 Z1294 10),Z5190,(R u10 Z1294 10),(R u10 Z1294 10)⟩,(R u104 Z2077 104),(R u104 Z2880 104)⟩,⟨⟨(R (R u10 (R Z483 u9 9) 10) u42 42),Z3868,(R (R u10 (R Z483 u9 9) 10) u42 42),(R (R u10 (R Z483 u9 9) 10) u42 42)⟩,⟨Z1517,Z5414,Z1517,Z1517⟩,(R u109 Z2314 109),Z3051⟩,⟨⟨Z786,Z4866,Z786,Z786⟩,⟨Z1588,Z5607,Z1588,Z1588⟩,(R u49 Z2496 49),Z3229⟩,⟨⟨Z1096,(R Z5019 u76 76),Z1096,Z1096⟩,⟨(R Z1844 u40 40),Z5864,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2754,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z5062,Z1165,Z1165⟩,Z1957,Z2787⟩,⟨⟨(R Z321 u3 3),Z3756,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,(R u106 (R Z2185 u74 74) 106),(R Z2967 u42 42)⟩,⟨⟨(R u109 Z663 109),Z4402,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1540,Z5461,Z1540,Z1540⟩,(R u109 (R u106 Z2356 106) 109),Z3100⟩,⟨⟨(R Z824 u76 76),(R Z4915 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1616,Z5716,Z1616,Z1616⟩,(R u113 Z2550 113),Z3261⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3469,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1215 84),Z5113,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u104 Z2006 104),Z2823⟩,⟨⟨Z351,Z3817,Z351,Z351⟩,⟨(R u84 Z1438 84),Z5315,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2242,Z2999⟩,⟨⟨(R Z720 u74 74),(R Z4747 u76 76),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,(R u109 Z2412 109),Z3171⟩,⟨⟨(R u84 Z1007 84),(R Z4940 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1657,Z5751,Z1657,Z1657⟩,(R u113 Z2616 113),Z3277⟩⟩,⟨⟨⟨Z258,Z3599,Z258,Z258⟩,⟨(R (R Z1260 u9 9) u17 17),Z5168,(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,(R u104 Z2065 104),(R Z2861 u40 40)⟩,⟨⟨(R u104 Z394 104),Z3848,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1498 u85 85),Z5368,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u106 Z2271 106),Z3031⟩,⟨⟨(R Z772 u75 75),Z4809,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1576,Z5580,Z1576,Z1576⟩,(R u104 Z2470 104),Z3202⟩,⟨⟨(R u21 Z1026 21),(R Z4991 u76 76),(R u21 Z1026 21),(R u21 Z1026 21)⟩,⟨(R u106 Z1753 106),Z5833,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2708 113),Z3296⟩⟩,⟨⟨⟨Z290,Z3642,Z290,Z290⟩,⟨Z1315,Z5197,Z1315,Z1315⟩,(R u104 Z2081 104),Z2888⟩,⟨⟨(R u11 Z522 11),Z3887,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1524,Z5432,Z1524,Z1524⟩,(R u109 Z2318 109),Z3058⟩,⟨⟨Z791,Z4879,Z791,Z791⟩,⟨Z1592,Z5648,Z1592,Z1592⟩,(R u113 Z2507 113),Z3239⟩,⟨⟨Z1119,(R Z5031 u76 76),Z1119,Z1119⟩,⟨Z1858,Z5869,Z1858,Z1858⟩,Z2758,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u85 85),(R Z5046 u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u45 Z1873 45),Z5877,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2773⟩,⟨⟨Z295,Z3651,Z295,Z295⟩,⟨Z1327,Z5207,Z1327,Z1327⟩,(R u109 (R u106 Z2116 106) 109),Z2916⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R Z4098 u76 76),(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,(R u109 Z2323 109),Z3079⟩,⟨⟨Z796,Z4894,Z796,Z796⟩,⟨Z1597,Z5661,Z1597,Z1597⟩,(R u113 Z2514 113),Z3246⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1176 u85 85),Z5078,(R Z1176 u85 85),(R Z1176 u85 85)⟩,(R u104 Z1965 104),Z2807⟩,⟨⟨Z334,Z3765,Z334,Z334⟩,⟨Z1382,Z5265,Z1382,Z1382⟩,(R u35 Z2197 35),(R Z2972 u42 42)⟩,⟨⟨(R u10 Z683 10),Z4550,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1546,Z5480,Z1546,Z1546⟩,(R u109 (R u106 Z2361 106) 109),(R u109 Z3134 109)⟩,⟨⟨(R Z829 u76 76),(R Z4923 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1638,Z5730,Z1638,Z1638⟩,(R u113 Z2557 113),Z3266⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3519,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1226 84),Z5147,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2019,Z2831⟩,⟨⟨(R Z377 u40 40),Z3823,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u21 Z1458 21),Z5325,(R u21 Z1458 21),(R u21 Z1458 21)⟩,Z2260,Z3011⟩,⟨⟨(R u11 Z730 11),Z4773,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1564,Z5515,Z1564,Z1564⟩,(R u109 Z2423 109),Z3186⟩,⟨⟨(R u84 Z1012 84),(R Z4955 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,(R u20 Z2648 20),Z3282⟩⟩,⟨⟨⟨Z267,Z3608,Z267,Z267⟩,⟨Z1280,Z5181,Z1280,Z1280⟩,(R u104 Z2070 104),Z2868⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,Z5389,Z1506,Z1506⟩,(R u106 Z2280 106),Z3042⟩,⟨⟨Z777,Z4820,Z777,Z777⟩,⟨Z1581,Z5585,Z1581,Z1581⟩,Z2480,Z3207⟩,⟨⟨(R u21 (R Z1046 u17 17) 21),(R Z5008 u76 76),(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5856,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,(R Z2731 u85 85),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z5051 u76 76),Z1129,Z1129⟩,⟨Z1920,Z5882,Z1920,Z1920⟩,Z2780⟩,⟨⟨Z299,Z3725,Z299,Z299⟩,⟨(R Z1339 u74 74),Z5217,(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u106 Z2170 106),(R u113 Z2933 113)⟩,⟨⟨(R u11 Z572 11),Z4252,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨Z1533,Z5452,Z1533,Z1533⟩,(R u109 Z2327 109),Z3084⟩,⟨⟨Z800,Z4900,Z800,Z800⟩,⟨Z1602,Z5698,Z1602,Z1602⟩,(R u113 Z2518 113),Z3254⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,Z5086,Z1180,Z1180⟩,Z1970,Z2811⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨(R u20 Z1409 20),Z5277,(R u20 Z1409 20),(R u20 Z1409 20)⟩,Z2218,(R u106 Z2984 106)⟩,⟨⟨Z700,Z4706,Z700,Z700⟩,⟨Z1550,Z5487,Z1550,Z1550⟩,(R u109 Z2365 109),(R u109 Z3145 109)⟩,⟨⟨(R u84 Z920 84),(R Z4928 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1646,Z5744,Z1646,Z1646⟩,(R u49 Z2586 49),Z3270⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3525,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,Z5157,Z1236,Z1236⟩,(R u104 Z2058 104),Z2835⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,⟨Z1479,Z5352,Z1479,Z1479⟩,(R Z2264 u42 42),Z3022⟩,⟨⟨Z753,Z4784,Z753,Z753⟩,⟨Z1569,Z5564,Z1569,Z1569⟩,(R Z2456 u40 40),Z3193⟩,⟨⟨(R u84 Z1016 84),(R Z4964 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1734 u33 33) u42 42),Z5806,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u84 Z2673 84),Z3287⟩⟩,⟨⟨⟨Z271,Z3613,Z271,Z271⟩,⟨Z1286,Z5186,Z1286,Z1286⟩,(R u104 Z2074 104),(R u104 Z2874 104)⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3860,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨Z1512,Z5410,Z1512,Z1512⟩,(R u45 Z2297 45),Z3048⟩,⟨⟨Z783,Z4855,Z783,Z783⟩,⟨Z1585,Z5604,Z1585,Z1585⟩,(R u49 Z2491 49),Z3216⟩,⟨⟨(R u21 Z1084 21),(R Z5013 u76 76),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1818,Z5861,Z1818,Z1818⟩,Z2749,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,(R Z5055 u76 76),Z1149,Z1149⟩,⟨(R u104 Z1951 104),Z5888,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2784⟩,⟨⟨Z309,Z3730,Z309,Z309⟩,⟨Z1354,Z5221,Z1354,Z1354⟩,(R u106 Z2179 106),Z2946⟩,⟨⟨(R u109 Z654 109),Z4322,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1537,Z5458,Z1537,Z1537⟩,(R u45 Z2332 45),Z3094⟩,⟨⟨Z807,(R Z4910 u76 76),Z807,Z807⟩,⟨Z1606,Z5704,Z1606,Z1606⟩,(R u49 Z2528 49),Z3258⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3427,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1209 84),Z5098,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u35 Z1994 35),Z2819⟩,⟨⟨Z348,Z3813,Z348,Z348⟩,⟨(R u84 Z1429 84),Z5308,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2239 u75 75) u99 99),(R u106 Z2991 106)⟩,⟨⟨Z713,(R Z4740 u76 76),Z713,Z713⟩,⟨Z1554,Z5500,Z1554,Z1554⟩,(R u109 Z2409 109),Z3158⟩,⟨⟨(R u84 Z969 84),(R Z4934 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,Z5748,Z1654,Z1654⟩,(R u113 Z2603 113),Z3274⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3559,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1256 u9 9) u17 17),Z5164,(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩,(R u104 Z2062 104),Z2839⟩,⟨⟨(R u104 Z389 104),Z3843,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1494 u85 85),Z5364,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2268 u42 42),Z3026⟩,⟨⟨Z764,Z4802,Z764,Z764⟩,⟨Z1573,Z5577,Z1573,Z1573⟩,(R Z2461 u40 40),Z3198⟩,⟨⟨(R u84 Z1020 84),(R Z4975 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u106 Z1749 106),Z5814,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2682 49),Z3292⟩⟩,⟨⟨⟨Z285,Z3637,Z285,Z285⟩,⟨Z1295,Z5191,Z1295,Z1295⟩,(R u104 Z2078 104),(R u104 Z2882 104)⟩,⟨⟨(R (R u10 (R Z484 u9 9) 10) u42 42),Z3880,(R (R u10 (R Z484 u9 9) 10) u42 42),(R (R u10 (R Z484 u9 9) 10) u42 42)⟩,⟨Z1521,Z5415,Z1521,Z1521⟩,(R u109 Z2315 109),Z3052⟩,⟨⟨Z788,Z4872,Z788,Z788⟩,⟨Z1589,Z5640,Z1589,Z1589⟩,(R u49 Z2499 49),Z3235⟩,⟨⟨Z1116,(R Z5025 u76 76),Z1116,Z1116⟩,⟨(R u104 Z1855 104),Z5865,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2755,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,Z5065,Z1172,Z1172⟩,(R u104 Z1961 104),Z2789⟩,⟨⟨(R Z322 u3 3),Z3760,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1371,Z5248,Z1371,Z1371⟩,(R u106 (R Z2186 u74 74) 106),Z2968⟩,⟨⟨(R u109 Z664 109),Z4422,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,(R u109 Z2357 109),Z3101⟩,⟨⟨(R Z825 u76 76),(R Z4917 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1622,Z5724,Z1622,Z1622⟩,(R u113 Z2551 113),Z3262⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3470,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),Z5136,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u104 Z2007 104),Z2827⟩,⟨⟨Z352,Z3818,Z352,Z352⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,Z2248,Z3000⟩,⟨⟨Z721,Z4753,Z721,Z721⟩,⟨Z1560,Z5505,Z1560,Z1560⟩,(R u109 Z2419 109),Z3173⟩,⟨⟨(R u84 Z1008 84),(R Z4941 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1658,Z5752,Z1658,Z1658⟩,(R Z2626 u99 99),Z3278⟩⟩,⟨⟨⟨Z260,Z3601,Z260,Z260⟩,⟨(R (R Z1261 u9 9) u17 17),Z5169,(R (R Z1261 u9 9) u17 17),(R (R Z1261 u9 9) u17 17)⟩,(R u104 Z2066 104),(R Z2863 u40 40)⟩,⟨⟨(R u104 Z395 104),Z3849,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1499 u85 85),Z5369,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2273,Z3032⟩,⟨⟨(R Z773 u75 75),Z4810,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1577,Z5581,Z1577,Z1577⟩,(R u104 Z2472 104),Z3203⟩,⟨⟨(R u21 Z1031 21),(R Z4998 u76 76),(R u21 Z1031 21),(R u21 Z1031 21)⟩,⟨Z1761,Z5834,Z1761,Z1761⟩,(R u113 Z2712 113),Z3298⟩⟩,⟨⟨⟨Z291,Z3644,Z291,Z291⟩,⟨Z1318,Z5199,Z1318,Z1318⟩,(R u104 Z2082 104),Z2893⟩,⟨⟨(R u11 Z531 11),Z3888,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1525,Z5435,Z1525,Z1525⟩,(R u109 Z2319 109),Z3064⟩,⟨⟨Z792,Z4880,Z792,Z792⟩,⟨Z1593,Z5649,Z1593,Z1593⟩,(R u113 Z2508 113),Z3241⟩,⟨⟨Z1120,(R Z5033 u76 76),Z1120,Z1120⟩,⟨Z1859,Z5870,Z1859,Z1859⟩,Z2759,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529911 ok529911)
