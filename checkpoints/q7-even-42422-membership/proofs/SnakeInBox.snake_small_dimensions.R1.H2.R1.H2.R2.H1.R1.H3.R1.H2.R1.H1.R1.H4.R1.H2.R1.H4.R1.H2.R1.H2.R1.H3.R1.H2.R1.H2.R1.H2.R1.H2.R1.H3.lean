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
private def s529911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204444672215) (lf 57349) (lf 57349)) (node (lf 8191210140627843072142) (lf 3318163) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472861) (lf 1080962874132037656) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810587) (lf 7600959378354602573878) (lf 1810587) (lf 1810587))) (node (node (lf 24740957921293) (lf 139105067245805) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515657) (lf 112161125400600) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268288176160) (lf 8264952078723155656732) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 9150503904843137646664) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 70926620958785) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 963883580894396494) (lf 63225610018867) (lf 63225610018867)) (node (lf 13758980235) (lf 9150666011339979096094) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 9372081019704308629600) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870386419851398) (lf 3490073) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639513) (lf 7600896307069098344464) (lf 8120639513) (lf 8120639513)) (node (lf 14430134419) (lf 8265006131814288850990) (lf 14430134419) (lf 14430134419)) (lf 132507192107241))) (node (node (node (lf 1204363) (lf 9372058511608756486326) (lf 1204363) (lf 1204363)) (node (lf 35736342700049) (lf 3244399) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 1080973869248479256) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 7527136375461634375738) (lf 1810637) (lf 1810637))) (node (node (lf 95117487743109) (lf 2089087) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315365933) (lf 864785697394393132) (lf 7315365933) (lf 7315365933)) (node (lf 9445602264933327044768) (lf 8855355975473992138780) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906709733) (lf 9371954905720602493000) (lf 15906709733) (lf 15906709733))) (node (node (lf 792713258540826760) (lf 141304224555201) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929061900174174208146) (lf 702640708586242064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960629901) (lf 7527109346167288709164) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 2015350) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550627475) (lf 3309867) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 9371846788543219826704) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401623) (lf 8855364992568851546158) (lf 5973401623) (lf 5973401623)) (lf 16577896691))) (node (node (node (lf 13221798021) (lf 136905775456473) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 3252619) (lf 123708011454621) (lf 123708011454621)) (node (lf 96111964126363120197550110) (lf 1117015860944044056) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587295) (lf 9372026955618059157562) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 140204578889967) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449600047) (lf 837768497676632116) (lf 7449600047) (lf 7449600047)) (node (lf 15369609413) (lf 7527082316872943042590) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 9150593979034708475980) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946361861) (lf 3260675) (lf 1946361861) (lf 1946361861)) (node (lf 134702859460773) (lf 6420178585559972954128) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071978770998050958) (lf 8265042159511796252716) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 110620845065368920025317422)) (node (node (lf 846764701413228684) (lf 3244351) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860077) (lf 9150593946049359642640) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108007568553951382) (lf 9150404814656219037748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 13724918087124272316468))) (node (node (node (lf 9731907717) (lf 17114833147) (lf 9731907717) (lf 9731907717)) (node (lf 11745419399) (lf 3309953) (lf 11745419399) (lf 11745419399)) (node (lf 140200551768223) (lf 7600833263271384809500) (lf 140200551768223) (lf 140200551768223)) (node (lf 9445746397716005191840) (lf 9150512907644345892928) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 96217938927759) (lf 70927023841377) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719405) (lf 1135014321366990912) (lf 3288719405) (lf 3288719405)) (node (lf 1646665) (lf 7896107270340352737310) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 9150666037728258162766) (lf 16712016073) (lf 16712016073))) (node (node (lf 84022336846697872777953286) (lf 3293455) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 6862972500923845558288) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510190609) (lf 7379508373079091216430) (lf 6510190609) (lf 6510190609)) (lf 140203773452495)) (node (node (lf 88521357582479) (lf 3227975) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 900806791724777496) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101272279) (lf 8855401024664405458996) (lf 15101272279) (lf 15101272279)) (lf 69827109511255)))) (node (node (node (node (lf 155655) (lf 136905775308983) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 3228003) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905906333) (lf 900822184887795736) (lf 139100905906333) (lf 139100905906333)) (node (lf 1826971) (lf 9371864823832450269238) (lf 1826971) (lf 1826971))) (node (node (lf 80999653353768227677749252) (lf 141304224719037) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959808045) (lf 123158389325848) (lf 3959808045) (lf 3959808045)) (node (lf 106115691389089) (lf 7379562406379015110684) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990891) (lf 8265069196502723313736) (lf 1990891) (lf 1990891))) (node (node (lf 2214731789) (lf 116061638510494949099438144) (lf 2214731789) (lf 2214731789)) (node (lf 11289920815357093109778) (lf 1080977173353726030) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8634004080183119200394) (lf 6862972516317008347180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 1146892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48930482233367) (lf 3211553) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526453) (lf 7527136352371890192400) (lf 12953526453) (lf 12953526453)) (node (lf 14832836805) (lf 9371810776238875213870) (lf 14832836805) (lf 14832836805)) (lf 141303419363505))) (node (node (node (lf 1597587) (lf 70926621139033) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820312) (lf 3342703) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823350956079) (lf 1008918473160097816) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832738461) (lf 7600959380553625829434) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 69826975227967) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 864786796906020910) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 9150548916650155622428) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 9372062992111659581512) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 9482770506747171700960) (lf 1204243) (lf 1204243)) (node (lf 4094074931) (lf 1008885487810838544) (lf 4094074931) (lf 4094074931)) (node (lf 1062970472097464460) (lf 9297996777246626889772) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368016167084)) (node (node (lf 1946378253) (lf 3227955) (lf 1946378253) (lf 1946378253)) (node (lf 855787295844221082) (lf 8855355968876922372112) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804250415315) (lf 8855446057362144362542) (lf 135804250415315) (lf 135804250415315)) (lf 16846348531))) (node (node (node (lf 122887) (lf 141303956283577) (lf 122887) (lf 122887)) (node (lf 1008911880453079196) (lf 3375481) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96114251527134608588390430) (lf 1144046255204073496) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510288929) (lf 8265042170506912530496) (lf 6510288929) (lf 6510288929))) (node (node (lf 81604190059559036492267526) (lf 140204310388927) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 1008908582051905594) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412634141899923931268) (lf 7600878300367170224158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9298276018015710412876) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182836931263069306884) (lf 3326211) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098981675319574692) (lf 7526983229984559317008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7583948877) (lf 8855355984270085161004) (lf 7583948877) (lf 7583948877)) (lf 140203907735787)) (node (node (lf 990895282853224588) (lf 3375425) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221912093) (lf 9298239956233342550032) (lf 35738221912093) (lf 35738221912093)) (node (lf 66526426882121) (lf 8264979113515059462196) (lf 66526426882121) (lf 66526426882121)) (lf 16980549875))) (node (node (node (lf 1138699) (lf 17114816699) (lf 1138699) (lf 1138699)) (node (lf 89464347826477860477239304) (lf 963859940119330832) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9371810785588751483038) (lf 7084333436405832597532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 843877) (lf 8855446067257749012544) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 70927023808577) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460911) (lf 927851485340483656) (lf 12953460911) (lf 12953460911)) (node (lf 598025) (lf 9371846796239801221150) (lf 598025) (lf 598025)) (node (lf 893035) (lf 9372062995410194464846) (lf 893035) (lf 893035))) (node (node (lf 84023517546408279848181766) (lf 3195157) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 8855220860888101011472) (lf 100617327796375) (lf 100617327796375)) (node (lf 7583899665) (lf 8855256906177794457646) (lf 7583899665) (lf 7583899665)) (lf 9372026984762366017742)) (node (node (lf 122606352326799) (lf 3178833) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472891) (lf 1008893184392282136) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904298930391) (lf 9150666023434607001652) (lf 136904298930391) (lf 136904298930391)) (lf 69826975260727)))) (node (node (node (node (lf 1138821) (lf 140204310323415) (lf 1138821) (lf 1138821)) (node (lf 53328528793625) (lf 3178861) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 963875879145439256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056395) (lf 9150548930943806783542) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017453136196747268) (lf 139104664527037) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959808011) (lf 878304192388087836) (lf 3959808011) (lf 3959808011)) (node (lf 106115557171361) (lf 8855301932278463594524) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 9371873840927309676616) (lf 1990819) (lf 1990819))) (node (node (lf 88520417992845) (lf 141304358969585) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 1008923975214694486) (lf 133602945179827) (lf 133602945179827)) (node (lf 7315496973) (lf 7600842279266732589100) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873069) (lf 1458226) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252200188107210760) (lf 3326241) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9298023783451228373008) (lf 1531963) (lf 1531963)) (node (lf 1098999269854691524) (lf 8855337970971087274030) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1085498367919587504))) (node (node (node (lf 106501) (lf 113643749955258445950812216) (lf 106501) (lf 106501)) (node (lf 88521357631633) (lf 3195253) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823216705591) (lf 1080977167783411736) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321423) (lf 8265060181606887161914) (lf 15101321423) (lf 15101321423))) (node (node (lf 6346382602072256233604) (lf 141304358985967) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 918829992434565166) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940561512800755716) (lf 8855211861385427648542) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 8855365009061525962828) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 9482770504547611443392) (lf 10403111059) (lf 10403111059)) (node (lf 7852236853) (lf 6641530507245635469328) (lf 7852236853) (lf 7852236853)) (node (lf 647183) (lf 7896071249239915102252) (lf 647183) (lf 647183)) (lf 9298240007367613317292)) (node (node (lf 4093878285) (lf 3178813) (lf 4093878285) (lf 4093878285)) (node (lf 1126003273486450842) (lf 8265069165716397735952) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804250415255) (lf 9150666020136072118318) (lf 135804250415255) (lf 135804250415255)) (lf 16309182643))) (node (node (node (lf 10134560903) (lf 141303956054201) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 3187075) (lf 1351843) (lf 1351843)) (node (lf 106115691307167) (lf 6420178592157042720796) (lf 106115691307167) (lf 106115691307167)) (node (lf 123710025179297) (lf 7600977398250670227520) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81605370723245044590043142) (lf 9445881521099734106302) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 918839888039215168) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839069191) (lf 8264979101420431556638) (lf 5839069191) (lf 5839069191)) (node (lf 16175145191) (lf 8855401038958056620110) (lf 16175145191) (lf 16175145191))) (node (node (lf 1243022086335774724) (lf 3244301) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 65425170161715) (lf 7084324422609508073488) (lf 65425170161715) (lf 65425170161715)) (node (lf 5302198289) (lf 9150512896649229615148) (lf 5302198289) (lf 5302198289)) (lf 132507192058063)) (node (node (lf 34636831121423) (lf 3178821) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 864776894657298456) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526963769369) (lf 7600959377255090946100) (lf 66526963769369) (lf 66526963769369)) (lf 16712114405))) (node (node (node (lf 9597722763) (lf 2072701) (lf 9597722763) (lf 9597722763)) (node (lf 1908903) (lf 1080971122617221136) (lf 1908903) (lf 1908903)) (node (lf 35738356260897) (lf 9371729701549977747484) (lf 35738356260897) (lf 35738356260897)) (node (lf 942183) (lf 9150666030031676768320) (lf 942183) (lf 942183))) (node (node (lf 113811198697607) (lf 70926889590897) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686289) (lf 1008916280780783688) (lf 11879686289) (lf 11879686289)) (node (lf 127557845983428) (lf 8265069173412979130398) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726091) (lf 9298167937122211463254) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 3326229) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 6862999522521609830416) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396716463577138528272) (lf 7600896323561772761134) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 9372026984762097385646)) (node (node (lf 105014032031887) (lf 3293521) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 900814488306286616) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711885001) (lf 8264979114614571089974) (lf 16711885001) (lf 16711885001)) (lf 113039213253971786519461942)))) (node (node (node (node (lf 1138823) (lf 9372063017957968363702) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 3309933) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244535) (lf 918844280247222296) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 9371954895824997842998) (lf 1843421) (lf 1843421))) (node (node (lf 112709673787531) (lf 9445872513900345000124) (lf 112709673787531) (lf 112709673787531)) (node (lf 1342130966965354506) (lf 1008913529518686238) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7121298999747529801888) (lf 7896107269240841109532) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852630117) (lf 9371909869724328706120) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417976457) (lf 141304358904001) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 1135030262339436640) (lf 133602945163411) (lf 133602945163411)) (node (lf 130305886871693) (lf 9371729710346070769708) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 1769560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12550643867) (lf 3162411) (lf 12550643867) (lf 12550643867)) (node (lf 4228341811) (lf 7896107262643771342864) (lf 4228341811) (lf 4228341811)) (node (lf 134155184259268) (lf 8265060175009817395246) (lf 134155184259268) (lf 134155184259268)) (lf 1990771))) (node (node (node (lf 9463472261) (lf 136905775554777) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954577) (lf 3342709) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638307647519) (lf 1080981565829988376) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114587351) (lf 9150593969139103825978) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980775231620) (lf 141304358953151) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 1008913530592428078) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 125907840344261) (lf 9150368773764572102686) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 8265105227498765598796) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161436819) (lf 3195139) (lf 14161436819) (lf 14161436819)) (node (lf 103915996995749) (lf 7600761199080276983824) (lf 103915996995749) (lf 103915996995749)) (node (lf 131406606491791) (lf 9298023798844391161900) (lf 131406606491791) (lf 131406606491791)) (lf 61030076637231)) (node (node (lf 103914654638221) (lf 3309885) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 9371873810140984098832) (lf 35738222026781) (lf 35738222026781)) (node (lf 999917878962176150) (lf 9372062977818008420398) (lf 999917878962176150) (lf 999917878962176150)) (lf 68727597867061))) (node (node (node (lf 747680011046158471) (lf 9187586568371679461560) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12148121765) (lf 3178881) (lf 12148121765) (lf 12148121765)) (node (lf 140200551866527) (lf 6641602571436743295004) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345474209) (lf 9298077853035035983936) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 113809185431691) (lf 9408965512754617893054) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071953480082833550) (lf 1008913531800387648) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1468220762757857286) (lf 8265006123018195828766) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 16712016101) (lf 8855446074954330406990) (lf 16712016101) (lf 16712016101))) (node (node (lf 47830836387863) (lf 3162383) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 8264916043329066860560) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510190665) (lf 9371954890327439704108) (lf 6510190665) (lf 6510190665)) (lf 132507191861423)) (node (node (lf 86441664369572614550765582) (lf 3293509) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919687724) (lf 1008892084880637976) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12691900407449987498008) (lf 7600977391653600460852) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 16443547829))) (node (node (node (lf 13624270987) (lf 68727329366077) (lf 13624270987) (lf 13624270987)) (node (lf 1908901) (lf 98966985670680) (lf 1908901) (lf 1908901)) (node (lf 70922862583841) (lf 7379508363183486566428) (lf 70922862583841) (lf 70922862583841)) (node (lf 1925349) (lf 7600977402648716738632) (lf 1925349) (lf 1925349))) (node (node (lf 7600842263877932630150) (lf 70926889525313) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 1144024269602144328) (lf 16174686353) (lf 16174686353)) (node (lf 127557845983368) (lf 8855446048566051340318) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727060930667) (lf 9298240000213807661152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 819742003734659206) (lf 3277079) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 7600878292670588829712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761491) (lf 9297996778346138517550) (lf 1761491) (lf 1761491)) (lf 7584211053)) (node (node (lf 122608365592719) (lf 3227993) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 1008901980485435416) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827037) (lf 9150449851752004452406) (lf 1827037) (lf 1827037)) (lf 140204444672243))))) (node (node (node (node (node (lf 90117) (lf 140204444672183) (lf 90117) (lf 90117)) (node (lf 8191210140077751713934) (lf 3514795) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 837769590141796376) (lf 103915996946589) (lf 103915996946589)) (node (lf 1827027) (lf 8265042165009354391606) (lf 1827027) (lf 1827027))) (node (node (lf 42333143965709) (lf 139105067245757) (lf 42333143965709) (lf 42333143965709)) (node (lf 1908921) (lf 113260637044760) (lf 1908921) (lf 1908921)) (node (lf 106115691421881) (lf 9371756723147742019612) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990887) (lf 9298077857433082495048) (lf 1990887) (lf 1990887))) (node (node (lf 18143082831885) (lf 70926084087873) (lf 18143082831885) (lf 18143082831885)) (node (lf 63225878454323) (lf 1008919577168183374) (lf 63225878454323) (lf 63225878454323)) (node (lf 15772278987) (lf 9298239963929923944478) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 9298276037806919712880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551422750854) (lf 3359007) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 8264979093723850162192) (lf 12416639157) (lf 12416639157)) (node (lf 14564352197) (lf 8855301942174068244526) (lf 14564352197) (lf 14564352197)) (lf 141303419363565))) (node (node (node (lf 1335435) (lf 2039929) (lf 1335435) (lf 1335435)) (node (lf 53328528744465) (lf 3260783) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356211743) (lf 1135017065582231576) (lf 35738356211743) (lf 35738356211743)) (node (lf 2072797) (lf 8265006138411358617658) (lf 2072797) (lf 2072797))) (node (node (lf 112709673787525) (lf 70927023792239) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315234829) (lf 878307491996762156) (lf 7315234829) (lf 7315234829)) (node (lf 9445602263833815416992) (lf 9371864809538799108124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16443580645) (lf 9150666034429723279432) (lf 16443580645) (lf 16443580645))) (node (node (lf 792721505079378060) (lf 141303956250849) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8929061901273685835922) (lf 711647907975200784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1062970472097464516) (lf 8264979109117012951084) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 2097280) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550627467) (lf 3326251) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 7600977371862391160848) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426915254295) (lf 9150512897748741242926) (lf 65426915254295) (lf 65426915254295)) (lf 16846332147))) (node (node (node (lf 1105927) (lf 136905775325369) (lf 1105927) (lf 1105927)) (node (lf 123708011454609) (lf 3277175) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608856891438) (lf 1135030259721961496) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9371954918370892693662) (lf 9372062984415078187066) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 43432789811215) (lf 140204578889919) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468943) (lf 1008905283517022260) (lf 7449468943) (lf 7449468943)) (node (lf 13758931077) (lf 7600869293167915466782) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 9150666036628746534988) (lf 16577798375) (lf 16577798375))) (node (node (lf 3557007385) (lf 3285391) (lf 3557007385) (lf 3557007385)) (node (lf 846777897163571364) (lf 6641539514444890226704) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 130856783569038) (lf 8855337969871575646252) (lf 130856783569038) (lf 130856783569038)) (lf 110621361578709332567638062)) (node (node (lf 990879889489084556) (lf 3277119) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860061) (lf 9298167898639304491024) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 9297978767246163886132) (lf 1777753) (lf 1777753)) (lf 13724936101522781798452))) (node (node (node (lf 13490004101) (lf 16980599027) (lf 13490004101) (lf 13490004101)) (node (lf 12282290311) (lf 3342721) (lf 12282290311) (lf 12282290311)) (node (lf 7084410014100092207262) (lf 9150359765465805717532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214564941984) (lf 9298086860234290741312) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 113810124972175) (lf 70927023841345) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477615) (lf 1144021520621748288) (lf 4362477615) (lf 4362477615)) (node (lf 598085) (lf 8265042151815214858270) (lf 598085) (lf 598085)) (node (lf 9150666052579048063176) (lf 9298239990318203011150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 84023517438318590189256710) (lf 3326223) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 7084333429808762830864) (lf 105015642841255) (lf 105015642841255)) (node (lf 7583932433) (lf 8264952088618760306734) (lf 7583932433) (lf 7583932433)) (lf 140203773452463)) (node (node (lf 105014166282391) (lf 3260743) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557187765) (lf 918821190502694936) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564384969) (lf 9150548929844295155764) (lf 14564384969) (lf 14564384969)) (lf 69827109511223)))) (node (node (node (node (lf 155659) (lf 140204310421719) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 3260771) (lf 53328528793629) (lf 53328528793629)) (node (lf 7084401006900703232156) (lf 1008908577555300376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1728715) (lf 8265069186607118663734) (lf 1728715) (lf 1728715))) (node (node (lf 81000833945388945089052676) (lf 141304224653533) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154485259) (lf 131952334995480) (lf 3154485259) (lf 3154485259)) (node (lf 141300197744825) (lf 7527136358968959959068) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 8855365006862502707272) (lf 1925315) (lf 1925315))) (node (node (lf 3288604689) (lf 116061638501487749844697152) (lf 3288604689) (lf 3288604689)) (node (lf 11289920815357227327506) (lf 1117005968225271886) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1679437) (lf 7084333445201925619756) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630434348) (lf 1163278) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 2214797321) (lf 3244321) (lf 2214797321) (lf 2214797321)) (node (lf 16711622837) (lf 7600923328666862616592) (lf 16711622837) (lf 16711622837)) (node (lf 16443482329) (lf 7527172397661583638574) (lf 16443482329) (lf 16443482329)) (lf 141303419347177))) (node (node (node (lf 7158066364012550996100) (lf 70926621122649) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046201075363972919820304) (lf 3441009) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956063) (lf 1080976068271767576) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353181) (lf 8265042167208377647162) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093893) (lf 115457138711704186634747998) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 878307492130979886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9372081006510169096264) (lf 15906676901) (lf 15906676901))) (node (node (lf 188435) (lf 9482770506747171700928) (lf 188435) (lf 188435)) (node (lf 64325524299827) (lf 1080943082922508304) (lf 64325524299827) (lf 64325524299827)) (node (lf 1062970472097415308) (lf 7379562415175108132908) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8855504637150434525356)) (node (node (lf 2214830093) (lf 3277107) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 9150503874056812068880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119311441748119) (lf 9150593962542034059310) (lf 119311441748119) (lf 119311441748119)) (lf 16577880275))) (node (node (node (lf 188423) (lf 136905641238745) (lf 188423) (lf 188423)) (node (lf 8265006124671624773776) (lf 3449251) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251522628260181950494) (lf 1144050653250650136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 70925010280481) (lf 8855337980866691924032) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 81605370651179753903570950) (lf 140204310257855) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 1080966176089964602) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839118409) (lf 7896026205547059920926) (lf 5839118409) (lf 5839118409)) (node (lf 1108016365787996326) (lf 9372062994310682837068) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1243008891927805956) (lf 3350935) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 1098981675520925860) (lf 7600770206279531741200) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5302231057) (lf 9371864818334892130348) (lf 5302231057) (lf 5302231057)) (lf 132507192090831)) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 9372026932528314974224) (lf 68723839311917) (lf 68723839311917)) (node (lf 48934106505241) (lf 8855274923874838855732) (lf 48934106505241) (lf 48934106505241)) (lf 139104664576181))) (node (node (node (lf 1006739467) (lf 16846315707) (lf 1006739467) (lf 1006739467)) (node (lf 1450151) (lf 1008895936393117712) (lf 1450151) (lf 1450151)) (node (lf 9371810785588483047582) (lf 7527055294175667142684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 9150593972437638709312) (lf 876645) (lf 876645))) (node (node (lf 113811198697611) (lf 70927023743073) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 927851487487967304) (lf 11879702673) (lf 11879702673)) (node (lf 5973286981) (lf 7600977379558972555294) (lf 5973286981) (lf 5973286981)) (node (lf 909419) (lf 9372081009808703979598) (lf 909419) (lf 909419))) (node (node (lf 84023517546408279781031942) (lf 3227925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 9150368766067990708240) (lf 135801968418983) (lf 135801968418983)) (node (lf 7584096273) (lf 9297978763947629002798) (lf 7584096273) (lf 7584096273)) (lf 9372026984762366017710)) (node (node (lf 122608365609119) (lf 3211601) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 1080950779503951896) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043081) (lf 9298239976024551850036) (lf 136903762043081) (lf 136903762043081)) (lf 69826975031351)))) (node (node (node (node (lf 1204357) (lf 140204310323383) (lf 1204357) (lf 1204357)) (node (lf 35736342749201) (lf 3195245) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298010295745849426076) (lf 1008911876090232856) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1663131) (lf 8855446061760190873654) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017453136398098436) (lf 139104127525053) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1342104577880981514) (lf 900809546275553310) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 141300197728441) (lf 9371810766343270563868) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 8265105225299742343240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316511015053) (lf 141304358969569) (lf 97316511015053) (lf 97316511015053)) (node (lf 133602810945683) (lf 1080987066810892384) (lf 133602810945683) (lf 133602810945683)) (node (lf 59928551661581) (lf 8264925065921484406828) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1540156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671595675) (lf 3178789) (lf 10671595675) (lf 10671595675)) (node (lf 34638710399027) (lf 9371810759746200797200) (lf 34638710399027) (lf 34638710399027)) (node (lf 120960776290500) (lf 9298059828740921819182) (lf 120960776290500) (lf 120960776290500)) (lf 1153054011731837104))) (node (node (node (lf 4630618117) (lf 113643749955258445145505848) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910173) (lf 3228021) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576082975) (lf 1117005965339246616) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603743) (lf 8265069188806141919290) (lf 17114603743) (lf 17114603743))) (node (node (lf 7526974222789667537028) (lf 141304358985919) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812884109) (lf 927837191689322542) (lf 130304812884109) (lf 130304812884109)) (node (lf 1459221259681832964) (lf 7084333437505344225310) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9003074085041038983332) (lf 9150512914241415659596) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 9482761497348356702400) (lf 12013723795) (lf 12013723795)) (node (lf 7852171301) (lf 7084252365015470014480) (lf 7852171301) (lf 7852171301)) (node (lf 7449731087) (lf 8265006130714777223212) (lf 7449731087) (lf 7449731087)) (lf 1957999)) (node (node (lf 88521223397517) (lf 3195197) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 8855364976076177129488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804116164759) (lf 9298239972726016966702) (lf 135804116164759) (lf 135804116164759)) (lf 2007157))) (node (node (node (lf 10134610055) (lf 9445854497302812360920) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 3219847) (lf 1368227) (lf 1368227)) (node (lf 140200686117039) (lf 6641539521041959993372) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345490593) (lf 8265060184905422045248) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81605370723245044522893318) (lf 9445881521099733975230) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458745999) (lf 918841539252813888) (lf 131404458745999) (lf 131404458745999)) (node (lf 6912925775) (lf 8855274911780210950174) (lf 6912925775) (lf 6912925775)) (node (lf 16712016103) (lf 9150548944137946316878) (lf 16712016103) (lf 16712016103))) (node (node (lf 1243022086335823876) (lf 3260685) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 65424633258007) (lf 7379472327789397770256) (lf 65424633258007) (lf 65424633258007)) (node (lf 7584096335) (lf 9298086849239174463532) (lf 7584096335) (lf 7584096335)) (lf 132507192058031)) (node (node (lf 34636696838159) (lf 3195205) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810909) (lf 900805692213133336) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526426767385) (lf 7896107282434980642868) (lf 66526426767385) (lf 66526426767385)) (lf 16712114357))) (node (node (node (lf 10403029131) (lf 70926889558125) (lf 10403029131) (lf 10403029131)) (node (lf 1450149) (lf 89620666875928) (lf 1450149) (lf 1450149)) (node (lf 70922862583869) (lf 6715425576528734748700) (lf 70922862583869) (lf 70922862583869)) (node (lf 942187) (lf 9298239982621621616704) (lf 942187) (lf 942187))) (node (node (lf 113811198828687) (lf 70926889590881) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686381) (lf 1080973874818842696) (lf 16174686381) (lf 16174686381)) (node (lf 118760746287240) (lf 8855364983772758523934) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846282987) (lf 9298239994716249522262) (lf 16846282987) (lf 16846282987))) (node (node (lf 118208171532423) (lf 3162391) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322647) (lf 7600869285471334072336) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396716473472877428752) (lf 8264979110216524578862) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 9372022478413690945710)) (node (node (lf 105014031999119) (lf 3342673) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 1080958476085461016) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904298930377) (lf 9150422830154240180278) (lf 136904298930377) (lf 136904298930377)) (lf 113038991888536552793096246)))) (node (node (node (node (lf 1204359) (lf 9372063017957968232630) (lf 1204359) (lf 1204359)) (node (lf 35736342732817) (lf 3342701) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356244527) (lf 927851479636181016) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 9298239977124063477814) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 9445872513899808129212) (lf 95118293049483) (lf 95118293049483)) (node (lf 1342130966965370890) (lf 1080953531370700830) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 9445602264933595545776) (lf 8265042150715703230492) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 8855446071655795523656) (lf 7315693637) (lf 7315693637))) (node (node (lf 97317584773261) (lf 141304358772929) (lf 97317584773261) (lf 97317584773261)) (node (lf 6863008549520194945170) (lf 1144037461594194016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306960629957) (lf 7084360466799689891884) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1933420) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671579283) (lf 3195179) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 8265042144118633463824) (lf 105016045559987) (lf 105016045559987)) (node (lf 134155184308420) (lf 8855355985369596788782) (lf 134155184308420) (lf 134155184308420)) (lf 7986913395))) (node (node (node (lf 13221568645) (lf 136905775554745) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454623) (lf 3162487) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672815) (lf 1117010363385823256) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967038111) (lf 9298167921729048674362) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582788) (lf 141304358887647) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 1080959579020197934) (lf 1433647) (lf 1433647)) (node (lf 112713432342661) (lf 9297942726354516951070) (lf 112713432342661) (lf 112713432342661)) (node (lf 909415) (lf 8855401037858544992332) (lf 909415) (lf 909415))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460787) (lf 8264843985735028801552) (lf 134702859460787) (lf 134702859460787)) (node (lf 130856783569098) (lf 9371810775139363586092) (lf 130856783569098) (lf 130856783569098)) (lf 69826438094895)) (node (node (lf 121506840682637) (lf 3326269) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 8265105194513416765456) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076798002144061571222) (lf 9372080992216517935150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13724936103172250681444))) (node (node (node (lf 1122313) (lf 9445854497302006923448) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 3211649) (lf 15369412773) (lf 15369412773)) (node (lf 105015642808479) (lf 6715389547731715719196) (lf 105015642808479) (lf 105015642808479)) (node (lf 141302345441441) (lf 9371864829330008408128) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 87420906365063) (lf 2105473) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731410574) (lf 1080969474624847936) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1468229558850879494) (lf 8855301933377975222302) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 15638241481) (lf 9150593980134220103758) (lf 15638241481) (lf 15638241481))) (node (node (lf 30238247673863) (lf 3211535) (lf 30238247673863) (lf 30238247673863)) (node (lf 135802102669491) (lf 8855211853688846254096) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583932489) (lf 9298239971626505338924) (lf 7583932489) (lf 7583932489)) (lf 140203773485263)) (node (node (lf 88521357615255) (lf 3342661) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919687708) (lf 783713199668314136) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12691900403601495359512) (lf 8855355988668131672116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9298276040563618513076))) (node (node (node (lf 1155085) (lf 141304224768245) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 100066497314840) (lf 1515697) (lf 1515697)) (node (lf 70922862567457) (lf 7527082315773431414812) (lf 70922862567457) (lf 70922862567457)) (node (lf 1990885) (lf 7896125307828606435400) (lf 1990885) (lf 1990885))) (node (node (lf 7600842271574581174410) (lf 70926889394241) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8855301943827497320592) (lf 963882481382768716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1044953874296242312) (lf 9150593953745941037086) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 9372026976508780085344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963857191810515078) (lf 3293463) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 8264961079325340647440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 9371783754641110941742) (lf 1990867) (lf 1990867)) (lf 8657969263)) (node (node (lf 7010483411371519295630) (lf 3277145) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 1080959575597105176) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810643) (lf 9298023804341949300790) (lf 1810643) (lf 1810643)) (lf 136905775538391))))) (node (node (node (node (node (lf 155653) (lf 136905775440087) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 3162467) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 1008906378532012056) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827019) (lf 9371846809433940754486) (lf 1827019) (lf 1827019))) (node (node (lf 42334217707533) (lf 139105067180221) (lf 42334217707533) (lf 42334217707533)) (node (lf 1908873) (lf 117658683621400) (lf 1908873) (lf 1908873)) (node (lf 106115691421857) (lf 8264979100320919928860) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892547) (lf 9371864833728054919240) (lf 1892547) (lf 1892547))) (node (node (lf 1140973581) (lf 116061638510497148659695680) (lf 1140973581) (lf 1140973581)) (node (lf 11289668611578937106450) (lf 1008919579315667022) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13893197963) (lf 9372026940224896368670) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630988) (lf 9372063014101892137072) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2214797335) (lf 3490079) (lf 2214797335) (lf 2214797335)) (node (lf 12953526455) (lf 8855274904083629555728) (lf 12953526455) (lf 12953526455)) (node (lf 16443449555) (lf 9150449847353957941294) (lf 16443449555) (lf 16443449555)) (lf 132507192107185))) (node (node (node (lf 1597579) (lf 70926621139061) (lf 1597579) (lf 1597579)) (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956087) (lf 927853678659469336) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810589) (lf 8855301948771138011194) (lf 1810589) (lf 1810589))) (node (node (lf 95118293082253) (lf 70927023792191) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723149) (lf 837765199141748782) (lf 59927477723149) (lf 59927477723149)) (node (lf 1614019) (lf 8855364982673246896156) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9298239987019668127816) (lf 15638241477) (lf 15638241477))) (node (node (lf 792721505079378056) (lf 141303956250817) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1482805) (lf 927820693310210064) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 8855274919476792344620) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104127393965)) (node (node (lf 6862900449933387776138) (lf 3162419) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 7896125277042280857616) (lf 105015911276699) (lf 105015911276699)) (node (lf 7986733143) (lf 9298086850338686091310) (lf 7986733143) (lf 7986733143)) (lf 16443662547))) (node (node (node (lf 73735) (lf 141303956283625) (lf 73735) (lf 73735)) (node (lf 864779649745649808) (lf 3309943) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96114251527134608856891422) (lf 1144037459110920216) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1843297) (lf 7527172407557188288576) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 140204578824383) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585039) (lf 1008906383028650038) (lf 61027123585039) (lf 61027123585039)) (node (lf 125907840311429) (lf 7896017198347805163550) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 9298239989218691383372) (lf 16577847527) (lf 16577847527))) (node (node (lf 3556974597) (lf 3293443) (lf 3556974597) (lf 3556974597)) (node (lf 1098981675520925874) (lf 7084261372214724771856) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5302231113) (lf 7600977387255553949740) (lf 5302231113) (lf 5302231113)) (lf 110621361578709332299202606)) (node (node (lf 990895282853224602) (lf 3326271) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977645) (lf 9371954874934276915216) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526963769431) (lf 9371765743541136310324) (lf 66526963769431) (lf 66526963769431)) (lf 13724936103172250566708))) (node (node (node (lf 13490069641) (lf 16980598971) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 783715955024183312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751548590) (lf 9297933718055750565916) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1153045214564909216) (lf 9371873836529263165504) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 113811198713999) (lf 70927023808625) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362477613) (lf 918844286085726280) (lf 4362477613) (lf 4362477613)) (node (lf 5973286981) (lf 8855337962174994251806) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 9372026966613175435342) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279848181778) (lf 3440913) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 105015642841239) (lf 7600842263873569800208) (lf 105015642841239) (lf 105015642841239)) (node (lf 7584096329) (lf 9297969756748374245422) (lf 7584096329) (lf 7584096329)) (lf 131407143362735)) (node (node (lf 122606352326807) (lf 3293511) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187757) (lf 927828389891653656) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711885015) (lf 8855446060660679245876) (lf 16711885015) (lf 16711885015)) (lf 66528440148023)))) (node (node (node (node (lf 1161938600137375748) (lf 140204310421687) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 18144022437905) (lf 3309923) (lf 18144022437905) (lf 18144022437905)) (node (lf 9298023808194401697964) (lf 900825483422728216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2056403) (lf 8855364996966898057270) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 141304224653501) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959791627) (lf 138549404860440) (lf 3959791627) (lf 3959791627)) (node (lf 106115691323553) (lf 7600923335263932383260) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 9150512912042392404040) (lf 1925283) (lf 1925283))) (node (node (lf 82208726765350394861289480) (lf 141304359002337) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 102816619602099) (lf 1117005970372755534) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315497029) (lf 7379481350381815316524) (lf 7315497029) (lf 7315497029)) (node (lf 110016824868412175078228012) (lf 1228822) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3825475609) (lf 3277089) (lf 3825475609) (lf 3825475609)) (node (lf 16711688377) (lf 8265006115321614434320) (lf 16711688377) (lf 16711688377)) (node (lf 16443449541) (lf 7600959373956556062766) (lf 16443449541) (lf 16443449541)) (lf 141303419347121))) (node (node (node (lf 1089541) (lf 66528306077785) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 3539313) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148527) (lf 963883575726948376) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604055) (lf 8855337977568157040698) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835717) (lf 115457138711704186634616894) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 900815593925050414) (lf 103915460010125) (lf 103915460010125)) (node (lf 1459221259950293061) (lf 7084324430306089467934) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16443547845) (lf 7896134317226884448332) (lf 16443547845) (lf 16443547845))) (node (node (lf 417811) (lf 9482770506747171569856) (lf 417811) (lf 417811)) (node (lf 7852171315) (lf 1143993478645219344) (lf 7852171315) (lf 7852171315)) (node (lf 1695823) (lf 7527136367765052981292) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476)) (node (node (lf 4093911069) (lf 3309875) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 9371864802941729341456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653084887) (lf 9298167915131978907694) (lf 135804653084887) (lf 135804653084887)) (lf 16577880243))) (node (node (node (lf 319495) (lf 136905641107641) (lf 319495) (lf 319495)) (node (lf 1008911880453079184) (lf 3506553) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405487) (lf 1144052852273938456) (lf 106115691405487) (lf 106115691405487)) (node (lf 8657838113) (lf 9298059838636526469184) (lf 8657838113) (lf 8657838113))) (node (node (lf 81605370723237347941498886) (lf 140203773386943) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 900825489529700416) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302198279) (lf 8264961087021922041886) (lf 5302198279) (lf 5302198279)) (node (lf 7584161865) (lf 9372081008709192351820) (lf 7584161865) (lf 7584161865))) (node (node (lf 1243022086335823890) (lf 3178765) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1499191) (lf 6420241635954756255760) (lf 1499191) (lf 1499191)) (node (lf 6510207049) (lf 8265069181109560524844) (lf 6510207049) (lf 6510207049)) (lf 132507192090799)) (node (node (lf 18144022421519) (lf 3506497) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311901) (lf 9372062961325334003728) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526426882073) (lf 8265006135112823734324) (lf 66526426882073) (lf 66526426882073)) (lf 139104933028069))) (node (node (node (lf 106507) (lf 16846250171) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 1008913528579162128) (lf 1515687) (lf 1515687)) (node (lf 9371806279240076607646) (lf 8855220867485170778140) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 942181) (lf 9298167925027583557696) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 70927023743041) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686383) (lf 963880284506996808) (lf 16174686383) (lf 16174686383)) (node (lf 128107668906181) (lf 8855355976573503766558) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8855446079352376918102) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 3277077) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 9297942718657935556624) (lf 135801968418967) (lf 135801968418967)) (node (lf 12396716473472877428808) (lf 7084387489496965791790) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 8855513644349823500462)) (node (node (lf 87421577519247) (lf 3244369) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 1144001175226662936) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101272265) (lf 7084387493895012302902) (lf 15101272265) (lf 15101272265)) (lf 113039213253971786519593046)))) (node (node (node (node (lf 1335429) (lf 140204310192311) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 3244397) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 1116998268757737496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2056347) (lf 9150593966940080570422) (lf 2056347) (lf 2056347))) (node (node (lf 86321394720907) (lf 9445872513900345131228) (lf 86321394720907) (lf 86321394720907)) (node (lf 1342130966965370924) (lf 900827138461597726) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 106115557105825) (lf 7527172387765978988572) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 8855401035659521736776) (lf 1876069) (lf 1876069))) (node (node (lf 88520417992841) (lf 141304358969537) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 1080987068958376032) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871749) (lf 8855220876281263800364) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 1556542) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537361555) (lf 3424553) (lf 10537361555) (lf 10537361555)) (node (lf 4228358203) (lf 7527172381168909221904) (lf 4228358203) (lf 4228358203)) (node (lf 134155184308434) (lf 9371846805035894243374) (lf 134155184308434) (lf 134155184308434)) (lf 1153054011731804336))) (node (node (node (lf 303109) (lf 141303956300021) (lf 303109) (lf 303109)) (node (lf 123705863954589) (lf 3277173) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705583) (lf 1135020364117164056) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321375) (lf 8855364999165921312826) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046280383705464964) (lf 141304358953199) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 927848737299611694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1459221259950268420) (lf 7379481342685233922078) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1892455) (lf 9298086866831360507980) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3162371) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 7379400270195359711248) (lf 103916265447603) (lf 103916265447603)) (node (lf 7449731087) (lf 8855301941074556616748) (lf 7449731087) (lf 7449731087)) (lf 69826572574799)) (node (node (lf 103914654638235) (lf 3244349) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 9150512881256066826256) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 9372026949020989390894) (lf 135804653068439) (lf 135804653068439)) (lf 68727597867123))) (node (node (node (lf 11208351879) (lf 9445854497302812360888) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 3359103) (lf 1466531) (lf 1466531)) (node (lf 105015911309487) (lf 7084261378811794538524) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345474265) (lf 8855355995265201438784) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 87420906365067) (lf 9445881521099197104318) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780697969049742) (lf 963877535526600768) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839118343) (lf 9150422816960100646942) (lf 5839118343) (lf 5839118343)) (node (lf 15638257865) (lf 9298122896727891165262) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 7527046280379342618640) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510206993) (lf 8855446056262632734764) (lf 6510206993) (lf 6510206993)) (lf 140203907735759)) (node (node (lf 86440483642843358226989070) (lf 3227973) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570745373) (lf 927827290380009496) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691900407449987498056) (lf 8265042163909842763828) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16980549861))) (node (node (node (lf 13624254603) (lf 70926889558077) (lf 13624254603) (lf 13624254603)) (node (lf 1515685) (lf 94568939094040) (lf 1515685) (lf 1515685)) (node (lf 35738356228129) (lf 6862999529118679597084) (lf 35738356228129) (lf 35738356228129)) (node (lf 1594336947366314084) (lf 9372026958916594040896) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 6420178585566483398790) (lf 70926889590849) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460881) (lf 1117002671837872200) (lf 12953460881) (lf 12953460881)) (node (lf 127556839309448) (lf 9298086841542593069086) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943819) (lf 9372062999808240975958) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 3211543) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8264952072126085890064) (lf 135801968320663) (lf 135801968320663)) (node (lf 12396716473472877395984) (lf 8855274920576303972398) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 1974385)) (node (node (lf 122606218043535) (lf 3178841) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 864786790262095896) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117015867454570696) (lf 9297996782744185028662) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 113039213253971785714155574)))) (node (node (node (node (lf 1335431) (lf 9150697582724241866934) (lf 1335431) (lf 1335431)) (node (lf 53328528777233) (lf 3162479) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244511) (lf 963880277192015896) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980386013) (lf 9372026953419035902006) (lf 16980386013) (lf 16980386013))) (node (node (lf 112710479093899) (lf 9335178535360133824700) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417261) (lf 837764099630121004) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 8855337961075482624028) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 9150593976835685220424) (lf 7852564549) (lf 7852564549))) (node (node (lf 6493974569610265067656) (lf 141304224751841) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8929061901273753084066) (lf 1144046257687216240) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121509793800333) (lf 7084369473998944649260) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 1949806) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671579275) (lf 3244331) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559963) (lf 8855337954478412857360) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761367) (lf 9371864819434403758126) (lf 1761367) (lf 1761367)) (lf 7852679219))) (node (node (node (lf 11074117765) (lf 141303956299993) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893777) (lf 3211639) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672799) (lf 1144031961552699416) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587343) (lf 9371954898024021098554) (lf 17114587343) (lf 17114587343))) (node (node (lf 1171471) (lf 141304358887615) (lf 1171471) (lf 1171471)) (node (lf 4228259887) (lf 1080971124630487086) (lf 4228259887) (lf 4228259887)) (node (lf 15369576645) (lf 9371729702649489375262) (lf 15369576645) (lf 15369576645)) (node (lf 974951) (lf 9150548943038434689100) (lf 974951) (lf 974951))) (node (node (lf 1946361875) (lf 3227907) (lf 1946361875) (lf 1946361875)) (node (lf 134702322573477) (lf 8855139796094808195088) (lf 134702322573477) (lf 134702322573477)) (node (lf 122059683872910) (lf 7527172396562072010796) (lf 122059683872910) (lf 122059683872910)) (lf 110621361578709332567834702)) (node (node (lf 121508719763613) (lf 3162431) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 8855401004873196158992) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108004270019068054) (lf 8264961099116549947444) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 112434676557187077582389300))) (node (node (node (lf 9731907719) (lf 9445854496202495295672) (lf 9731907719) (lf 9731907719)) (node (lf 8412526040113556504708) (lf 3244417) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 7084324429206577840156) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214564942040) (lf 8265069192104676802624) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96216999387271) (lf 70927023841401) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 1080971125838446656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1468229559387750406) (lf 7527172388865490616350) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16712081641) (lf 9298167932724164952142) (lf 16712081641) (lf 16712081641))) (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 9297933711458680799248) (lf 105015777091735) (lf 105015777091735)) (node (lf 5167980561) (lf 9372026947921477763116) (lf 5167980561) (lf 5167980561)) (lf 140203773485231)) (node (node (lf 88521357615247) (lf 3162439) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 837756396002066456) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 103972048137830297584074776) (lf 8265069185507607035956) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023543))) (node (node (node (lf 42333143932939) (lf 141304224768237) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450121) (lf 102265520603160) (lf 1450121) (lf 1450121)) (node (lf 96716463925156082222497824) (lf 7600869292068403839004) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 8265060189303468556360) (lf 1876163) (lf 1876163))) (node (node (lf 7600842271574581174406) (lf 70926621089889) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 1080976071694614604) (lf 1466419) (lf 1466419)) (node (lf 13893214411) (lf 9298167906335885885470) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930605) (lf 9298276029010826690656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870386419851410) (lf 3326231) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 7084387473004291375120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 7379562416274619760686) (lf 1728659) (lf 1728659)) (lf 8657969261)) (node (node (lf 8191210140627843104918) (lf 3293529) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 1135002771930857496) (lf 106115557073053) (lf 106115557073053)) (node (lf 1810635) (lf 9371810780636921724982) (lf 1810635) (lf 1810635)) (lf 136905775538359))))) (node (node (node (node (node (lf 90119) (lf 136905775440055) (lf 90119) (lf 90119)) (node (lf 18144022470681) (lf 3195235) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971869) (lf 864793387331960856) (lf 139100905971869) (lf 139100905971869)) (node (lf 2056415) (lf 8855355989767643299894) (lf 2056415) (lf 2056415))) (node (node (lf 42334217805837) (lf 141304224719085) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009300832780424) (lf 123156241842200) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197744829) (lf 9371783744745506291740) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892515) (lf 7896134315027861192776) (lf 1892515) (lf 1892515))) (node (node (lf 2214731791) (lf 116061638510497148122693696) (lf 2214731791) (lf 2214731791)) (node (lf 11289920813158069854226) (lf 1080977171206242382) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 15772246155) (lf 9372062969021915398174) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 9372081028500401651824) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5972893719) (lf 3178785) (lf 5972893719) (lf 5972893719)) (node (lf 16711622839) (lf 7379562399781945344016) (lf 16711622839) (lf 16711622839)) (node (lf 16443400389) (lf 9298023799943902789678) (lf 16443400389) (lf 16443400389)) (lf 141303419363561))) (node (node (node (lf 1335443) (lf 66528440393817) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 3309935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356146207) (lf 963882476215304216) (lf 35738356146207) (lf 35738356146207)) (node (lf 16980353229) (lf 9371810782835944980538) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479126669) (lf 70927023726655) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 878304193596047406) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663171) (lf 9150512887853136592924) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 9372026963314640552008) (lf 16443613413) (lf 16443613413))) (node (node (lf 792721505079361672) (lf 141303419248833) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3825639475) (lf 963849490866044944) (lf 3825639475) (lf 3825639475)) (node (lf 1062962225558880396) (lf 9150422824656682041388) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368016167116)) (node (node (lf 1286173) (lf 3195187) (lf 1286173) (lf 1286173)) (node (lf 138001528610995) (lf 8265060158517142978576) (lf 138001528610995) (lf 138001528610995)) (node (lf 7986667543) (lf 9371873826633658515502) (lf 7986667543) (lf 7986667543)) (lf 16443662515))) (node (node (node (lf 1543626759) (lf 141303956283609) (lf 1543626759) (lf 1543626759)) (node (lf 1008894837821505680) (lf 3342711) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251527134608856825886) (lf 1135039055815114776) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8657838169) (lf 7600959383852160712768) (lf 8657838169) (lf 8657838169))) (node (node (lf 43433863667727) (lf 140204310388959) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 900822190994817082) (lf 105015240155279) (lf 105015240155279)) (node (lf 15369543813) (lf 8264952079822667284510) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 9372026965513663807564) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007365) (lf 3318163) (lf 3557007365) (lf 3557007365)) (node (lf 1098979476296319140) (lf 7379409277394614468624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510207053) (lf 8265060173910305767468) (lf 6510207053) (lf 6510207053)) (lf 110621361574202983892762670)) (node (node (lf 990895282651873420) (lf 3350935) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977629) (lf 9150666003643397701648) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332287348761) (lf 7527109350565335220276) (lf 53332287348761) (lf 53332287348761)) (lf 16712114419))) (node (node (node (lf 900799099506311300) (lf 17114816755) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 466993) (lf 878297594512916496) (lf 466993) (lf 466993)) (node (lf 9371810785588751548574) (lf 9371720694350722990108) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1153045214430691488) (lf 8265105220901695832128) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 96217938911371) (lf 70927023808609) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 918844288233209928) (lf 11879702701) (lf 11879702701)) (node (lf 729161) (lf 9150485867354883948574) (lf 729161) (lf 729161)) (node (lf 7449976939) (lf 9298276019115222040654) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546404981246148614) (lf 3178773) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322675) (lf 8264925050528321617936) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510157841) (lf 8264961095818015064110) (lf 6510157841) (lf 6510157841)) (lf 140203773255855)) (node (node (lf 105014166282383) (lf 3342663) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187741) (lf 963857187447488536) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709622509769) (lf 9150593965840568942644) (lf 123709622509769) (lf 123709622509769)) (lf 69826975260759)))) (node (node (node (node (lf 1106053) (lf 135805995245751) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 3342691) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 927847081589604376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1728667) (lf 9371873831031705026614) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017453136398098442) (lf 139104664527069) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7181131821) (lf 139648916504600) (lf 7181131821) (lf 7181131821)) (node (lf 141300197744801) (lf 8265006121918684200988) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990851) (lf 9298086864632337252424) (lf 1990851) (lf 1990851))) (node (node (lf 79724190736521) (lf 141304359002305) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 1144027568137027662) (lf 100617462112403) (lf 100617462112403)) (node (lf 5167947789) (lf 7527055302971760164908) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623227781164) (lf 1310752) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5972959257) (lf 3293473) (lf 5972959257) (lf 5972959257)) (node (lf 1116998273120780468) (lf 8855301925681393827856) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443482309) (lf 8265042160611307880494) (lf 16443482309) (lf 16443482309)) (lf 1153054011731837160))) (node (node (node (lf 73733) (lf 66528305946681) (lf 73733) (lf 73733)) (node (lf 87046201075363972785569808) (lf 3178869) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 34638576148511) (lf 1008919572671741976) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321431) (lf 9371846811632964010042) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 141304358985975) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 900827139535339566) (lf 130304812884133) (lf 130304812884133)) (node (lf 1459208065542299652) (lf 7527046288075924013086) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16443547813) (lf 8265069198701746569292) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422740499) (lf 9482770506746634698944) (lf 3422740499) (lf 3422740499)) (node (lf 4094107701) (lf 6346382602065745772560) (lf 4094107701) (lf 4094107701)) (node (lf 909391) (lf 7600923344060025405484) (lf 909391) (lf 909391)) (lf 9298226494919463764140)) (node (node (lf 33537319477261) (lf 3326259) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004373065261210) (lf 7896134284241535614992) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610110881943) (lf 9371954891426951331886) (lf 122610110881943) (lf 122610110881943)) (lf 16846315699))) (node (node (node (lf 9597689991) (lf 141303956185305) (lf 9597689991) (lf 9597689991)) (node (lf 1008911880453062800) (lf 3539321) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691372719) (lf 6346391615862070296604) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490649) (lf 9371846814931498893376) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81605370723245044590043146) (lf 9445881521099734106334) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131404458746023) (lf 900827140743299136) (lf 131404458746023) (lf 131404458746023)) (node (lf 6912925769) (lf 8855256897381701435422) (lf 6912925769) (lf 6912925769)) (node (lf 8121032777) (lf 8265105228598277226574) (lf 8121032777) (lf 8121032777))) (node (node (lf 1243022086067339268) (lf 3195149) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 34638307680279) (lf 6862963493724590800912) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583948873) (lf 8855364991469339918380) (lf 7583948873) (lf 7583948873)) (lf 140203907735783)) (node (node (lf 34636831121431) (lf 3547567) (lf 34636831121431) (lf 34636831121431)) (node (lf 33538661785629) (lf 774704900767711256) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769417) (lf 9298023803242437673012) (lf 66526963769417) (lf 66526963769417)) (lf 16980582645))) (node (node (node (lf 122891) (lf 9372081034555501134010) (lf 122891) (lf 122891)) (node (lf 1368201) (lf 1080953530431176720) (lf 1368201) (lf 1368201)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 9371954901322555981888) (lf 876647) (lf 876647))) (node (node (lf 113810124955783) (lf 70927023611969) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460909) (lf 1008916278633300040) (lf 12953460909) (lf 12953460909)) (node (lf 119310502109321) (lf 7896134291938117009438) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 9150593984532266614870) (lf 16846266603) (lf 16846266603))) (node (node (lf 118208171532435) (lf 3293461) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 9371729694952907980816) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396644405983100600336) (lf 7527109347266800336942) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 9372026984762365821102)) (node (node (lf 105014032031895) (lf 3260753) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021045) (lf 864785690750451736) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711950553) (lf 7379535399074901999670) (lf 16711950553) (lf 16711950553)) (lf 113039213253971786519593014)))) (node (node (node (node (lf 1597573) (lf 9372063017957968363734) (lf 1597573) (lf 1597573)) (node (lf 18143888220177) (lf 3260781) (lf 18143888220177) (lf 18143888220177)) (node (lf 1564735) (lf 1135012667535654936) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9298167919530025418806) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743115) (lf 9445872513900345131196) (lf 95117487743115) (lf 95117487743115)) (node (lf 1342130966160048138) (lf 927848736225869854) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 141300197728417) (lf 7600959364060951412764) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258181) (lf 9150548940839411433544) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773263) (lf 141304358904033) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213631667) (lf 1117015863829921888) (lf 133603213631667) (lf 133603213631667)) (node (lf 112713566560397) (lf 9297942734051098345516) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1605700) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537361547) (lf 3522857) (lf 10537361547) (lf 10537361547)) (node (lf 4094124083) (lf 7600959357463881646096) (lf 4094124083) (lf 4094124083)) (node (lf 134154915823812) (lf 7600977388355065577518) (lf 134154915823812) (lf 134154915823812)) (lf 1153054011597586608))) (node (node (node (lf 565253) (lf 136905775554793) (lf 565253) (lf 565253)) (node (lf 106113677910161) (lf 3309941) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705567) (lf 1008923970718318616) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967038159) (lf 8855446063959214129210) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980976582794) (lf 141304358953183) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877965025444) (lf 1008901984982138926) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758963909) (lf 8855220868584682405918) (lf 13758963909) (lf 13758963909)) (node (lf 860263) (lf 9371873843126332932172) (lf 860263) (lf 860263))) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 7526974222785304559632) (lf 134702591025331) (lf 134702591025331)) (node (lf 131405532717199) (lf 9150449846254446313516) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574767)) (node (node (lf 103914386186381) (lf 3277117) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9298086833846011674640) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108007568621101266) (lf 9298276001523035996206) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727329415221))) (node (node (node (lf 11208417415) (lf 9445854497302812229816) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599370608644) (lf 3383707) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 105015911309471) (lf 9371657643955939688476) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709890961569) (lf 9150503900445091135552) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 96216999387275) (lf 9445881518900173848766) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176731410598) (lf 1008911880586788928) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1468229559387799624) (lf 7600923336363444011038) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 16175145189) (lf 9371909873022863589454) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650343447) (lf 3326221) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091763) (lf 7600833256674315042832) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583948817) (lf 9298167914032467279916) (lf 7583948817) (lf 7583948817)) (lf 140203907735727)) (node (node (lf 86441664369572614550798358) (lf 3260741) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 963856087935844376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12691792317210438467608) (lf 8855337974269622157364) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16980549813))) (node (node (node (lf 10403045515) (lf 70926889492541) (lf 10403045515) (lf 10403045515)) (node (lf 1351817) (lf 95668450738200) (lf 1351817) (lf 1351817)) (node (lf 35738356162593) (lf 7084360458003596869660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 9298276011418640646208) (lf 1892581) (lf 1892581))) (node (node (lf 7600770206283894702214) (lf 70926889525345) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174817457) (lf 1144024267454660680) (lf 16174817457) (lf 16174817457)) (node (lf 1044953874296242312) (lf 9150548917749667250206) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 9150666047623862812768) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145159) (lf 3227927) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 8855247882485865283600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12396716473472743178256) (lf 9150422825756193669166) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 70926084202605)) (node (node (lf 122608365592727) (lf 3211609) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115557138605) (lf 927837185984806936) (lf 106115557138605) (lf 106115557138605)) (node (lf 778267) (lf 8265006136212335362102) (lf 778267) (lf 778267)) (lf 113039213249465437307715638)))) (node (node (node (node (lf 1597575) (lf 9372063017957162926262) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 3211631) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956091) (lf 1008916274136809496) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 7379562422871689527354) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 9445872510601273245884) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009357) (lf 878304193461829676) (lf 4094009357) (lf 4094009357)) (node (lf 9445602264933595480224) (lf 9371846795140289593372) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778560549) (lf 9298167929425630068808) (lf 6778560549) (lf 6778560549))) (node (node (lf 720655664502898824) (lf 141304224686305) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 1144046259834699888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 7084387488397454164012) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 1998964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550660251) (lf 3260715) (lf 12550660251) (lf 12550660251)) (node (lf 138001528627387) (lf 9150485859658302554128) (lf 138001528627387) (lf 138001528627387)) (node (lf 7986683991) (lf 8265069182209072152622) (lf 7986683991) (lf 7986683991)) (lf 7986896947))) (node (node (node (lf 13221601413) (lf 141303956299961) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938193) (lf 3228023) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216607263) (lf 1080987063388209176) (lf 69823216607263) (lf 69823216607263)) (node (lf 14966972575) (lf 9298239979323086733370) (lf 14966972575) (lf 14966972575))) (node (node (lf 43431850270727) (lf 141304358756543) (lf 43431850270727) (lf 43431850270727)) (node (lf 4228243471) (lf 1144009973803499566) (lf 4228243471) (lf 4228243471)) (node (lf 13490495621) (lf 6715425577628246376478) (lf 13490495621) (lf 13490495621)) (node (lf 843815) (lf 8855446073854818779212) (lf 843815) (lf 843815))) (node (node (lf 3556974611) (lf 3252619) (lf 3556974611) (lf 3556974611)) (node (lf 134702859493557) (lf 9371648630159615164432) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855776895118) (lf 7600959372857044434988) (lf 130855776895118) (lf 130855776895118)) (lf 110621361578709332567834670)) (node (node (lf 121508719730829) (lf 3211583) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 8855446040869469945872) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108007568621101206) (lf 8855256909476329340980) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 13724936103172250681396))) (node (node (node (lf 13490004103) (lf 8523849851) (lf 13490004103) (lf 13490004103)) (node (lf 12282355879) (lf 3277185) (lf 12282355879) (lf 12282355879)) (node (lf 140200551833759) (lf 7379472334386467536924) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 8855365002464456196160) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 113809185431687) (lf 70927023841393) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176664227982) (lf 1116999922857476160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1468229559387799558) (lf 7600959365160463040542) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16175145161) (lf 9371954909019137376334) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447049751) (lf 3260687) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 9371720687753653223440) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096333) (lf 9298276000423524368428) (lf 7584096333) (lf 7584096333)) (lf 131407411798191)) (node (node (lf 105014166282395) (lf 3211591) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714816837451367415836) (lf 864777994168942616) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12691900407449987383320) (lf 8855364995867386429492) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 66528440377431))) (node (node (node (lf 15944059559941) (lf 141304224768189) (lf 15944059559941) (lf 15944059559941)) (node (lf 1908913) (lf 105564055535640) (lf 1908913) (lf 1908913)) (node (lf 96718788228421268288241696) (lf 7896017197248293535772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 8855355999663247949896) (lf 1876131) (lf 1876131))) (node (node (lf 7600842271574514024582) (lf 70926621089857) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 32439284441139) (lf 1080976073842098252) (lf 32439284441139) (lf 32439284441139)) (node (lf 15772262603) (lf 9371954882630858309662) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 9372063005305799114848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870385950048390) (lf 3424537) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543129) (lf 7379535378184181071888) (lf 4362543129) (lf 4362543129)) (node (lf 16309215443) (lf 7600923345159537033262) (lf 16309215443) (lf 16309215443)) (lf 111225898279995991999184944)) (node (node (lf 8191210140627843104910) (lf 3342681) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 1008905279020367896) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056413) (lf 7527172402059630149686) (lf 2056413) (lf 2056413)) (lf 140204444672231))))))
set_option maxRecDepth 524288 in
private def p529911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e20efc1df1e1d437651d90db94a2274286cca411351435e4af90d5944a270a869c00321a31ba41508298a0af415c51d4a179286285a867d0c7053143368018a3ca1970a64864c943133d431e4d48a411339431634c8a11145e3d143de50b590f21a643ce90b4a1871ea4377886e9f2b1bac7ca503d858240f27adc2551eb543061cb8298a17f0e4414c50b185461c22795cf2b21620c1a85ec6e905460a6285dc2c1053542e63d08835103142de43c90b586561f0a859c1cd02c142c64d58a25141541468288972a15f29444b950ad82223c2a855c61b0cb942a645088b511723c7478a90a78a5e3cba852c87721470a8438650a18d3a12b284fc79b104e1fb284ec6e90e193f463cd8fd0a1371aec297877b1f4142663bc86e70e79425e00186eb052d03f621f843b02d503ee07d801901f9425634c8879054a06bc386808f212728644aaca0112a942460e78162a11f1bac14f8296925f223424b892ea11b26645288a1089ff13fc27e8772a117139c323856ea113000c3728296a10f40e4065508580061da43b886e505760a5a841c64721031df42b649fd8d761b9c3bc8740928f251c4fe507f83e63c524bdc97b1402291283ec92f1e4524c64988f22a03f407c4f0503f9eee281a28fc6bb0a3e3c6c297903f20f73e7426d507994a2277283bc97314a2261a4f7ca2513dd41d67ce856ea0e70d34185497792ee29044e0507189ba41be7c58978907320e478c506d9336294c4ba506b93d241a65288958a0cf0b0c0665065904e1e6c2ed89f513ee24dc49d8a3b14621fb433487c0a0c7176c830c9dd14a227d282fc8bd1e2941763548f1aa0b7167c32488270bb941664f28675128e283282bc93720ab28bc3dd5053944e40ee29a903aa0a324dc4fa85d6a09f129428b80750a1141364ae904b94822782824c0cd0e86411e4b08a01144d411643887bea0871eb478850418e121c1414e887108293f661cb8fd8a03712943cc879d203540fe3bc900ea07b000c375829a90430d9c410503b8d761d1a81cc95d206f29044bb503582ce25f64a5897ca037406c78f503390423c827ecc0051fb140c636f84f8a05f25cc49b89f50bb540b62ce8816a05728bc3e1446b86be1224235502982360bcc05850278b4e059a812c6a50d620a1a811ca51145d408651f901f9482288280ec9ad2002059a7ecc79d1fb1406e3568692a0330c94183501790e221cc20784871e4540562d384dc9fdf1b147f750138dd219d2808c8230b3a129426485eb0bb63c62807c50b0ae14036001829d05660a643748f1aa0171e6c34c90099276281c33a50078d6a136a802c9752007294c4d35001928e25ea7ffcf210d8a232441086890ee53ff614c8ffb929a3fe652889989fef0b0c6854ff39fe626827fac3971f293fce0668ff1928e25827f7c8c90ee53fb616187409fd704bc1948fe9830e053a7f3c12d06520e4c1844fe58cd619a445482c50e8d3f8e15f8fe29e6b061c0958f349fc701bc0694fe1830e04ac2d081669fbf19b4334859f0fed3f7600e801b069a0d5418f87ad1e413f6e1aa816a9fb30cac1844fd785e204827eac99b1fa7294c4ad4fd1904e1fca7e7c4e70a62136a7d9cfb31e193f3632388290ba93f2e15f80cc9f93294c4cd4fc78f5a0c7a7e2c2bf01913f0e336839107363c447e0c32d06113ebe336841508220c941c8839b1f5d3efe08881e70499054e7dc81531e193ef63368fbb872e0c227d3c66b057e0e5414d415380a63c2c021801b020e032c0e581d11f4d05360a9800502993ee609581850299123e2478f0e9f6f20f4790453f8a7e18142a14fb58dda1e0c3944fb380a63c2a7d8c151001602427d7c3091e213eb641287f29f5706ac1174fa982ba053a7d3c17d06ca3c524a4c94b12913e9631986629f471dec39e4fa189b615b47cecf9d13b93e7e17c81209f3b29444f44f9b9f363e7476d88ff1cb93e7647e89031cc13e6e7708ed91202397a7ccc31b1e213e5e0368f95853e0a627c3cf871e393e4e09581509f23277426d4f8f8fee3e365218f8b944a278a7c4c46b1e293e1e37687830edd015e02b8f0c9f0b01b40064f838cb63c3a7c0c2eb1f013dfe7bf85690ad63a227c0c05d01ba04827bfcbb10aca2e5a7bec92f0be624aa7b1c12f1ec53dee26d8f7993363dde52989de9eeb04140664f73803e00743628f5a9ee30064007851f01693dbe28f8f089edb0cdc19e82869ed720943f64f69806200327b3c66b053a0acc14c806d1e113d96239887507b13d8e1a78f6187320c2a7afc0331e92144c7aec9db0122255e4a589569eb71eb43494f598f421a9c3494f5793a212b27aac5e11e3105a6194814882cb059400481689ea71bac33a47f18fe219c43fa4f5190e21eec3df869906623d3e78d888d1e253d3635e85311e97012426d4f498066144c34d84b09e8f16340a581871e313d1633686730e193d0e2708f418a5e135a79fc3650266060a79ec79b025204cc788832d06a20c1a79dc69d1e73143c2564f378dd60b041ca829f05293cce3d6825506460dac7994f358b42058a799c7ad06460c841ad8339050d3cc637387791e49011602284e909b53cbe3758f2d85821d1a795c79d0ce93ca61c883931e220db409983229e4f0b041ca829481270a940d8808f811e000c04940d183a2033e067800701a13c9634d850d0e09) (q (ReplayFast.packedGroup 6 0xb2c3b482d305a2228478a828710a219d45a985571a860a3c8a64b5396a62e7c5cc828f0fca112a83fcf171e36148c2868e79172a155c73f4493801e004401f8f170d2a00b427184b313a224dc4ee8f4d1e1603e415d86bd107a287450289bd133202b435386a30faa1f6478d84931e3a3cae29789fc8927004400780f7039603e415d86950cf619e433b803d0072005400982cb0ed20b4c16888a11e2a0a1c374915b0cea0a843cf8f131e22124c206831f07220d34225483d807e3c5c34a802d001e138c25989d7128625b44ea893f142a274449b8a1d140a27744cc80ad0cf600f401c8015002600443ba86d722da20f479086bd1e9a3c2c07c80f705760bb483f86a70fb21f4478d87910a1a1d5c16982d1050e1ba48ad867505421e7c7898f11092610341d0831f125a3cac1ac863503f941fe36b803f007a004478f86b30e2e1e0c05b8f1d228a412478688a920fd20f601f90a90fa220f42cb50a9807e3c5c34a802d0cee138c25989d1126e287433d90a923222062854c011015a463c8c9803d007e45b436b8f170d2a00b433b800f09c612cc4e88937143a25cc33d8039069a42a438b85232322205c2ce85e10b6224b478682f7070a46343c882871e2a0b3c27f50a9807e3c5c34a802d227a19dc27184b313ae250c4b689d1126e2874056867b002202dc8ca86a71e3614348b38e791cf6205c26990a8a32b1b5c01f803d00723c7c35991450f1a3c341b08375050d464e01f8f170d2a00b433b84e30966274449b8a1d0cf6164c2bc8817232322d485486bb1e39463e3128621016d4636095804b02d6072c0e990e4a17342e4790518b90ee0a8438751898f3e404a20ac4151e25461e0c385d6a30b1ba48524255869a09528c1d1531e15460623c81cf045145fe1b7835d050d45f637387770e0945ee3ce812d065a1f0c8118308a2f30034517917794a224d28bac8191e4145c60c78c1ea2db1b5c3ea87150d6502b689e8695007e3c5c016829d014202b48b691711e3545ce6e881431835456e00a80130022003c07c82d305763c548ad8294a2e3138c28684b31cf22e544ea8557127e45be50a86e90e1145b605680a1053a003c34a803f1e2e00b400886a705661c6478f8f130662138c25989d113ae24dc4a18999137a25b451a916d1cf22e5c2b18e8aa2db1a5433c86770a5e14c478e8f0b0ed21db407b82d311420aec0e58f15072a0a4c14a8447001619cc0a883cd0f8545ae7bf8e8aa2d3154c2a38e7ea2cf15e478b91690bc2138c8b351699e2e3c642c984e50c32459e2868e7d1cf215545ca5165839643928b1c8171e41458640e8f209acb0ca41844c6f8d7a136a5fecbfd1aca050c637515f8dd20a528aec5790bc6164a8adc391073245661908f10a2af1ae47a951558be21f442cb4f4b8d763d2a8a9c04900de00328a8c18f0bad453e3cf8674a29b004c007844b069a0d540bfc17f1e193d2e29a8f4a889b113478a514b904a1eea8a4c35906d20a1a8a3c6e90d721de47f6513d807e1b6c89e441388263c4a27bc5e309ed230e79088c31e294516095802d034e052c0a8818506623c3c0dc8f128b3704ac023800c8b2f166c2fd8596a28719ec33b804900de136c00686bd025604b47908f0d1e220db440e51418afa166288cc79d005a12cc4e8812d065a446289fc6db0dbe1caa89ec03909e9412635d87750a5e1d12354c03f0d521322398c06f05861bac824472d9e260acc78441c98daa1b7c3b54123824609f408f41c1839218040e044818e6219e4396447f80260084058426788fe099c240513b861a0dda076c0ed01ce00aa029c05300e200aa18dc3650635207e3408689102d206e40d8683103d3f1e29d860b0b6d31c634d8513216109561a783551e223c8412a8fc682fb190431c817c98af0e3448a849a98ab1e9c3ed4c5198aa3144638842718ad3146214842b18a131566498c69087e31520cbc3670639026e04d8197038d44e613c827f056d44de13b827d056d44d62f9865ca26705f47865131a2623c144778ef6a26324044748efaa25f072c07d8f0b225e2da40638bb2a25f030c0608da0a25b17b432e498394ae260a0bec17d0036060205cc0b91e1144ae4d28a51136142ce02390b2a2530a741eb51259e2a1da43b786c12249449e0e581f303c63c2c787806b0206032a892c7690d8e0b2414351238cd644860368298a23f0d443f7511d85ea128a820c1370272185a795c70510e21c2414e81b9092e41041868410800b00143ce832d1e55446e12a87a70d253d5e49b8f56a23324dc4d28308a22f27d42ea5115819a444e4ad893b13360a5a888c94b135d443e14e8708a21b274c885ca5313ed121e2438f14a0bf417c78e510990422742883ca151467290451949639296258a3c3c7871e39432e4d582a32195438e87187c0a20b269449b902aa207250c4af50cfa19e0c2a28bc5171e1144063b48f1ca047408c4d250ff934a24dc51787c0a1fb0a644d1c94b134543ee2e68c3ea1f32c5c4018ac4a1ef18cc85550f58ff2203470a50f3933643c65298a1ea1df192461b50ed853e023a875c2551e2143a63bd885791463bea429c8530506215a873c39f110a430a872c0f71e15438e4eb8a251469438630d865d0c0a14a23c9c6270a52184444a478f8f2609fc3c74821926e26923d6c7ad1041437e4d787bd1296) (ReplayFast.packedGroup 6 0x4c00a867b02221a9c78f9145007e02b429686950cee3c5c016800f0566456e2718942a28b0c94196831e928712cc4eb8943146a446481686710d7a1f0440ecf211046207288cc04b02fd0ace78a81110d4e3c7c34a867b007e3c5c01e8015002615e42cc85ff0c021484311914509020acc78983af072a0cc41918f11069244646e3855b1b954516088803f0d4e15e42cc85210bfa087c2f08f1f015a44f433d8677228a1e0c3aa8f2310323c8441288a5229b3b2c77f85591d51451631b853aa2873c341b68f10a153274425a418383063c32852c937143a3cba848c4b3210334f426b492992523c8a83fc2c1089140b62598fa589b634f683c89d0992b21e48bd4b9f9296279a5a9c82112cd24fe2fa8f1892770e5c14a491980de0a5a1d3cf11074e3c52487c12b0296059c45ed0af12cd0c7e18f8f10902f011c09581850df307340b14111807e3c5c27181108d671ae484c421f8fa217942cb4111807e02b422c802d1e2e1a5478d850d096a274c49d89eb13a224dc50289dd0a5a44f433d8677043e04441478e7d0ada3c8c3bc8f1d0d66178440b87d10bde165a2f0c6190af217842c946b3916a24344898f211d063a0435e86f909ae1f7c33a421f807e02b422c802d1e2e1a5478d850d096a274c49d89eb0a5a44f433d8677007a040405085711a7a1df437e87791e463a0c78e86230faa1acc2cc86d90c06182c2bc853d102e039407188bd121e362c66e8f15084e3912088c03f015a116478d8f170a1a44f40888b950ad639fa088c645007e02b422c802d1e2e1a5478d850d096a274449b8a1d13ba14b489e867b0cee00f4008800f0dae45b435987d10222087c3c887550eb2246478580f5102e167426b84d90d7a012c7908f0d02ea206240bce851d02205c73d87e11e4124660248f4d09b240b479044598c4213f4291421f85ee1e244968f1d11421aec84c41118dae00b401f8f170d2a3c6c28684b513aa24fc50a803d1e461e5c32682f705e63c3c48c86e90372429478940ada27a00fc78b803d09c6087c7918111015a191422c8b5322d603dc8b687971d1e0bdc47d8e4696a73c8c22c8f1b0efa003c008852f0a62155478e8f0b173a03e436b82cb0f2d116622c85530a8e15545ca8717173911663228b9722d6158438b8e78815b044410f8f23007e3c5c34a802d227a138c25989d3127627ac4e8893713ba24d422c80ad1e1614c402484d90b3a0a3c78d86a70b2e17bc8a1476986b63c42147c50d210103de36b86a11d161df478d40ada27a003c01f8f1709c61a5401684b313a224dc4ee821f02220044056918f08b20a3c79180f703c2079c31a823504763c3432e80b7009617842f7850b21363c743b486a30d42166430585228ed30444007801101f20b4416580ad016e142c78a80f703960aec8c7821f1e4600fc78b8695005a19dc27184b313aa24fc50a89d1126e26f433d8679007a00e4143888d0ed2228448c86a70b321834469881d069a0d6c22583991e21246634a8f1b0d661ba43ea87d9214a1052446c7170f2d116600780111d122e6c29885570a963c2c74d8e7d01f21b5c38b82ed0f2d0a3e33d86770022003c331865b0cce18bc31a85ef102e03dc7908f4d1e15044610f8f23007e3c5c34a802d227a19dc00784e30966274c49d89eb015a19e401e8039002a027c051828f0a5e14c478e8f0b0222044c787864d111a1b5c3cb86a708b21dcc07089190c32198c30185989233326c6718207183d116601f913d0cee003c00a8039007a02b478b84e30d2a00b425989d3127627ac10f80a3051e14c478581130cf214bc78e8111111a1b5c3cb86a70b2e3c7c3ba8f231e1e193452d867b002222843ab865b01fe363c6a08641051238ac88c8869033e116478888d303fa3c541b685b108f220744118908911b3c8c787864d0ed2196c73e85491d35196e30c8fa4851f3c8c33c86771e2e39e42868f1b0d4e1a842cb828f1d1612043bd855f0c463c7474487690bde18cc746866311fe090c723428f82023c8c33b877522da0be42ba8e8f0f2a23cc47d88e11d1a391c748838d0eae2154143880304c9087e01f8f170d2a00b489e84e30966275c4a1896d13a624ec4f589d1126e2774056803d051e040404f80a31232325c73c850d1e361a9c78f85970cb61dd48b687830aea3a3c78e86bb1e96136c785800902223c3c10f82191c8e053c49287b91d19196e73c8e8b0902157c4468e891e26196c0d68f0e92330a3c051809f007e3c5c34a802d227a19dc00784e30966274c49d89f713d6274449b89730cf2004c29785311e3a3c2c0888f0f123245a43b48b53116a3c64790859f22a1246608087750f063c6c2868c950aee087c1058e4519ba2464070877296a714c4785852f1e3a45a43b4876d116a22f40708f211e2a20f47868b53173e081c0bd85e119352e7e60c854918412d4e672854919b920f6095804b0b4e124e0c29090851f00fc78b913d0cee138c33c883d051e3c842498b530a5e3c7445a876889270a3c7908011015a463c01f85970fa2464a147c83d002202b48c7803f1e2e1a54016913d0cee138c25989d1126e28144ee89bd0cf200f401c8f4d1e16124c78f85970b321e6c305857920fe1a841478b53a2d62e5c745865b0ac6306c7878e79042e02ac64b428f8022003c07b81cb01f20aec35e852f1e3a))) (q (q (ReplayFast.packedGroup 6 0x3c2a3acc7591e391d963b28f1c8a7b02f429e4541817a1ccc2a040ef81de3c2a29dc7330a75038e0718f0a81bf037c78540e981d23c2a072c0e51e1503c60788f0a81f303e4785432386463c4218ec31d1e2111a62348f149f0f3c8c7c38f1a8ed71dac78e476f8ede3c723b9c7731e391dc63b88f1c81f703ec78545f18be23c623e7c7cf1e3d161e78f85871e2d164e2e184ab0b251f263e48f1e8fab1f5478f47d18fa23c7a2c5cf1f0b163c622c7cf1f0b1e3c5a263c4c71e2d1f663ec8f1e8b073c642c18f168b133c642c48f168b2f170c3d984ab0b2d16663d984ab0b3116463d984ab0b86164225fc4bf1e2d161678f85851e311f5e3eb8f1e897b12f478b458d9e3e3c642c68f169037206c7904815902a3c82407c80f1e411ff63fe8f209007200c790480d901a3c821b0cf2106c23c32409c8131e41201e4038f2088bf117c78a47698ed23c820bbc1771e190de63ee841705fa0de21bdc7dd02aa0bf41bd430d861a3c4218bc3171e210d5e78a83571e210d7e790835f1e290d7678a835d1e190d9678a8f0d06ca3c4222bc4571e290dae790836b1e210dc679083711e29116e22d8f1488ab115478a445d88ba3c520b8c1711e19113e2278f14925724ac7914f519ea23c8a087cf0b021e3c227dfcf0f1e163c547df8f0883cf3c5478781e71e150b4e78a8f1d05a63c2a02ac0551e15013e0278f0a86fb105c3ee815506f90dde0aa841705fa0dda1a1c2fd076a0d0a1a3c7b305fa0d1a1a2c2fd076a1ecc1a242b580f60ed415a478d9e461e3478d448d9e1e123478a44959e26125478742cb9e3a0b2c78541179e1e045c78542c99e2a0b2478e411b9e1e046c78441139e12044c78542c79e2a0b1c785492d925a3c8a3edc7db1e3d3ed67918f1d1f6a3c6a208c4111e25103e2078f12881b103478947298e523c6a397c72f1e353ebe7898faf1e291c463888f1a8e3b1c7478d47258e4a3c6a38fc71f1e353f5e05e807b1fad02960528f08854f3c4c1538f08855f3c4c1578f1a85533c6c1548f1285573c6c1558f08855b3c4c1568f0885633c241588f1a8e5b1cb478d42b78dee0ed415b47cb8f963c7a19ccf1106723c4a19dcf131e3e0cec7884f6d9e3e3db4788431186223c421a4c2fd076a1ecc1a447d38fa63c7a1f7c3ef1e2510162028f12880f101c78943f987f23c4a1a5c3b50f660d2a1f6c3ed1e25100e2018f1287ef0fdc78943eb87d63c4a187c30f1e210c4e1898f1083d73c540f58f0e83bf077c78a44919e1e124478944899e1e122478a50ad9e1e42b4784423184623c3a0dccf131e1206e4787417982f23c320bdc17b1e1906060c08f0c90b3170c3d987dd10b13cce7908f131e663c4227cc5c309f113d625584f489e3170c25584f089f7170c25584fa9e8f3c7c7a38f168b2b1ecc2e185948993132478b46c38d863c82362cf1d0d8a3c82364c6c91e411b1e3638f1c8f433c7c3d08f20a287450c7905043a0863c82464cf211e2a232478e4f739e3a3c847b98f108b633c3479085b11e310dce7868f1506e63c8241ccf1f10723c821d0cf1307423c4219acf13066a3c421accf0d06b23c421b3cf211e2a0d9c788439b9e263c441cd8f14862b0c547884f3f9e2a3c3479f8f108edb1db478e47278e4e3c6a240c4811e351cae3958f1a896f12dc78b47138e263c6a28ecf170a3a3c2228dcf170a363c6a28bc5171e2d145678b85151e351c5e38b8f1a8a433c242908f1a815f02bc78447238e463c6a260c4c11e2d1c863908f1a8a5301ec37b85288a5712ac03d86f70a55028e0518f088a333c6c28c8f088a471bdc25585229edf3c5c7b78f1a897312e478b48d791b61ccc3ee841711ad1b2e39987dd0d9514fe05e87330a7d01660aa80bd00b113ce2e184ab09e5417682e8f16807700ec78b44bb89763c5a261c4c31e2d1ab678f86ad1e2d12962528f169e533c847948f0c86431e9c00a801307220e54190833b1e25464635c9182a31f138c35e918d809640b28c1c8a91e5d45b61c2824ca2d7012c2728f3521b712cc4b9d0db12e5459e0958161117a052a8adc12b039e06140b0513d84be0b5a859c12b030a42ca49bc6b911521cfa1b1c36306ae0a1a48ac011001e0a6414a806f0beb0aec07ac0f51e150d6e1ad836b050d0db6096832d10320ace5a98150843f29444b3411187060d2a056c677043e0d3408886a71e3e1a84056852d0d2a19e401f8f17007a00e401684e30966274449b8935134a26f440c8f1105663c34095804b205a1af435d800d1e423c741b3835b06d63c5414382ab0f0a460c008800f02260b2c17d80f50ed611bc0e588a1088a0a4422442b382221a9c78f821f069a00fc78b8695005a19dc89e82b309c612cc4e88937134a206478889dd0b2e1a840568679007a00e4008836906b20db414383651e420aac7a68f0b0226463c2cc86030c16183429d878505961dac17d88d3123624542fa4819825a1e741968306856700fc08886a70b2e02b429686951e2e00b42ce82b31e1a16c479084e30d7a4242159c6950b3a14b401f8f17005a138c02584b31a7a136210fc03f02221a9c056867b0cee0acc8ad8579043e16642fe88190c6e004c007817903e614f24a5c94b12e1206631b85c10a76232440c515b8026005433d81110d4e3c7c8a2803f015a14b434a86771e2e00b4007915a8567) (ReplayFast.packedGroup 6 0x200479045c18fba05542e045e98bd23c622f3c5e71e3116ae78c85ab1e1905ce0b98f0c8b6f170c3ee85b68b771f742e181550b7516e60aa85c30b7116fe2e181550fba16fa232c4651e2921762e187b311b6217242ac8db0fba1ecc42a485b91b61f742e1885a9227244c791491d923a3c8a491c9231e4520164028f209013202479047ff8ffe3c82429c5c30f661f7446d88528ff71fec79047f98ff23c822f7c5ef1e3117ce2f98f188bcb179478c45eb8bd63c623d1c7a31e3d1e963d28f1e8f8f1f1c78f48519e46214478c48439e32210c790483f9e4220fc791433f9e260cfc78f43379e3e0cdc78848499e3e2124791483b9e4220ec78f484d9e3e213478c43419e3e0d04789433d9e220cf478f403d807a3c22020c0411e2d0b5e20b873305ad0b5620b80bd05a91e5646d87330f290b7639980bd082e0b7216cc733017a0b6216dc733082e02f416d41b39e1e06cc78441b59e2606d478743f187e23c4a0decf13037a3c3a0ddcf0f03763c220dfcf13037e3c220dbcf13036e3c2204ec09d1e11025604a8f08923f247c791487f9e2621fc791487d9e4621f478d489991b61ecc1da889891073c4c4418f1e90f73c8c43d8f1e91033c7c4408f1a911f3c6c4478f1e87eb0fd478948899e263c8c4448f1e91273c4c4498f1a8813102478948919e263c6c4488f1e910b3c4c4428f1a87e70fcc78940bb81763c2205bc0b71e1102c60588f08816b02d47844f719e363c5c7b88f08827304e47884137826e3c420b7c16f1e193cf679e8f0c826b04d4786413182623c32099cf0d02663c42205c40b1e2507fe10280bd082e07fa0fdc20502aa02f420b81fa838701ec10281c2838301ec1da820503810da678683691e210dbe78a836f1e190dd679083751e190b4678e82d11e150b3e78a82cf1e39210678c88411e41211679188451e3d212e78c884b1e3d20de78f88371e4100e601c8f0880a3014478645ed8bda3c622f1c5e31e3113be78c84ef1e2d13b678c84ed1e2d3d6678d8f1f1eb23c823d5c7ab1e411ea63d48f208f5f1ebc78847b18f623c423d3cf1f0f4e3c4218cc3191e211d3e3a78f1c8f033c743c08f1a8e371c6c78d478f91b61bdc399878e8f2f236c37b8796898b131478b47cd8f9a3c7a38ac7151e351a8e3518f1e8d5f1abc78f46a79e3e1a9c78d47198e323c6a350c6a11e351aae3558f1a8d631ac478b46a58d4a3c5a0a9c1531e2102ce0598f08814f029c784409f813e3c22055c0ab1e1102860508f08807f3c5c01f8f0880e33c2c0388f088d831b0478e47538ea63c723c4cf1d0f123c8a3c2cf1d0f0a3c6a3a6d05f1e451d2e3a68f1c8e931d2c78e43b18e923c7216fc417017a1ccc16f42fd85fa0ed41d843ab85fa0ed420b83aa9f873c547e18f12859b3c541668f0a9fbb3f74788413b82aa0bf409d47918dee1ccc3c842b980f61bdc15c489591b61bdc3d98894912f236c1da87b30dee225a3afc75f1e391d763ae8f1c8eb71d6c78e46f58dea3c72378c6f11e351bbe3778f1a8de71bcc78e46ed9e3a1bb478d4f679e263d9c78d44a391b60ed410284a287fb0ff478943ff87fe3c4a1f2c3e51e25128646d8205082e1282492c9251e450fee1fd8f1287c70f8c789449b91b6105c1da849a846708cc787423b84763c3a245cf1509163c8a241cf1309063c5248dc91b1e450fa61f48f128933081420b83b50931127646d8205082e0ed424e449f91b6105c1da8205093d10062008f128483090478744859e263c3c2428f148487090c78743e787ce3c4a228c4511e29249e4938f2292432484791445388a63c52124c2491e1d09361268f0e8497092c787424f849e3c3a123c2471e1d24ce4998f22916b3c8c78e88b51e41222e78d888b1e451e1e3c38f22922324447914f839e463e0c78c44979e463c3c24b8f128f173c8c3c58f1a906b3c8c79088351e3d221e7918f1b110e3c7a423cf231e32211c78f484f9e46213c78c48b99e2a3c8c45c8f209f6f3c8c7db8f188f073c8c78e87831e35123e791848f1e29121e79184871e253d3e7a78f2288c7118c78a40ff81fe3c2a329cf230ca63c3a2d6cf210b5a3c6245bcf23116e3c8245dcf2311763c72463cf1d118e3c822d7cf190b5e3c320fbcf1503ee3c320f2cf0f03ca3c320facf0d03ea3c2a2dacf0d0b6a3c82466cf1d119a3c52465cf1511963c820fccf1503f23c2a45fcf15117e3c8a328cf190ca23c3a0f4cf0f03d23c2a327cf230c9e3c62293c4ab00f61bdc29345bd82aa1f742e185bc913f236c3d983b50dee227a44dc8db0dee0ed444d489d8dee0ed43d9889c8a4b12ac03d8524847b08f4787423f847e3c3a070c0e11e15036e06d8f0a81bb03747854237846e3c3a08ec0bd00f6081408e4125840a02f4092412780f608140934123840a01ec05e8122823f02f403d8205023d048605e807b02413e7e05e807b1f3d3e0603d8f8082333c3c08c8f08822b3c3c08a8f0a815302a478440d581aa3c2a04bc0971e11026604c8f0881b303647854f7d9e463df478c446788ce3c52236c46d1e290ebe1da8417075d0ece20b82fd07650ea617e8417076a0ea20e3c07b076a071a0e2c3b5040a07121d6c417076a0bf41d647618ec23c722a1c0bd0e66150a3aac7551e391d463a88f1c8a6f3c7429b8f0a8a733c7429c8f0a8ecf1d9c78e40f381e6)) (q (ReplayFast.packedGroup 6 0x45548cc8d2b00be150c69982631f6605dc5a881e50ad63c7627a86df1a6905de8aa82631f6614c469791991a56017c2a1817709fa3e448cb4177a33634dc8aa82631f6614c4697853f233234ac02f85431a6600640078d2d0abe34d47cf87550eb202e469d8d0b04620afc7c481771e39466e8aa91990be234aa7c8c101034e14fc29880430a1613f431480a70a7a14a47c08f9f011e18f4376894d0ed6294435a8f9083cb14c46978d3316a209342b0810503ca34b48c9c5170a7945568cc8d2b00be150c69985d109f21b8469b4263a33234ac8c991991a56017c2a18d3300322a8c131919b195a093412481591a6217ac69b805901be037408b90ad1a5e151c2a9852f1a5a34d431486df233a1e0c294860522a9466e13191991a56017c2a18d33233634bc2aa8b5100b2036a8cec7970e3623cc69c519b80be016407751998a8634cc2b385590a9a15945a88d2d1a5e34d402e82f901be13f47cf8125014e465e12491958c7e14f28c9cd1d02ba178c698515d9272003287cc4df0ee300347bb893882e718ec2dc81728edf1dc4340876e8df734d46968d390df612022a1d15d21f201742a18019001e048c09282f905d634d468580c70c6a464c05c917f8c32080c2f68d2b228245fa8c9c61f014e080c69685ed0ab634aa063ccad03a2081c0638c5d1a5e187c31886631e11457687c915d1a623ecc06d8159195943e62a18b51042e083462e8cad0c3e18d4083820321f145768ae8f54a2ff153c697515d8c5e150c0c48173195a081c62e913b8c3e080a2a1c54322763ecc8ae8d310c5e44fc8ae916d9eaa34c28aec54322763ecc5a881590b4232b487cc0ef1a5e154487c4543847e08e465685431a5e14c47d981591a62061c7aa51558c161bd42e085090d8a205427f454380ba0064007863101be150c29e86f509fa34b405c85111f3e3c3a89dc019001e2d4489d8105195a02d406191499a5e18c48a0c4fd0a7944fe2bc85b8a27b1654356513b8032003c11a823916a2041405851398b8e2fba89bc8e11a7544d617c8126a25b245c4918d3b0fc234da893c2f9024944966988d2b0eaa132c697511d941a12c44ecca0113b1446e3d09162a1f317b46954f218096136a78fccad0c62081c7848c5d1a6a187c48b8923040634ec69b8f551e3b32b478e8d309e1318c45f78cad040e317430f8203041a1dd4784874d1a763c7c2ad8d2b0bce17cc6988f1d1a6d3c7e3a68c5d16a234b405384fd0a52048c04785250dda03944a9905d0e5211a451288711e9e0e444db83dc9e1318c45f78cad040e317430f82031e1234ac2ad87b31a593c265f78cad0c62179c2f98f091a6234dc69d8f1d82b21f8478ac37322653c462878d2d0a4a186c31482489e1f34b43958f0d8a1e4172784c775042234cc486877909021ece27e853a8e670bcc177893286433c7c1908f10882f45b4787435b9e420d6c78843b58e66105c89e43639e2a0d8c7884111876a1ecc08840ad815a3c2246dcf1122923c3218dcf151e1a0c6c788415582aa105c89d41979e423c540cb8f1082fb05f4786420591b60ed4102911c8393072478e481f903e3c8278dd13f1e353c5e78691271e291aa678b8f090d523c6a32dc20511b6196a37bc6f7076a44e27e3c3b50dee44da785cf1522fe3c32446c8db111912ae3d984ab228103b60768f0a80a73c3478580531e11315678f8c551e211f7646d912c81370ed404d447f88fe3c2222cc6f7095611622e1c5c30e661f747e345e18956178287bc4ab22b913de25584f698af0ed420b8c56a1eb12ac8aa50e791b644d2870d1251e3942e6788911b1e3d3d6e7888f5b1e413c8e78f90b91e4501ee2e1807b0dee236c870479380f61bdc3d988db0f253c4e78a8f1b1e26439c79050c39e42430c78d50ab91b6170c87b5041a0823c42842c5c311b642aa82fd0f51e411eb67908f150f5a3c42827d0f91e4113fe27f8f1c88d73c8478a846b1e1d40c62e19030a0533c5c8278f089fff3c547ff8f1c925f3c8c7898f1b125e3c3a812cf0f20523c2228fcf170a3e3c22808d0111e2d406e8428f1ca02f409478b4fef9e2a3c847f78f1ca01b406c78b4f199e2a405c78948d39e12403478946678b86081446d8666846b08d4787423984723c3a0f1cf0f1e2a078c78641f39e1a3c540f98f0a82db05b478641e19e1e3c340f08f0a8cc7236c10286628cbb170c46d865c8cc3236c10285c30cc1199610285c311b6199232fc8db0fba105c46941fd840a055420b81fc8407170c102865e817b055420b80bd040508061028155082e02f410046599e46196478746579e32195c78746559e3219547914245848a3c3a48bc9171e4524364868f2291a3236c39984170fba234246cc733082e1f7446c48d591b61ccc20b88d4919f236c39987dd119d07b678681ed1e1507be78a81ef1e1907c678a81f11e15076e78781db1e19077678781dd1e1522ce79188b31e2922be79088af1e4522c679188b11e39230678e88c11e41231678e88c51e2901ce0398f0880f301e4785407780ee3c2a03ac0751e110e8e78983a31e210e9678a83a51e210e7678a839d1e250e7e78a839f1e251d5e3ab8f1c8ec71d8c78e446188c23c52073c0e71e1503ae0758f0a81af035c78545b39e4216cc786417582ea3c32408c8111e4116a678c85a91e41202e4058f209003) (ReplayFast.packedGroup 6 0x172c5a886fb099634c406384f68df7047c69684f311b9172e2e58d2d0a9613cc69745cb899634c40638c5d1a5d132e2e58aa2823f047c01f8bef02ee16342c48aa11a6232b469985ed1f0619442f78d2b1a6e20942658d2f14ae2d442ae85691a5a34d428b8f6f0f1e1d443aa86fb22c634e43d4889494af08fc856853d09fa295a656cbef1a362d4465685d39a5a23742ac85d31a5532b604e8cac9a3715842aa8d2d013a34ba550cf551a66031c69785470aaa34b427b8b50823f2a84696811f195b12dc4464c5d8aa22a8e25b8d2a9543047c46ecd2f0a8e34cc2a58b510a8a34ac2a48d350dbe0194455c4f90bd9047e06388dd1a5a144482e811f09e6174c5a885611155047e6968d3117de05dc08f8aa31a5613242ae855900262d446998239195a05640bd48dd818e34c45f78177023e2a84551809d09fa34cc30d86310a52417425b8d2b0b963e0c261858d0b0617bc69b88250a7a14ec37686c50d261ea430b807703ba00ac656815902611bee31880c70bde34dc46e8d3b0a7644922e9c4f3018e34b42e98d3517de05dc2f685f11a6e34cc69886fb0b1a143c28690ad0d4e317468d87d71a721cbc47985030e9224b431e854098bb047c5508aa30286317411881b9012a027c65683290056056409946fb97de05dc08f80c71a621bec68d8143065a31741188cad02b222b6099817a8df713cc0638d2d0ba634d436f8bef02ee17b42f8811f1a622a8455183250df6217c25f88ad0a7e42b406c80e3006200ac656824902b2069c0c081331a3f0d341b648ad9a6e34cc6988aa115461d443a487550d2634ec3cc87e111ce206c7ad8783125a0d3409683070d3221c4882485f80ca13d237dc4f300ca34b42e98d350dbe13d425e45d38abe22aa279cd2d018e34c42798d350df6157c69986310c3a19745f7891d0b9a34da279c0c71a6213cc31885d289e7031c69884f30ba744e469944f38c3234c432e89231a6e17345f740c78c6e031c5a8885f09e622b42e98d2d0ac6158404185111a6a34cc62e905d0c3e197448f87830e5e3476281853a915b13cc01f80c70c6e174c05a80710a0a14f22e9c5d3115a34aa2e9c85f0c6e031c5a885670ad234cc69a9085124634dc2e98bee915b12dc279c85f09d634ac278c4f1050a13ca42fc8ad018e2d442b0885e818f031c0bb8bee915b3d54699485f9a5a02745f747378f8e1a4a063cbef0e6e34cc45680c71a5a156469580652062178a39bc85f047e18dc03285e709f240c427984b704fe1bec30e865d121a12fc69d87370a7a048452bc50501711cde6968d3501ca42b468585111e1e1cdc3764a5583c2292607a802102f522b66998d350abe34b42b58b51018e2fba455c5ed1a6513de44680651a5e22ac69985531a6a1b7c27b48ab911a01942f384f3096d22366978d2b0a9a34cc2658d3110bf34ac2738f5488b31b5c44640ab94a2281435d8674813b19140638b510446093c126863f032613f42b3856b1a5634d425b8629034e047c5508aa30a46149438b871b0156027422c802a8d9f1e8c30b44ab8a761d4222cc129006e34ac28584af21ee15f44eb85430c2e166451285f10f4625b40f2c7db064a0542063c0c70eea15946958459096d031e27e852d0c8a34d4063853d03c9031e063810109fa1914285811f0bf218dc31f863d1a6232b41248d3b0b8e05640d380a702f606040998529011e0d3438d894d1a72294447089a5125a206442344599a6a154c697856b16a2019436784fd0c8a047c5508aa30be2188422c8d370a4a23f404c80a3126600ac25588868d9f17442e38d371a621b8427bc4f7096d18b652089d50961150e69885c71a6618642e68d370b9634ac0c3811f096e164c2cb90f50c06182c2be87cf210a148c0bd8913106a3ed40f188a91a75098e2bc85b684333ecc02a837c83cb05dc85681e51a5634bc27e80e31e2212da0f2cd3302ee15342b28d2f1a6a13f40f290ad01c6092431485290e3634e429d8755226e1e0a0f2cd330a9a07920bbc21916a2031e06380651a5605dc69982110ab215346568d2d1a5e038c31f914082ef08645a880c700ca34ac2a18d3502ee098c2a791488a8708645a880c700ca34ac3168d2f031e150a316c21916a2031c0328d2b04de09f43188f090c32063c3318f550bde245c48f8d311a6e34ec69c912d0c5a0e04367885f1066292452b8a55115622b416e8ff68433047c5508aa3042e08341118107021231746568d3300e2187c31a818f0cc617b4695855d0ad215446968d351a5e02ac48b80f3005634ec685818503e605b421d8d1c818f031c68f8d33042208646568c5d01c634bc2a385531a5a34d489a80a69a3f031c13182f9024e347c6968f091a5e1514695818f0bd93c26131863101c603946568d0b040e317430f86631e3e245c21f8d3a9a3f029c0c78c5d0bda081c6958cad01c634bc2a1c4cb22d9098e69a81770c36063c2f68d2b0a9e34bc31880e301ca198c6568d0b1e12081c2198c5d1a3e029c0cc81c282ef34d469686fb0a92156c30e8d2f1a5618c42a140c78246049417c82eb1a6a342c0bb8d33018e18d41318d2d0df6156c30e8d2b0a87080c2f642638c6a45fa0f2d1411a5d05de10c855f18ba029c696411f8a8634cc8cc8d2b00be05dc111821104322d446568c5d01b6047c09280a705f234b42af8d3482ef)))) (q (q (ReplayFast.packedGroup 6 0x3d82973c44b06164b9686c89c0a5c7221c78449619402258406752e18f3e1ae4454835125bf1fbc8f9d0cd10312afe160839923e62afa96eca0522ad4b6e09692cc88270c9414e8412a5b301ac04552d7904620a43a692d5891e24b2969c9eb25a3294c4a752cf826204d436786f30c2d4b363cf835125970e64915920aa5931d3423352c785aa0ba449852c588c61d9c23352c38c92063c2ef44ad8d3612b2960c74d1a614afe7fc8a2ea57b187432e52bb8f4e43ac37491d107220e5419d9158a57302f409b819f06454ade0f19132a56b06b41125087820e073484340d1820e0342959c2f30f2d4ac6151808ca55f0e4419152ad820e073406552ab8b1e185a954c8911e114a9e4d389ab14a628944f589530ae202343ba829d0e514a963a6876a8d9f009c09881350d9e1a4a951c6a7111e148439752a191221f6a94fc9a714a6256c8f1529d82ee1a4a94dc8910e514a664f5856ea52f223c2908f08a52b0c9420552938f4621ba948c50b034e022a81cd03902d5166e037859aa51f123c946cf8312654a2e875832506620e6c7cc5289a1d60e9c3d78322a50f1b841c38858a50b06e420a52838356022a940c13302fd49fe32387dd1ddd49f619690e2a4f706b40a84f7d890e3d3c7be5279870e215293bc01302f5423614b908d0e0d25664e88a5112b23f8a93ac76722c549ce3768f589e1f3c3c3ca527194822754257526f8c4214a2936c06d058234bc8798742a4d701b41cc8d2f133626745298a41143e26a47978671025a0c2a91fc7a11142229c91f526985921daa933c399053147ee4e891b394a22872558c7a122c6143c082852d248a1d6c3b38ab11e921df48d94ab18a1e3d6415f91fb156149960c38c3ea4c70eac565526180e242b40d980b2a4bf1884291525d8b16161430b50f1a1e2269a92dc2ed0f2949663d0883524af22e48b152558c624212929ca531336494603783992341493e513924d940227c2925c7550e921d643cb82f70d262b5c55b84291635492615f8da8a48f1d243cb869305e60be401180b4a48b1e8441a9243916a458a920c7a10eaa1e5c91fc83522c548f614e80b4a47714343be82bf1b3548e64488480a46f0ab4153835aa46b15ec8b15233808e074c0b0495f944a257c7f152318dd63fd2865c39106161ba48654ff580da3fd2917c247048a1f74247522d94a6256c833522b933a4364185522984d609ec1bb45cb8b9625a2789c8c31e25489e59480e317d148960d380b8a4470404083922180e202d290fc0b90162142c080856ea43b3d3c7da521b8356482290cc6250b29484e0189212a42f040408281b908fd485615482af050d484e0d8836ca4230e4c1d48ac0a41f01bc15f8292a41b0e64905c6e923a14826018836ca40f186c101520580da34ba901c619040548065f48c1304262ca28ffc823125916463018590a3fb18c43eec6190fb946ce4e991b30ae1437e7db839721bd45f6439917c8e8b0b143bd88a70e871d0c3378744a3f718842a1459b806e166a8fcc129006e00328fbc29d0a1602e28fac19f237d47ce8df8aa4a3e31ea43494fd383a6011c097839900de0afc18580d31fa6269a8f7c101048947b615582b1050d47ae39680b8a3d31dec3268574a3cf29044ea84aca3cb079c12651e3857e033a8f0c04703a6467a8efc1f3030547761969043228947663ce91d8a3b71e6482191d9865a1f028eacfb71a6a47548b051d78e5a12028eac34f2085474e0c78649029e177c885d10b12d1474603782bf0535438e01b869d21c612ca8e7c1ab17b1473652089d4a3972d4c18451c98a3a02e264ac6991929471e01b869d029e471625991c39f2225b28e0c001029d46fe43483b2a37b18fc074819d03fd46ee2b791b9a366274a8dbd1b3142546d679c850f235f46bc4e951b394a627aa8d8c48503ce09228d7ca5313d615b28d6c109165146ae161806f234646a67ea80d2a34f0a8c2888d48a34b1ea44619032a3470e448d0c6eb05860a6a8bbc00d22ee27428cfcf3900d604144e98fd3019546767fc89d0a1bf208c41c879d065621d434e90df0611466e17b8794a33326bc4e38a390f7d465e3ba8740a2ff0aec1c8829d052945b633d9032a2ab123c23351498a861cb28a0c9ab1ec144e630c8594a26f1e8441a9160a26b26b40a7912d940225ba4a0c941001944961c88466a21301dc30b51058d3a00dc40c910909653fde094812f02fd3e4651289d69e3f06e405b4f1d90e63b12788c72d0e5d3c3e17c82ed01e93c2635387269a7718c469bc6190cb934d67db88b9103534c62478f889a5f1bac1608399053534b62d0804b09b134ae36184f89a371bb437788d4995b078412645bf8c0616fa62ec9a3052d2fbe5288a050ce92d4644a86ec954715e42ca4aa18cee19e488040bb8ec21d6c34940b7816e004405d4a5783c2060a507c36d228525fe507867491bb292c4bf488d8b4e277c37d47a58dd61cf237dc04b09bd174e30186090275172e52989888a8713f429244f78c4e14a2265c0df01b200aa0bbc7a50d9d047e01f8052818f003c00c80b0813b132c04e8d33023e186c0638bef02ee43dc2a185ec8997132c06344f383ce03d208fc0c7023e132e2718d2a823f34b446e809d1a6613cc2f6409d97de346c5a885d317de346c5a880c7013a34bc446855300ca3c72063c11f17de) (q (ReplayFast.packedGroup 6 0x184c72a8ca1038a0ff26edc18110720fe429684e10b1a1de435d850d1d8618b447988e71e6242648d98a108c5b1a6c286828f1f4227b4000862c937b1b6c361869287f306043d086bb0a5a138435389bd0dbe0fe42789031094a09f413b828100be018c03287950b1e20d444387db0b0e12dc1a190fb0b3a18dc26b853b13be140c529872f13361cb420183f700da376c697820303ce48ba87dcb770e5e1cb420183f71bb618c448b82030a76458c12286130a0a1a1c0f0813b0055376e1278649031e46b21fcc5e3030220e44de86df0d4e1e845bb8ddb09fa1c6c38f86210a761f6c318863d0b1a206c27a8543070609f413b806300ca01c405883430f2a0fe44964ddb8dbe1a9c2708ddb0f2a221c3ed872f0b1a17b412c84f5050201941a1872d08060fdc03692ef049d376e36f9312937b1a9c0c089bd09e24c0c2528ddb0c6e14ec28184fd1e121cac44388910ef6191c1948b131bca3d6412c8d2b05020d0a6edc4f1096e1a9c6ed8835110e2ddc3934ddba6061a9c3bd86471d7e292437087cf0fa613e439384811bca01942818329177e14ec3968083021218fc65583fd0499292697b86470ef643ec77b49bd8bc616340c088390f421384524850b09fa188429d85430c6218fc31e80711036458c874834d0d0a1a1c361877b09ea44c402f806300ca00ac07a82bb006e174c257837313a2229c1cc8a51137a110a524c18110722ddc52492e296ef140c40f863d0a7529260c088390f421dec52493490d021b0c78484f500ca17b444887d7065237945bb85611bb54d268b191610c7a0dcc9a3c53b0c222352524c77b030214b42708a48a68b0aec2314a498d76012c26d89e1148228844ef8a53134e04bc41c8037205a19ac336873d1142206c40f834d1e120c1c19488908b870d348b04181830229242e193418dbe1e44779c27d2061170e29684e10d76167c26b89e114822884373930f13be294c503914f0b8613c43bc84b71de54c661a687f29de73aec3808ef311121f5c1948de0a62709f4979c4f50b19447627e853b0bf2148c2c64a498302138488e858c83031aec29684e1268206042cf84d713c2290451085c325e61dd481880651f661bac8c1874103e60aec52452f38302170c98192f28b8718dc2e153038c6214ec2fe850309fa197497152f3a5e6060297bc77b0c8e3bb2979c52d09c21aec2cf84d713c2290451089df14a6266c27886eb23064c3c443885709fa3dbc29d92310c7a4c0a42bc52d09c21aec2cf84d713c2290451086eb261e221c8c18f090a0614ec31e88570c92063c61b418183021632974c1f302f148ae450892ca1d3221c423892884233ecc95b8a55089e09320c0d3411f66084427e853b0bf218c431b863f0a8601c487486df0e363c3c27a884704de0a04032818106f2253a874d341042213f429d86370c7e04b42fc85430c7a18c429690e925d248aa874c065215a13d437090e918a548ae0388fb301ea48ac423877b11464bdc6248efb04462f2a915cc530ef6228c8988efb1cea193422792b698a7221c4944211a682138410887750dbe13d413e80650f2a221c2f688470dd63ecc35d852d025a4ba40f9894f0b3a18dc26b853b13c2141452080f514420aec3a0494f83e63ecc0bd8181004203d4227845d125908462f685e3268214b498c806509ea09e41418101025a4ba40f980370dd63ecc3cf84e10b1605ec0c08131069a084403692f32456224491c829d129d084685682110e5a48e2108c12d065206b41a181c5262632041088c52a6334d04296812d25d207cc7d9879f02f607cc3758fb309c2004c01080f5057606041a6844f049a4bcc98c52ef82124bba98cc12d263202d29a1c34d226543a632690e8a6831e7c35d852d0b4e04bc1a9804b0df6277c4f18a53144a269c4bc8a43060e1fcc3fb88231142228c45488871fc217b4194848712593d4e5298a071ea54cfe01f802aa67b1ab485c533b8396119a877c20321dd4b76528879b25b9455e45486b922ae4bac79753398f5e1a4a99bc34d02fd3cfe0f98f3ea1df061c87753358dde1ebc1d3887d266722cc4375331830e176a997c7a721d641042c38323074a185a996d0eb007e163c820802aa6570c9462a4a3b94a228ea994c18502954c9e5288a051ea5435686a8a22a64b42b42795323890a0912947ca2913460a5288ec037223948b6006922d127144d689a8306943b0ca40d88148929f00cc287808d129a253c5288a53143a27ac9878571108e1dd4947522ba4620e5c9155321888a4c7e52889bca63b3fe4918531b8ad6175a98cc29d0e5a0ca41cb8307218e0a5298bc6ef24b94c5603881f1036e0e740d25313865206b4183931196a60522987c6b90ef64c36451873ca61712142345309804203d2983c6e705761d0403682a318bb3174514530586523eea49dc0b501660a7449d81b8a607121c83e530183c205ea97ac1e1002201047858117058e03d2367c6ad026a163c09892f50d9d215e42b888725ff123c83e4c01980237a42e68de0a5fb1bac1618296a5f70e5c4ce90d906114be67cf8fd70e554bde0f99133089e3efa97ac6ef0c2d4bce084806d25dd447635c86e70a1a1a6c88e914ea5e3123c49848578ef6191c42b52ef8a1e00dc0d5808b24e22542976c48f04994bae5108a0994822822974c3510f3e46445108a411352) (ReplayFast.packedGroup 6 0x135c4ef8a531336098c88e84a5227e450c0998fb3063e0c8c19d8391097e014c01582a500d20a6288ec52d09c2167434d8f97806e4242131c26313c31b2c3738a4900b6060435d852d09c23e5c41a911d094a12fc92c804b1a5a27844f18a41144a28844bc8f351fc20d3440d88a1117210e43a3511d8d961a6c7cb81810d7614b4270803726c640b27cbc18100b61b2c29684e10d76167c26b89dd14a2278c512897913c2290451089f52132167c454936b0096061c7f087e30bb51b2e8c184b72306129452488870d4e016c0c087a721d61aec29684e10d96167431b84d713be294c4cd911d106a1f6c2c384bf067616e48a181330646014c1c886eb1f2d447636582638c6e098c02d46cba306129452488870d4e016c0c087a70a5a138436588350fb612fc192833b24b216840258d2d030e27744f18a51144a259c4fa8979029a175c79a81a70362082c0388857a15a02ca365d183094a292402d81810a5a138442b86df206209bc03180650d964cf4388911d0062488242bc05b2606215a8c1c4f100b5447644386a70f4e447441a91370fb6450c187934f1a59447635d859f09ae27744f08a511482259c510918326d6061c095934f1de6052c009802100da4d9a524c05b03021e9c88e8a48a5ef278c512897913ba29444b390eb0096061c0958fe125ee05229a7c9e3144a25e44ee8a5112ce43ac025818702563f840a792f7869a0c9418f52eb826605e292cd0eb228604cc7d992eb03053bce0959258949343ac27884a51de618dc29d860b0a0614142dc8a4902663ecc0154ef39de620c497b85a11a3b450c68e4ef38dbe3bcc3ca511d80b61aec29684e11052228c2cf84d713c2278c5208a251442290c3f68673261d34760998fb302fd016e2f1805a844743ac9ad405b83024d4c1118d1d0b1a4d3c02d84fd0a7617e42914d1d8d7614b427085e30b1a17b401b936309b640b44ee89e10cd6294452089d1144212bc4a7850b0d7614b468e82c1232d253e1b38d348447253c88e8222a6d73ecc79f5369801e03d29acc04300964d62111c94f26a6211c2c68223269f1b7c9a787908447143434d87790dce1aec29684e11d86088c26b8f579eae2772111c7df0fc2088c33a494f83021aec29684e10bc6163401b894f0a1613f4257853b13a218fc52889dd09b6010c02588ac929f06049a988470f4e1a9c44387db0b1a17b42f183250d7614b42708d1d0eea1b7c27a806300ca4da45208a210f4a2284454892d129e123c2d38185164e30dc2b08c26a6d300dc4f0896b13aa136c25780090a1e05440389367834e02ca68ec8870d4e43a4393863d1a394d4e0c087a721d61aec29684e126a60cec9b286e70eee4d9c39e88a3114e0e6c0cb5367a1d61aec5108a1f1482294c4f0899b09b6135c0218007009616740998f3f22b20e4485d53658d4e22442f887daa6a74d4c2c6494992920032509ca5314254d4e2f185f1006e060435d852d09c24d4c9b184db205a27843358a4114424d7c7d153638086012c940d14325014d86099934ca6bf2284453935d86ce206a9a8c6df26a14d6e1b383a506454d660f680f4a6af2884504ca090ce94d56510873ca6a7060435d852d09c21bac98785e31442287c5208a5313c2266c26d8043000e012c79f839521754d463ca934f84fa13d29a6cfb302f54d2e4b6814ea6931e7c2cf830909ae3dde7bb89a6a63b290c3f6503f8b3e453c81f84d6843f087c4ee53138362054498e8966a5df078425081f2a5d703a4015525980961dc469651ad87ee100c8d6522f84b20d0a8e7c27d04fe13ea8d6c24f031e192c8e750fb806e3faa6f4c6bb0f3e20a44518de18b3e1fb47c684d69a570e4c650c34f06093006450874682d306b40b44a4d84be0de24fec4db13e3001c14c49af86e6206a4c0cfb303da04c40bd43f9935e2e7c26d4223a5d61cf20c0c3f903021b7c3c8827d042f13d427c858c83030fe43bc81810f421aec29684e1042e13c44c0883513e2167431b84d70a7627744f085fd0c1614145288a410b7227a45108fb3213227f445082bb149a1914101857503c2088a526c12d0d5a1de42968a4d12621f5c44483291bca1924160848e93e306043d08217130220d427886ad07f21de429684e10b1e32843228631040614ec3098d2b04ee0a0403289f10fae22241948c0093e31de435d87db0686125c49588a1213228845138a41140227844f88d2d0ada07842888ddb83720912695c83516ee13c425287a109f234ac13f89bd22c6458492c88a1076a2afa650c12d0d5a1de452687d711120ca46f08de50b8a37a2526c7790d761f6c4948325114242645108a4113c225ac26d84d70002053c2e685c71ded292627884a5002a018c4de84f89303085c27886ad07f21de40c087a10c8e20c44c08a49097e12dc37087cf1d7e13e477c851100ca21dc0388c3f0166063c0dc49818ef2191c4188b1309e2129435d852d09c2167431b84d70a76278430585030a0a29042dc869314423ecc69589fd00ca0b0415d81f301e920c6318853b0bfa197210bc5e307f2447410b4223820203d210bc18107f2376c2c6805b90722ddc3bc87a10d7614b4270850d0d362bf457f8ec3137a13d402d806300ca2ea46158381106229345018981042e3afc1118037231a064210bc52d0c8a18c47c18655236a14ec1109223042e))) (q (q (ReplayFast.packedGroup 6 0x4972548c69b1521275625586bd0a5a13841508c4f0a2227542cf84d713ba29444a6803103623d7e036809093ab27542c64f57914a1fba627c9d5094a128c875803f189e04cc0294c4f89461e9c875805b13aa1ab425280bb0d7a14e429b852d09c2012c2d384db13c628944bc858d1fc20d5402580711fc20d342c782d312e227f427c932f0de607224ebc8770efa1c2a4eac4ab05421af429684e113aa3d244e88a5113ba136c00381b11ebd2756255850d0d3613c415084a321d61af429684e1152204cc7d98037096227444ea89d714a2290451289dd142a25b426d84d70012167479f85f1189e31540bd832524f6078279fc67d0db6014c03184f4989f143434d887121392a4635e804b140b3d5c26d44ab89461e9c02d85390a6e1bb4502833b11224d9427884b7094a4cf42558f08940b1a9c02d86ed09461e9c87586bd0a7214dc29684e1140a06c479f84a5267a02ec36a84ab0eca2a4493f81331f664de42c6859f09f2135c13e827700c6277c015858f14a601a4074829f072a0ad40e3899b0526313c21f8c66911f22044478616a6f33ecc09984a521d601dc0f6802b01ea12ec020872b26b30bc415a527f89c214b435e8a051e7e06c4018804b0256136c4ee8a5112ce3d1a548c1b100621a9c3d390eb152201b42858f090e5622044479041231e0d940f9831f1f120cf417782b4a31f012c095877109b53cfe50281b10062128c35e805b0a5a1384278850f15223cfc0998fb30b1643dc2a1898102f6071c07181e102122cda79fc6bd0096169c1aa84db13ba278c5288a2513a225e45218f3922b619b48394a9180da0a7c048894d14a2277426d84d70086012c2ce8f3e940b016c37684a30a7214dc50284a5267a3dbc2558f090b1a161c44387cf0b3e16dc414927e940b128c02d852d09c213c4502918f1f6604cc02d84f10d4e1bb43d390eb0a7214dc2c5858521ee17c44c0817b02fe185c0f08881035a071462a830d10de02ec1ca8a90a31f00dc35e804b0b4e0d5426d89e3144a25e4521883d20e619b48c750cf9046211c45287f0a0e71fdc3f988a1114a208c3c18f8318a528162518a05173f04cc56acfb306ca4ba2502c05b05a601c435386ed09461af429c852d09c2012c2d384db13c628944bc897113fa13d414186c1039242e43a6801f095203d42e090ad040a11ec56a49fd80be019407a49718256072c0f3818502c5128e35e805b0a5a13843cf84a3025a00c45028971054627f45cf83511c131ba40368399219d2e7e70485110f3e1af40f982d30b1a167c26b89dd13be294452989e9134e420c3a6848708d23e241c8907292e304b43cf86bd0a5a13844b88351173e167c26b89df14a6269c7b04b9f940a16324b8c97109c214b42519359140a12dc5cf529d8d2200aa5cfc89100b61bb435685390a6e3c2436f87510b1a13e4032858f253a31da4b8c4e10a5a128c5028031025a0ca40d886bd0b1a05442cf8971173e135a9b6c06d072e0a7c044937506114d66018936c9c131af49ac4a0589461e7c35e84e11c121a6c5028f489c13128c2788e090b16150a9b7c27f09e93826270852d00b61e7c251850f0dda4ddc44886a726de13c429c85371e121d5436f87510f0613d4137828100ca382463b858b253938261a888a506f2382294ec023004a01dc94e5377806204b419481b100da0e5c14f830901224dd64d58953944a254a9b9c1af26e30424047536f80664db635e812f26b3012c26d8f8593be294c49c8f8489471e7c35e852d09c2128c096935906a20e6418589a714a6277c26b93678b3e16329acc05b0a72128c2c784e10a5a4d640388c7726ce42b24fec6e9025a0ca415083970612269c4d58a53144a277c4cf89fca6cf16342c3859f031e192410185b7186d4d6609686bd06a6012c2d3934f09b60e441cc89e305a628944bc8a43072e05ac0b3826303960614450930aa2a319248a8501380963f82251c79f0d7a138401b84a30d3614342588a0593a226965288a052025128e270852d00b61bb49b38fb300e214e44d2852109461b7c3ac87850f0613d4137828100ca31dc07a835106f2078497786630c9a11e46fb44a3934a148428584e10a5a016c37693671f661a9c01b812d00e21e7c35e8539094631dc1a883990616269c4d58a53144a277c4cf89d709b612c4003866b05360a6415d829d01ea4d6439481e1110e224444081c50cbe22940d683a9190d31de7d981f305a603d2251c6a700ca02a405390ad022613d439482790506221c44884a308f60ca41a181ad18ed2696270852d00b61bb49b38fb300e21e7c35e89a50eaa1b7c3ac87850f0613d4140806300ca03d405a81f303da0784977872d07320ea423888a51c4d26967d986a70dda04b4784872b10e2221c448829d06520e5c18489a7134a294c52889df1362135c1ec859d08e611ec16990ad14a94d9e35380370d7a012c9a784db072e2774448872d14a21cbc4e8935b8a1612ba9a9d0d309614d3e3cf86bd025e0d4c02583f90615016e29f805aa55f0d94957530d8b62206a7edc1d31fb54c0e37387772619460e03791a08feb20a445187f4935f22e44d7511d806e40b20b4c12d02d13da631b85b693c301ac7b446cb853a0e5c375829884c71e7c2d383530fed060627884b680b71b2c373805b03021e9c87586bb0a5a13844f0859d0c6e) (ReplayFast.packedGroup 6 0x16c0598065206213e490686e10e9a24aa9c0c6470ba94dee3ba8928a5f304bc1a99026958726a497193811586016c36284a524e61e84251810525f213f429e86310c6e448492286e10c8e13e40328a6aa5f3128c082805b0dda1ab48a491fd0c8e29ac03292f8958726a402d8f6f158645263c19148958726a4356805b0dda3dbc9b792e30c8e47f44d48f6f00b64e0436284a524e60944971832926f62b0a9c0c05b0dda26a425180490a5a138435e879f09b6277c5298939134e27843568f6f0fba4dbe4488f10a5c726a42c649e1825a2782860c2a100de1ba48604c538f06314a8a4c6ed25c52a4627e85230bf214f24d4c4a309c22a444d4936f22914de61648286a29313c444886a700b61bb436287a11072162c2f191630eaa2c448a48728a6df1a6c09680370966454e4e88a51126a454a7bdce731cda23f473b49a989e226a2560c6730ce23dec14c499f934e26ac5298a2513be267c26d866f053126a602d8a910f42128c29684e110722b0409689a926cb1b141a691ad255316c48b049a9809201bc374839705420a644cd899d14a629044ef89a909b6492e338830aa35b1b141a6834f231323248ba51318dbe1e5a560c6a700b61bb454887a10d8a20e489084a3189e14f425386110c261a4c128839705fa0ca41a18ac0a24318dc31e916296231bb49544ae38dc2216a56fc8a111da44c2548ca9109c214b425180490d7a136c4ef8a53140e1a6c8c44a918d4e016c37684e10a5a128c02486bd09b6277c529893913ba29444e88a91112204b401b89e1095e1cb4285872e9523138429684a300921af426d89df14a6269c441c79f0fbb04b498244a380b6220c25284a30d8a1f7499e86f30f4243ac35680bb0a7214dc5718a910dc213e402f80630b1e161c82091089523129499e87a1103e45d48a185870b71220e02d84a30d8a13c444185e32489220e251805b09e220e4548850d0d361f7487587a10a7214dc270877d15be462c19d8b110cfa00a462a915911060e8492e4b118fba016c25184f10a7214dc57186db09ea017c03185e3107243ac36287a122c623042c5925d208201dc0154ae3894620e43ee90eb00b61b143d090b90176178c40f4adf8a1a1a6c8f38a1495231f74875805b09461b143d09273094a13c456e8a91116a49143c185e721d12b7619d93649523016c25186c50fba43ac93984a512de13c441c8a91189e11cc24d8adf15ba17b456c4add91ce23f4571875515b925be13e936e8fbb016c25186c50f4214e489084a50d5a2c448d6858d12de1b8441a84f90c8e1df413e80650f2e1f749318b131df61a4c3af86f31b52492c1b98809073226041d98e36a4973ecc709843b03e631dc4f8c02102f125be4f8805b09461b143d09121094a1ab48d686e916223ecc29c85370a5a138492588b5248a22248ba859d0b661f6c096834d06e605c425b858f097e0c941cc9109060a008c4d389ab135a294c5128a0113be267c4b784d90002001c0a88299034e0a7415180b8a497016c2519121162246b42c68fb30d5a129436287a10a7214dc323877d0b1e161c25f87dd259e498c8ba837322122c4c36f924aa2131a4c01586f32211498e3aa8b13017527c602d84a3224246b42c68539054227c4370883509f2191c3be827d1f8e1e5c3ee8d5493e3016c25186c50f42448425286ad072e46b415086e90a5a1384931859d26f222d48ba834d065204b418289a71356294c51289df133e27c426c537980b6128c89091ad0b1a14e4323887706521f749bc8ac30fae2c629bcc8770efa163432386ad094a1b143d0869326f21d2477c537f90ca226a9bcc6c50f42129435686930de6163c44d51ad96223ecc02d84a30d8a44842528539095649cc011858f0b1a4de48d686e1106a20ec87384f90c8e09f40328c7726fa05ec4048178a6fb0784977847915ad46b6448805b0946163c37686ad0f4214e43ed84b71e121cbc3c190310e5a197403291aca6f3128c02d86c52242129458892730b1a163c01184ab1f6614e41cb937926fa1b8441a880921ce13e43238065159231dc0bc81ed07514df6251805b0d8a44843d084a50d5a49cc2c6858f04a214e425b832926f61f6c44386470cba2b0a9bdc05b0dda1f5c1a18f09050240c29bcc39700461b143d092450c8e197456493790dc213e40328c7713020ea29bcc6c522c2458c1b988c107552c4602d912126f214e42c685a1227e1ab4252805b09461b143d08539248a2c4432387dd0efa1a4c3a48eeca4c71b143d08397248a458c3be88c90eaa230493180baa6f3016c25186c52242129493985390b1a168489f8b10a65f23243b54b1180b6128c3628539248a191c3ee8b10a4ff2324169876aa243016c25186c50f4214e429b84f1107244842d891631182260492e527b8c4e226a890c05b189e275425184f110721b143d08a9106ee178c8b04c4f85020a0c27a4a9189e220e436287a11192178c8b149d584de09c427a44ab8d8a009c0149272894714b427086bd094643ac3d384ab13aa0cec5488c4f026645641c886e90b1a167c26b89df14a6266c08f909d8546448208fc4a5023d313e25187a721d62a444ea833b0d7a14b4270804b09b6278c51289790b1a3f841a6835507360c72548c4a313aa0cec25587a721d6016c29c85370a5a1384278850d152204cc8ac83a10746)) (q (ReplayFast.packedGroup 6 0x45840959142940f016c51286c5115a128c02489990f4e138429684f1140e20e426c89dd2242167429e84a7156128c67a38132944b289429684e10946012435e84db20f227a44ef92d1115a26643d390eb00b613c408284a50d5a02ec5188511210615c42b780930eea19143248889092e41f2518c52d09c2128c02486bd09b622b4035810500b6289427886ad1332277c96886ed21ea1d440188a23036212dc5884a238112288c0454a258a5a138425180490d7a281c26d4a0d87ba0f841c883251581281e83c89e913be4b4425188ad13321e9c875805b09c214b40828a0d094a1ab405d8a250a2215c42b780930efa19144448847140d2896456899900621ab4251806b00b62b7437681b121ea0224045875114470a74285872a941b277c4cb84e1138f00cc4cdc50f095d22b602d88ad0d8a266c2cd89990f4e43ac25184f1094a1ab487a80bb0dea1d243af853d0c6e18c47f087ad0efa191c92448ad938e12dc4cc852d09c2128c024899b0b3e136483c89f513be3f242cd91511f9a22b419d88890372125c2078a0b8722482c1cd48ad89c2266c2cf852d0946012426c907913ea271c01f86ad1f9a26648a8805b0f4e43ac25280bb13be3f242cd8a0b0a7a18dc31f8631115a283408c903109f224c436a848f21ea0e5437291d0915b138441186e10bb613e40c3805f115928364e3803f0b36128c4cc805b0f4e266c29684e10092167c26c84a50d5a41e44fa9151141614f43188fcd21d602ec4ef8fc914461d445064a238d5a1e9c87584a5017643d43a48a0d95224bc2505d0eb0dea01d434986d509f204647e380b49403074c79a49c789e2266e4cd858c938b271c4e249bb938e26ea4c8c9c713210036500800c931f28044c749e59402279233aca250ce92506512894094072894511493d948224f24fcca4113f125ae520896a93a7290451f49cf94a645724d9ca531461265e52989d2932b294c4d9496994a625a249aca51126925164e78944930b280c4c24269949609a233aca0b0ce9264e506867484d326541344945932e09a212bc99304ad00364a2800c927b24f40064935926a003295cc29d0e5a01b43358296a55f4df40f9528b80524b3a865d0cb073549ce98382d2a4c7003c97a4e098546382281fc6bd207d08460f98210a48f43ac95c52458de24c5a89ac12d22691b3e01486cea2d700dc8b54f4782563d1a82dc4e720b53dee7bd8932a19f433c41c497192e207ca3fac6b90fe91b2e365872ca3ab0d348ea5201a4020932920d20d2575476e8ed87a094ab3ecc52a5049a0921e0a07bc6db01ed451e29991469e3321e478c523f80964be291ec6a726dd2b763d38adca4771ae498142638d7a098a911c8a326bd485e0978d2aa4230cb494551fda42243aa3a2c5330e8947e60849222a2fb1a648be51c9915248fa55fcabf21d545a60839216a2b31b14939514f807e47220cbd0eb032d0c6e099831a9e4f1bac793415587060552638c6e918e1439e31890e68a9b15348b44f3580963cd279dc4eb1e753e9e0378fa69f9f01247e749dda0862772111c137044543d6252933c9fc31b149224323a1d60c8a7ccd0eb1f310c76875831c863f43ac18f46a9894a1aa27eec34f1fb90c861cc8320899312942644ac3a1ea12f212ec25104b9099612982648a13129c2844ac1a1d64562548c2bf0dd201bc95d82970026008491e49dd8d8a0d9c8c4499b9336016c36289990f4e20e4890859b21d6128c024852d09c212b429e8a9112de2744253850314a226f44ee84d90b3a458c922924111921d9c91d49e3825605aa4f0d0eb22b20c7c1c8834d0885266e25184e10a5a012435e84db13ba29444e8859b095a163249cc2a113ad12b628684ac8b37166c02d86ed1332128c024852d09c213c4252933d1ede1ad4362914909b6167c4f18fcd144a27ea2cdc6a700b61bb44cc87a70946166c36288391eb64484253853c8b37128c270852d00921af426d858d006e277c529899b1272277452889d126b6166a4d4c64d08f608ba2cdc6a700b61bb44cc87a7094626a429e86370c7e18f44f086df0ea213d485c805f0052166c0bd49e192de275437690eb00921cac14e806f0b3647e44f084f503920aec16a92af0525278602f817a93531a9c02d86ed13321e9c87584a30092129c28286930daa13d402f806300de47e401549998946012402d852d09c22b0c971899913c224e449e8a531482277c4ce84d909b616742cf86b50f4226a490688c9206526a60968049069a26a44ef89e314a628944cd8979241a3f841b949a9869a012469684db06e619c496549a786520a841cb899f15820c224ccd2e31586128c024805b0a5a13844d387a10d8a266445a8835248a3c8c890859d0a7a136430589df0b72294c1b9899b241926664d387a100b61b149718ac3094614b427089a90a1613f4841853d13d218dc31e8a51206627744cc8d2d241a0dca4d4d2e30c8e2b0c3be89a90d5a12944d387a100b61b1401f84a323fa498c8a78b130d26140c3af853d1b5218dc15f90331dda16841b9514f8dbe491a503c929125a1dd424b81070ae1269e4d389a9096d269e27084a31e9a277c5298a07134e266c4ee8a5113ea4b8c2cf86bd158604b4860915103723f3444484972706141429e86e9241a18c48a7824f012e3eba9c1c889135200fc9718ac30946) (ReplayFast.packedGroup 6 0x1bb41698772a81b13944ef8f8b132e290c25984af1fbe142c454940ca823181c30483aea81f11c462f8c8905de1262a06c8a522913ff603686e91ffa0242a05cf8d1fa150261a6940783c205e2a02c95713b5500e2ce92b69f4b012429884e31f4a50062718f38a7ff1e6c7fc8a3b05261fcc3fb82bb104a22847c353fd936628f29fdc8a30fd94fce9f98090a7f3255c51c53f792ae27fa9fac06b072a0a7c15f80891ff60a4a8cfc0490a62138c8cf53f392a24fc68e684b4a7df25544dc41af806606bc084850f09c63ce44ed895700da022a9f6c2bb1f0d4fae4d1897ea7b71af427393db20b54fa60808088a7cf139425993e5a21a176a9f1c4df209a032a4ecc9d914314f862d093dfa28640ca9eec8790f754f6e4fa907909b94f665f78a2ea7af19142ea42018b6226ba0fdc2010c1207ea9eac84f0dc54f4e41293d18f76269451753cf8dd24e9c85153cd945e4f2e35e89a4a7931a843c086e2940b1aec29784e314094f1e30a88d4a78b26ec50d53c39f2228d48e68a1510f23d143e153c18d8a410c1b388c913ba17948194af383c24392345cd3d09b91a16575868b0d0a4e843c1847122022bcc567855312362bc29dfd04d1e954ef637686c50f0622d488053bba192460a9dccf5314794ede28684eb21414ed633c8772a76714bc2718aeaa7631bb43c1874d22014ebe03890e4a75b0aec0e580faa7573e3426e53a9a0b2137a52ec90513a629729d3cbef14214e9616980fa913f181c30685c0912f227c2ff8896a74701bc06453a185a64e7e3a68f86a73b228441187eca737145c814867909914e661508706a1471ba48514d318b421aec27387790a5e34b47438e8b209616e40b9878f144222dc3178cdf21323cac744843f057619241b38d30a72f0b2c3b64ef38f361a6477953958ee60bb48804aa18eea1df445a8aa0a71f3dbc3544fbb8f3a0cac7dd527f8d8a49fa0e4d38f0a5a138402d81c92722012c0998049000e010c34e80330966276c4ab89d120f2143c94181e102f205ec8a1859d27194a0e0849282a7271e6c8ab5391806601b451fc69d0966274483c84db0d7a410c33886b521d6276c4a48a3f025204ac411914323ba438a9c7c4e100b6072429684f11f531a7401984b313b6252c096832d02a206ac882834d13a241e47d4804900960784899859d0b624e3635e84d69f531a7401984b313b6252c096832d02a206ac882834d13a241e426c89350b3a3ea40359386a7171aec7a584db09ae012c9c4c59d270f078489953858b62450c89953838e9a4bc222bcac108ae0c7a9bec10303fe07445a4536f8b6201ac79c919f020a27440e590692266033415f8372a6c725244ed84b2a62f1b1498b535f916a1daa95dc79d06564aea99ec12f06a60c1a997c59d09ad072627881c88df3062437c531785760afc99753078b3a4d8a85bc823103512a63ce90b68393016c34e84e10a5a12a401b84b313a23e4483c8a3503924c1c2d8931721d6410c0999143228a4464362921f22c221cc41187c4a2331aec7a584db1f66446298bc69d006e12cc7c88a3513a220848d9879d025a0cb488291d906121f0c1a6882310e6206c4d788a1116a10b435d86e70e8d4c1e0e484e100b61a7401b84b3239a28544e89079095214b4025902d09b2401c33786bb0b3a3ea4821921f260721cc921c77d1e49487e45a8fb722c50726270805b0d3a00dc25989d120f2276c254852d0392012481684d9200e19c42ce921f128643ac8218133228645848a2882321c5250e0968942a43f1a7401b84b313b604ac4a1c06f12910726270805b0d3a00dc25989d120f212a429681c90b623ecc90f90eb208604cc8a1914512864464803521f9f66138402d869d006e12cc4ed894b13a220843ce812d065a44141848151069a0e5c0d3872d226605fc071847e8393138402d869d006e12cc4ed894b13a241e4254852d009640b426c90070ce21aec2ce86ed1f5243ac82192430e5a4be40e4801700c626f427a41c980e2138402d869d006e12cc4cb89eb095214b4058921f021e0394856864d09ea22d40e452f98256069c99481b8a4871a7401b84b31f2228d419890e30f86208c43a92429f5304ac34e80370966276c4a5832d1f52441297ac66f23a14b8e7f18fd505254b3e36288c913ba17ac3d652bb90ea1ef28aec9ab219243028a5c6bb0dce420a4cfc04900de267a841d05909b53cfe36287a91182458a4cfc29d133d292e33a89aa940f04bc02583f9061112a602d869d09c21af43cd8a07006e12cc4ec89930dd2138402d852d006e1af434e902d00860024024804b21221674099908321d63cfc3cd84b313b2264c3728f91146a1cb4254806309ea1b7c394887122963d3a254c72d0266016c87580530952292c2908598a1071a7401b84b313b6252c1988151035a4c027edd1b323213bce4ef8ab18dd24022548c8a91449294e02485a71fb529460e88fe294973c6c910810f09e929062f1817a944b0d543fb4a0780b61e6c35e869d09c214b41969105006e438c3f2909093331cac393829d10e20f7a02dc4e10a5a266402d84a321d61e9c02488ad00d628943628a07094a1ab487a915901761b94151803114823bcc0999143064640cc1c8859d05323de426c4a4180b6266451286c5140e43d437a87a7094620e4890853c947f41e426c859d126a))))) (q (q (q (ReplayFast.packedGroup 6 0x48e222ac8a3119e07cc7d9879f025a3d4c35388910d7a1fd45218a3d29b6400c340868902f644cc4c080212a5a0d3407f85f9060e113c22a81c3064a103a4bdc1f31f664e3c03890e509c614bc08091e91f3a135a467c18504c625ec91f47a38dd61e7c7a986bd0fea228c018806d29ea3ecc0f985af2a1a1fb43fb8823069a54a4a9587a3119e05e409881ab0b1a162c0e184e3193d536e0d580312192254c33a94db2a4d54ae2d786a72a5605e2a94c1ab00621e7c09686a711221a0c3ed832502a2259c4b68ff917de254ca6d9528aa1b06ac018879f0d4e224435e8a43147a43244a986752006536ca94950d0d12549aa86c8a3006253d42d78fb30f3e04b4353952d02f20d34a868306aa5b1a9ca95c027005204c49228692aa5300c434095278e5e142c9414f538d7a228c412879b1ea6549c52187ed0b3a169c9b555278dd61e6c35e86750d3a4e3c018806d173e5496095946d809625027a9c79b0d7a3d4ca365523869a545e0f99132aa17138c8714f53865a04b43cd86bd148a28f48968f530d3a4e3c01881ab02a11fd6451859f0c9620a40c7950b0bb227d451d93fb0fea1e64a8b55218736547e19d831caa17542c84f551d8dd6317439f551b904a1e6c34c87ed0cea290aa8cc69b0b19545e3cf833b069a0e6c18e551595820c74010845d01fd513e099944eaa1b0c94a86551380e242b48725511822a4852a87c7750e5154362f287daaa1729144a385d8aa13219493d53a583ce4e929a9c69b142228547fc91cd26a52b3e30e889a893b127413d849e959b2b345679158a4a73d2c92989de9e631b9c34d850d0ef23cc41ea8708aa0f0a742859220aa0b1bb43c19100aa071af43f953bba77626aaa80c9ab1f1652daa7fc4df1f1a1fb2a7eca230eea24227c7cf8f09bd518e3cf812f0096169ca31830aa9f7079c07d54e58f3e5392a7cd0cd0fed53de097804b29523d8aa7ac12f0096098c4a48a469e43138c2978f208cc318cc33054f390b60e1c0bc54f18f1a1ca29fdc82927f54de67f782cf26f153be03782c30e82411c069509b89c6193484d54ed861643343f754eb825e011c4a454e993be539e4cb84aea9cb1fdca6fca43147a3e2c80194dea3131b141b99188a9c743247c884af0966142c7b3872ea9c32bac5749158a3bf3ecc1b991dea9bf0c2c00484dca9bb103c20a83911ecd536641186eb0f3e01b43f98a43147a43244a98675200634bc18581f307225364207840d034e536e14e92b901120aeca3754d9890e120c42d54d793ea1772a6ad06f2989534e1c8840ea9a322e479154cf808e04bca5886f909095336241838708cd532e4d987bca99321cc8808ee31182531e3138894a83f2194a0f54c58092139c29884d8a98722c430b50558d3221cc82a54b1825e52c282ac82b20a953062898033096952fe1a694bd839605aaa5dc0490a6a137aa5cc06b126951fe34c947f14291e4e288877910e61e3c77187931d6152de2718f4ca96b26cc3df536f8092138c298936ea96752ac7bb9216a963074c1a7816aa1af435c22354af8b5216b430b54ad83e603faa55c04b0b421372a54c00d1359529e49a894ca94b400c51e8fd0a9471a74a2c54a189ce34b2a4fc50b293b21c43975435a86a25e2a4dc87f26654a56185830707224a528fbc69910e61df441587bb146a285c8fb54998dd61d045588a1ea92f49bc264549583be069295fd2bf0f814cce1cf9332a92700cc49e549185a603faa47c5a70df54ed633b93b4a8fb1ba434c806d054614443868709052e51f44398775057652363a6876ea91701c4a44cfb303e64392a43d1b70e0951ee243947aa90b16c40bf54838b5a190aa40c1cb226551fe51984a8a8fb1ba435d8779134a2844384547b9f6e24b2a3cd0ad048947de38291f70e0d51de003914aa8eb1dd449554738c8a175aa38c2bb1f6603e2a37c10101f551b63f782630fda0d340f9946b8b3a44ca7ecc69d06561e743e18a2f146a20847c88fd90965479e8f389eca8d32744a33c0010961519635e804b1ec6169ca31c9ab1f1613727e9c34f1fa54c662ce9318a8c30aec2214f57904a3d5aa2fc9e712c60332a2ec3731f6607cc015818300ee16d430b51f19f66191c4c0817b03c207d4333861715de47c2a2dc2f5024d516627284b2a66f167499b54578d761bac9f58d2ea7e34fc44ce54478d7222a4160909f288e0a5aa2ac6eb0d4e22a4160829b133a274c3fa87f1110e208c3ed5453811a51467fd8296a89f0d94191544d8d7222a479b9447213d4ff6413879b15820c8c192834d0f824ff47e843b988920ee4225544b90461fc252ec7750f06209443a88a508e629743f854498f5e197aa23c9a3148d51163b9939505a94fb67fc8a3b0fe61fc433988a1115222949f6829aa88743ac8a18809100e200c2d08aed1d3247248ac54418d3220ac43987baa87f1a6443987770e0d50f62728f48a877167c7e85439872250de03690bca86b440c064543394863e4425a5431809e019aa17c46f03960922a16d1010eda228415d844aa04340848c851578a5e455aa15c3e520f950a620a846f0881509e0e78479089150960e784790889508e35388352843221c62a54198d8a5062a0fc623113950762858090a8373edc7c1893ea8331bb47ad541793a212ca79cc0330a1e3d7479c541590f2428aa09c6c51192) (q (ReplayFast.packedGroup 6 0x21ccaa3c6990e0954c633b86790d4a1e5c3b6552f88da4a2419188cd0f62185a345c4e30d1612b2a37c1bd006206aca98946f1f660dcc0f9907b0dd20a8c036952f020203eca9590e505760b4c010829723be26744d08ff90b6247344aa8a11287a0244a1f86ad0a161322a97c06d03e60dcc7d98089129a4b447fc8989052e0a6415d839101fe118c010846f23be08bc32585b0a8df54c40d581bd0256012c0c2946f03963d4e025812b00621ba4151806d268600344b68979134205240b08299064a0d341c882ff1ea551be0de80312a8a51bca97554585760b4c3739543854601b400689a1052d54be018952f0379550601884c90a16023ca9fc14b2a6f25ac4a85531835600c40de86bd2a6e54c40f986e9054601b407d8101011225344a889551ff225ac14c83912a7e513c3cc87a70d32264aa9fc1ab006204b43cf89930d321a6c2c6818f029554f615186e90a221df43848c712a771a54a4b5531837a1af4a9b804b0b4e54c407d89712a734d0c4bc553785760b4c4518777054654d6036951caa6354c40de553392d2052aa98c031035604ac02581012a5f0a8c9c5c06d126a2534044524f8efa169c45186e70a5e1cf422dd01f0df506f622d81e7037a01c43968455837242b4a9580b0837b116c0f3848508aa504c789924f1f660dcca96938b2a564394010807900ee477c2da85b30c2e06f412590850a5e139c7868e78a7170404297877b0c8e139c2ba89e920f24e2aa96c3730b624ada927c06d0062116c0f3848508aa504c37586bb0256012c0068a27249e0d9c1cd846708c6228415d852f0e8d493e018806d268626ac22d81e7090a1154a0986eb249d54ae007801121c9493e095804b139e277c0068a270d7614bc3bd86fb231e1d0439e85a109c60aec4508f89069a22f640c858c88b71154a0986eb0d76116c7d981f32a4e22f49c7807109c603fc872852f0ef60aec08091e9249e1d02a93c39b2086513a45ec06d035600c422a845b06e607cc83d8fb3025a052c4b68953117a4394008909b80623c3494148bd80da00c40d58455025a116c1b981f320f6052c4b689530202022c7d99413117a03fc0088f0c917b01b437582bb058e22f283dc18f0b6244ca45ec0310d7614bc3bd81270e8201845138f0d12aa4a0a22dc4552826012ca86938f00e21cb484d907b2442003c01c803d21ca03e416382cd08b61184a9388bcaa53410c19155278b3a168440d884310820a1a83dc6bb020214bc3bd864d09c641ec2ba48bda826012ca86909b006e1cb403881850256549c91080b7001e069c872814b117a25c284dc50b2135549e35d81010a5e1dec32684e30df63e742ba550d830a04ac01881ab268625b40a554f586ce3eb61cd8f53a0860c7222ac6bd08aa0b4c7a9848503ce4e9408090ad022e04540368f6b1f6603fc010801129b63eb494ac39b06ca118a7d6c79f025a12147d688a12a2a1e7c0968f0d0062290c51e8953200653d404681a7053a543494a4fad8f3e1bb43b984691f1219dc36386c107220d341ae8287242a0c2c12e9003068228f47d64f6b80da00c4095804b0b4e4d0c49e89cf1356290c4a889df0df613742a2808b011a069c14e8f6b073611a420588a108ba0cea7b5c79f06a64a527a9c45505a61af47a98fb303e603fc07d80690042004403881011ed6536e2ce817a9ed706aca7a894d1476536c1cd8365289e11b43cc87a711423daaa6dc1ab29ea253451d812d0f3e536c45095158fee54361a68178a9eb00c40458f0d9e1a4a42a6dc1ab00621bb43b9876f0cee1dd4326929101162534968893513d615dc2668572a523142c28784c89ea71af402585a71ea625c4a6d89789ea71af422a82d31ea60e6c2d38185009604ac07d810125222284a7a89791486059c22e834d06761e9c18e54f58096536e7c584dd2686512e271938ea68700c40369524a5230614025812b08d211b4237834d0c9a059c4bc90af1f16261c26e822f09c606ac9c74f538b4e06140258353247e25e44ba8f8b2006137440c87f589ce117e271858c88ab11541cd86eb173e228c35e85a71ea6117444886a706761e9c18e8c55069a512a22ec8250f361fb222ac45503ce228c35e812d0fea3ecca8986eb006201b422f859d256e05ec010852f12f603fc510845d127a1344748445f8d7a228c22a848503ce1fd47d9951300da00c4375845f0d4e22443cf812d26861fdc9fd834d256e05e42d780210262491407f90e50ef625ec15d81012a3a2884513829d21b228244aa8faf25221cba9a1c6eb1ea7290c501897b8a5e4c3a3fac79f0096169c1a9852f1f1d117e3cf845511461af4412832d08be1fd43f687ef0b3a0d3495b47f58dd604b40f38485148628f4501867520063f0c40c834d08c60aec3bd873e88bf1e7c13190cd2679115645186bd0fea3d4c44886a708aa43ac1cd833b0f4e0c6c560831d0fb606142d3801b0bca30f422f951488ab228c4678fb303e61bac22a938f00e24394271852f020247a43d1d24f261d115645188cf0f46167437581f31f661e7c0968f530d4e224435e87f5006201b40d5845512f61a24a6d89ab2a2e0d34185830707220c942c5817b1302070c010840f089e03fa4bdc79f025a51ac1a687ef10461f6c19282b3060d1e8e35e88a3119e25ec0f9879f0dd601b43d1845526861fda64fc7750a16) (ReplayFast.packedGroup 6 0x3ec15d85f68683075401f81d900e204041a08fb303e603fc15d82d31e561aec3bc852f144e49344e486ad09921634273900e93931a64a4c87990f3a55a21a0c1d5021e044c01f939b03b201c40de84871e260b4c3a6876f0eea1e1c9da84c90152029c4e48621082a10441cd839f073a43bc30181f901fe3e2402a8383050e0dec1a086c51fde165434485ad243d272601f86e910fe27240fc81f121dd272643f888910e2121c234839d13913c4e0c281d5022600fc9cd81d9037a121c3bc852f2532557c0fc81f11e2600fc26490ef0152029c1cf8410aabf06f40ea81d9253217dc15d852f0ef20614089803f27361ba403880ff00364c5478995750d76012c0c28101007e121c26490ef0152029c28f88bf082a10442738f89064a0e6c2c6834d0f3a1a6400291348bef116c2fb94058b42163294cc1d50a5e07643bc8185022600fc9cd81bd10fe4a640fc81f11e2643ba94cc1bd03aa076444485f7057621fc438852f0ef20614089803f27361ba403880ff00364c544e48f138d4a1e4461849c98d3200fc24384c921de142c45f87051f1211a4508834d0736260e41088188bef1a6429787790d76116ca4c859d0b42169c3ce894e88ab1a0c340949a83b30754038872d03b2079c22a41d9837a4e840ea938f090e138c2978e4703b207cc66f820f183507660c28c1a83ab3c4c94c81d503ce01b415186e903b24e9407d82bb04cf317479541d9854601b4289803102020234a02955883ab4a640f38f13006206f424393a100da14bc27186bb19be391c8c782671392260c0ea85f703b151f6046808b053a069c7d753f3a8a2024294ccf132532144c34d81ab006201b415193f2a53354340f992991ffe54ac1638061024d4a6678981bd274254340f9806d090e042429784e30a1e426c66f8e4725a2085494c532982564ca29a6c50f25053c4e018955f1f6607cc78982a30dd24d342808fff2a560aec0809560a69b1a5433c867b0d5a55a43ce934d0d761af41698feea69b1ba45f78a0914222674a3e52639ff60222789d55f00da07cc0de93a11e9e417437586bb2ae23c4c0098fff2a560aec931852f269a1674261878b09021c9c14e8681052e1b8c4ce884f2096536627384d69e27557c0de95712ad641749d081f31f66129401884871e1a1324310851529b255cc8728021269a15e4abb956d1e2616dc7c1824caaef194c12654d9a0ba132428a8621037a4e84aaf95710d7607cc7d984a5090e03fc010934d252a55d409694d8aaeb121c459839f08d14d360f9934ca9b307cc7d980ff00460084ab58f4f274200c4243859d0af2185ca2e8653117e16bc4968f890b2a21143e9834d29b155ce080956b0dd63d3c0368fb30576035ca29829d2ae61dd4394868d0dde00ac09a86170ca622fc49755738a5e1aec3a08a27249a25542b9808b0c8a069c8d85571a74201b40f9956faade00ec7ff952b058e049aab7c6bb213614bc4a690792ade002409684df0b3a4daaab7d09b12a225ac0d580311ed605440c7858d065a2e7a931c01303e63ecc08a926302f155b682e84c90c42145430b556b83e604c403b839d036a0692ab4c39b289d557e01881bd0256557c9d0804b0a225594ab3c10102124e92ab2c06d054624d4ab1c94d0119558628894528a0300c426486210a02439403c85288a03142c151810128a614a415d850101fd557e0958031037a01b40259343129226ac4f3955d8d76012c29784db0df6139c2ce85a70b1a253c69a834d1031556e7fc829aa8a701b4a29555787360e7409d5531806254fc045524faa563ffc08082bb28a202227b5c1ab006254fc84d48cf92d6052a0dec1bd119e079c7b58fb32a2654c43bb946f249d54c60f39513006201b415182d3274a3ffc07f810100f21444a9e9093a1260232927c1bd119e079c7b58fb3249e544a7b5c8cf03ce12147b5951b837251e27b5c1bd0efa3daca37d559239a28546384f6b919e079c0de804b025600c4aa28fff01f6045c0808485249e54c426486210a521bd47f786bd1ed5493e3be852f0f1e1e4c745910f89ce16327ffc00f002203fa467c1bd28de01c44678fb303e6439407f877d0c9a040415d82d31e5614bc3c78a21144e3b647458b071466493427384e30ae6047c01f850b0266132432d8f550bde163434a86770cf647644129162919f06f4a3786e900e204ac0258185119e546c92788c91fde1dbc33c86f50de61dd4aab80fb01f2072c0fc81f1001e43bc01b869b221e25c40b0859d069a3ffa887c97912ea285c4b492f9016602c4285910ea1df132431086170b0615e42d090eeaaaf3fbc34488c90ede0614025812b02261e5c36e89dd103e46b42ce816712f225d48578f91200627d440c95572ab3138c25655578b1a139c8a8524f830a493c0de552986ce0e6ca94524f8eee493aaaac325029d546ea8d81bcaaa700dc1b655518576116e35d852f08b63caaa8dc2d30eee0614927c52f0f1e30c2467c04b037a1ba42d388cf12e225e402585a70d7a3e2c26e86fb0d161514aa548cf8b4e1af40c2946f00e206f4374924f01f64394169801b1146233ca8d954f8736553619d952f8f4e2b02927c5a70d7a012c0958071037a044c92782d301fe003c00d93150d164e6ca9884c90a161474aa58979247e059c1cd834d2a5d552e3be8f8b142e1374273858d2a93))) (q (q (ReplayFast.packedGroup 6 0x1e4c252812d139245642c68015031e01b47b549c9825a2cf49c78109035600c482e8793037a1e7c1a889c9243a0a74036839901124dd418549c98d7a4e3c45281ab006216340c7859f13912cf69c78109035641743c986ed094a06f487891d321d65064036813320b64c647a78783243a1c9c154851b0a2a4f6c0f681f503863e1c01d812716722cf42a78b349f0f1294076858329863e1a9edc6ed20ba1e0c39385150a3604cc8758fb3271e1294935802b00ee4f6c0bd54fd8d824f229edc5830b5e3d542f28617116224a298cc79b271e04240d5803120ba11e43268825114a426c0e5822b131a263c4a98a6129f9426e35e8fb3271e49ac84d894d147649de0bd931902f149ae01d952b1ffe0bac093505b835600c40c7859f27b6416c004953313ed474e0de879321e24e3c08481ab006204b43ce832d226a4ef423c864d23a616c493581cb0456261c410926d87320c22935cfb3037a04b40368399061226ac4a992772135474e273882b23a544d69c781ab00625582878d05d271e12940258a0f28322966a9c883c941f0d3c8ad8815a00a20623c9c79314b220548b28a0f1f660784a8981bd0b1a14bc2738cdf24da125c723842b084649aa40ac793141e078452c86bb037a14bc40a85b12266506c1a691432ae243c440c48158a5e3ecc0f09513037a139c66f88152286410c0998323063e38041f184231c8d205601881bd0f3a0cb493684971c8e10ac2118e911c0244d440188151d1a1734743526d914e1dec93653578dba1e528b2c7a122860752630c8af116e185a467c8cf045e08a40809164919f233c4c54a0fa6ae283c52c8793037a14bcabc9143208604cc19190eb063e047c1f683eb054606ac63055798a5e1a6437386bb0f3a25fc50491111442206484c843b1e55283e50793578b1a4b860c7852f09ce306a8e5c12d0f3a0cb4852c39923960542507d38f035629643c98fb30d7606f42979357141e16c4940938f00620cb40968151214a259a507c52f26ae06ac01886bb1142229c970859d141d4d5e0d584e70c92325c74486190b2a183c0e152e1835600c497085b1141f3edc40d834d141d4b860c784e70c92175c83084d69fb71e6c34c86e711521aec2979357213129660de86bb0a5e29648108a2120963f6a810c52f23213f6e7ed858c94b31e4c52c81e11f6606f4abc90210b3a167ca6d8f83026624fc41192e0a04306f43c98fb314b20784297879b11521aecabd813302f20d3481087f6aaf71e6c1a894f9103155e6297879b11521aecab8882514424b844e9813329b61fb2ab0c35106d953667fd809094b306f445486bb0a5e296484c8a2120963f6c2c6869927253f6e2cf94d894b314bc0de88a90f264e3c0d595610d7614bc52c905d271e16343cd8fdb0992004c01d80411e9e14bc16086eb00da46448ab8a1f1f9234bc14d92b907221204397878d0f161a2446d83229fb700c42858fdb129a01b49414a5991521dec23c864d2ae246cc52c8909104a1632ab0c59f09ce19247488e87192e3a2431c913aaa0f4d0c4b64793aaf216842ce95612af6506c0de86bb00965584abc85a10a5e55ecabe86e7114e426450f8a130b1a1e4c8be943f007e42b4a83557d82564e3c018957d1e9e3edc24b8f832b0624b2abec0310256229cac0557b8a5e55e42d0859d2ac2012c35d81bd2af655f433b867b0d5a55deabb8fb723aa458c8ad88a112f2280c84c55778ef2229c23c864d2aee21cc52f8906aafb06f435d804b2ac255e42ce85a10a5e55ec0c2812b293255f47db95872132288450f903712d63f248ad834d069e206c82188af116e562401f939b0b06162430b90412b170e841915589806206aca1c8149064a0c72ac3c04b1142206c1a6915b12f2280cac2c2c11e5555f63bc88a70f1e19347728eb11db218cc30d8662aaf706140e7812b271e00c40d581092af63edcabe834d1036560e450958180da3cbcabfc949145155f60c281cf22cd55eeab88479144e263c1125579aac203f40de55778eee229c3738a0305821cfa07ec04b02561aec29786fb13ce412c4be8a21092655dcab580fd08b555de29786bb2ae23d3c24b8f2f114255cc7db95759f0624b2249c12b092555ce809843d1e6955c64538f2eaac306f445485a72ac255ae35d852f0df6407c84c5561837a22a435d905d0a5e0d542d3804b0df63e3c4f38f8b0f321e6c3cf897d1486224419d9013219e1f6aaafc34d06a20752a4cc50b0a2200fc26454898576072c07f493785821bac49b50ef80e2047c0b790e4939304b43cf8351029617de3fb83419476259a0ecc2a328a50756099833b063d06f60ea81d9037a079c856951301f64e947d982bb201e17da0dec1d903aa01c41a081bd1f6607cc07f82bb201e0b4a0dec34103b206f40c289c921de0b4ca4480faa1df06f40ec8341030a43bca44c1cb1e264a664bc91fb9f225562877c1bd03b20d044e480fb0576403eaac91fb1e5527260258185025600dc08084e32ab214344e889db132e41e4857894b13d63c4c22a82d30e9a1dbc3ba85770416052a22ac6bb0a5e136a1a0c1d500e20d04a44834103aa00fc9cd81bd13920b4c3a680fb276a07e40f890ef0de611543b949c9830a0d040de85f703962724789c04b02563cd40b181610b3a169c1a68d34939325e44ba8f8b200655722fbc1d9037a) (ReplayFast.packedGroup 6 0x784a79831f243a21249ed92152793045403352a7a6860d545f6c979202510b63c9808101ba06f45f68f63054610b4884cfb3026607848a18178885b1a64374806d006204ac0259343126a24f44bc8a11133a0a6414b8433085a3cd40b5859d283621cc3be87069ec7129482e941897db020403680dd037a1af43cd8bed1f6604cc0f094db1ec60a8c3748699201643f45048a3d133a0a5c21a842d0fed3d8e06e81e1010204cc7d986bd0f2612940de905d1ec605ec0bc85ab0b5e0d641b4910927b61b04953884f2791442682e808102663ecc87584a500561324884807900ee18841d18616a7b700ec0208fff0596236a953c6ed21d61b043c0869328924402884d05d0f261bb406e81e1010204cc7d990eb094a00ac264807900ee188430b88850f5e21bc88486c10e9e1d8c394951101f53d8e82e86ed0266536c2738f631e9e1e0c393851b02662a8c0bd4f63914a3f3484f8a3b13e92fb63cd806d006204ac025934306aa169c4a48a431eae1fcc7e887f713ce125c4118f831142137437d892d0a8a1544ab28f4e810303743c981bd07320204038938f007e06e485680b30162142c14e8bed0b1a139c878804b069e404c2d0897912ea3e2c80184dd0ce23d8a878cfb303c2544a5f6c6e9025a1e741968699061226ac8648a170cea0a5438687090d7a0aec4398775116a1dba040c1bd0f260e6406e8031010243c40368bed1f6607848f882a30dd20a644d08ff912aa284428892a71ffa023424b81a723dd4a9e03680310a220234080952b21ca01e4a9e51f18b1a1b1435684a50dda45649de84ab09ce0054323858f09922bbc2c38515210a18bc8f84bed869e4d0c4bc8beca1e302040de8793073204b406e86bd0f3e0d449b89003147a3824448858d20a3167c3f987f7104620a445084971ed71e0c4954beda0261632040c1bd0f260e6409680dd0f3a0cb418489ab219227247b5806d217a020226ac6e905310206362879d025a0cb418489ad225a1bb482e93bd010e02045f64087a0ba07847d984a50b6244cc0bd89810026009c09a86930f521ff4ab68651127d0206018879d025a0cb418489ab00da25044108a2f135a251c86484e70c8e20ac8ec87bf0baa448c43884d50102021c9534f6b81ba06f43c989c903c21e741cc812d065a0c248018a3d1356254c01886bd06a250ec7ab84971f0609240d390f11ea71bb482e8f4f0f064874393829d0a163d7a5f6c03102a127263ce8399025a0cb4184881da68626aa06ec1bd1ed6037440e94c3039e0614828858c903b03747b589c9037a20747a99164903b3dac03689c9054606ac01880dd06761e9c35681bd14b204cc560831f07220e84a1c8ffd1342142c4aa84c90112163c2c681010386063c2cf952b02ea2f5a06ecf6b037a1e4c4e486e90d324f6ca61953320861b140c281cf009604ac01f939b2a72162406e83a3074252bc90f864d10e6558444a8161069a40cc463866303fa33f206ed3db1ed6530c0de81cf2a72162440e81a70f26272437486992a66410c3628185009604ac01f939b094a2fb44bc8975219225a4ab088b5243e3edc2d691752036410406e501b8de621fc43740dd916a410c03890eb00562b040278325029e406c058811301ba3ccc3c3876ea03722d4362829d246e1e1c80d5561a15e261c4bc8a170d321df423c864d10e61c1c382822d053a460628591f897db410c3628185039e04ac0b08493069a16748198323118e2304820481d9ed64f6ca6181bd039e54e43c989c90dd21a64a9990430d8a0614025812b007e4e6c0388bed103a487c2ce85ad02c625e44ba90c912d24ca48c088d307460e84a5781bf229d46060c29329029a000c192829b15820aec00d813703fa03fa40ec185039e04ac3be84790c9a21cc8c08987131e42bc53081610926242c1a6859d10392fb682186c5298606140e7812b072255844b4957b116a487c2ce85ad02c642bc4c38bed15820c947dc4bed830a073c038801b026e07f48728101044a107c5f6557b839e1df423c864d10e646044c3898f215e29840b08431120d55863628185039e04ac4ba898902c2124c20c859d0452193490f5539830a414632484e70b42414479a55338d7a1e6c41e897d12fd530e8758133023d4f6e4e4869926e93d4e0d581cf030a3d4a87ec6e900da43f44bf5375854606ac01881bd1f0e144408492d112aa262450c86e91ffa514c384841b086608ac2a98565192e391c1fe8d3e9ed71e4c0de812d07323dac2c7858d031e1924273937527b6530c3338c1ea98719247f085b50406307a9edc04b039e0d3c2d0905102c14dd609693710b3e26b44a385d6a6e31e7c1a8830aa1e304b40de83511c113dae0de8a0f065a1e74096879307320c244d6912d1356254c86489c91ed61b147c3803f273643c433d91d3116a4ed437482bb0536000c91a93198b62487a91ac18f029d474e34c887322f543c601f86c5065a1e740968309104228bc34c84c90c4245ec8ec8873104622d482d85950b62487c79f8691023e04c430b864f127d416e2bc9234941f012c5074f8783560a8c28893709ed71e744e48699037a1af41a8881913561ba433a4b3d8a22023a4e4d38f035600c482e8793094a2cf444889c928320cec35e8c550b1a208c0c7859f0c92139c2ec89f513ee41e44b484dd0012052a4e4cb3d271e)) (q (ReplayFast.packedGroup 6 0x4cc0f094da9d0f3a647438aed1d261a4c2a9874f1d293c960de847902aa327c3d386a70676224462a8823114a134c37690eb0102138c3268f11109a17bc7508af11c921a4c250874f05521ca2788c08109c605543d381bd114a167c9538fcd2abe27d451d87f0993f1af40408037037a1a7464f8e012a96290a700c79b114a3d5c22e834d06aa4e2264fc1bd09a61bb435e8155010211e4412879b0d3a229401b84e30c9a12cc87189d1132e0c948578a3b14b620f47ab845d12123ecc099834d0b3a1dd418f81830d061ebc0fa865f2201134e0aa86bd010200dc0de84d31e9e235c3d3833b0d4e315442384e50b3e4a9c099955f158250341c884dd000e515246bc69d11a31e6c8ab44d3837a22a404084cd09a51cfe1c8945489a7138c2978e90899b235c30388d086031a0433b850b0a1e3c420aac081037a55ec82887a102aa1a6c266873f07321b141808889106a3f8445a9175069a134c8788497193e55d2269c59d025a138caac89d1132e20844fb830b0ce21a2c02591510b610c060aa84cd0dd206f41cc807101024144abd8301037242b4878834f09a5327e01b84e521b6404a269c69b0f4204b4aac850d0efa27448e690af10422854809830524861c2441c832510e20a743ed80ad01610c06266873f02aa1ba482881bd00e20204abd847909c65564286877d0c9a265c4f5828f0aee04044cd9559239a28544cb89f713a24c7c410850d07321a6c3d0812d1e4a1c24438829d060220e49b28441088a0c1415d88a1064a4ed43ed430189c60c042699150860700e4a184301933604b401b84e5031e45ac2598fb313a2276c07c931f17de252c15d814b029e069c1928303060250a219fc33f088d266e0e581cf1f664392266c15520a255ec0968081037a1cfc1cc899b099a222441a8fe1116a125c2f0892c899b0a8c289869b00da1ba414c899d1ff24734a498a111e9250f40258c710e1a133426888390b6223c4769499b8546144c01b81ab1ff91cfe0aa8081037a0b04807433fa1aa1cfa0f2c34d069e4aa20aad0512af602040de86a711220794038872d02aa1bb49de87290f0a138c10481b9215a02c400a801722b1082644886a70f4211e456684a1071a0cfc3ed415583ca1cb4038957b11221a9c82887a1010206f410481b9215a43c4058834f001e03e41cc84e30a5e38a4700825f06ee05541c387da841306f40f282c10e5a55ec828808107321bac4cd808109c614bc7148d8d07da0f8c64b8e47043608245cb80e119bd266e35d88910d4e1e8401b87db104620e441a84e5031e192c45385df13ea27ec8d98f910e7e327c25741e5aaf622443539051025a020401b81bd073201b44cd84ab28ca0794a44958929ee50247d981e1135603fc271850f21923e4415d84b10cd60a6aac4d57b20a2266ca448081006e04b43538891037a0e64a3281e500da19b4339958913a25002ac4cff9126a0a6c021804b0576561e0f080fea913008c0129158a8130e64096803729ee0c2c7d99408a8cb1bb444886a70f4204b44b3896d1042561c41c93650fb60c94182499b80da06f41cc80811a5e267486c91cd133641ce336940093374144abd88910d4e1e840968081006e0c2419287db107213944cd41e58f4206ac0a5818f10720792828c12d010206f435e90510d36292e3cf83990dd2292c9b85051a0a21e7cabd8081037a1a9c83990f109c65192839c72d00e20d44096839926e226ac4d69003140640044df883d1f66408490e8479114a110ca448444a0a306f41a8879f025a38240de80812af6562444886a706a21e7c35e812d006e0e6403693711356400c8648941147a34bc376905120e61344a715589825a0e6403693711356254c9a6c0372699561e01b84e529c5560e51e90032b030e649b8557b837a020434e879d065a55eaabed1fb135555ee096926d006e26acaa5cf910a03138c259442d89c6441206ec4e3069a4412040c1bd01ba02042168071271e00fc0dc90ad29861ba405980b10096142c14e85010d5a0cec2c685a1030e139c9539511111220d462a551189ce1df432385d713f6285caa593db8cd21c22953c6bd06aa52ac8bfd06f2025140606e842d037200fc03890ad01620a74059850b01024e3c37494c3254e140424b87939f06093a280c0dd010210b49c794c30f261ba403881b9007e42b4059850b01620a7428092a70d320a9c28e939b094a21cc3868a111ff245fc0f481dd27b6160c30b53db8d8a1bcc4608f5b08b244028bfc0dd010210b49c794c30dd201c40dc803f215a02cc28580b1053a1404821951301f6006c8bf8ac107ee0912953c699009606e42d0818709ce4a9c24b947903963cd44bc90af1f16285c4fa84d90e12154c2eb52a78d3221cc323882b0e1a17544a38a188a031a6402586e90d7a1e6c2d3900b134a277c50884df09ba153c384442d8f26020487584a5037a00c4036842d0a0245948ac812b00964d0c15186e9127a25e44ce8299052e10cc424cf350b191406040842d06761e9c06e81bd10924a9c7d9813303c2557ca6d8ac1287226744e9850128361632280c081085a0cec3d381bd0f264a9c099831f01ba07847d988490dd21ab4444850118aa21149ed541b914a20a43f852a7a54e1632424c081085a0cec3d386ad0f2603740de86ed112243d462a86c70d8216349538fb30266) (ReplayFast.packedGroup 6 0x7849ff896712da3fe44a9829301220aec7ff8f0ca7ff134c0408331271e06c4a1881e11f6601b4376829f072a00c482e8151025204b40bd81791ec616741a686bd27fe29744a689b1283a2662a18c03102564d0ca14c96d02a1509e01889b5136e25ac4a9815100160222a12d40901024e3c0d880311eba134c1988f37133a26844b58955249e3e4c0f0540d87120d2aa04c081053e4e3a9e9c96702a13d7626981e727a600dc34e8f5d215a544c9d280430d7614bc9f0c4e320593d769e9869d006e020428781b1053e12d40368f5ca7a7134c0f3808106624e3c01881b1053e01b49e1941327424e943cd882510ea0404044895114661efa9e1c081271e0a7c0d88031249e25449cec96b21370544095909aa49f02040d8803100da1bac048924f1e194aa630f81c489a7134c9ce869d01020cc4aac850d212b0a849e146858d3a0f6c4da91cd1466528c3e187c50f321e6c41186c522864aa2269d39d0d3a00dc040909508e206b419884e30966276c4dd839507ae0f6c14e939d006e02040d683310d3a138c25989db1296054409690eb12ae002c9a689d120f2002422a812909a621c443a8fb50d0a3a1a26ac39500da13529cec081212a11c426981ad06624e7443c82a107c226c44db882112a63e1ca61812d1f754e76040909508e206b4198938f006204249c4c39500da0a7c983c08927de0f5a63ec47118fa323459c82f50712126284ac4d3010206b41989095006e1a7484d92f9aa9625b284dc151025204b456a509589a607cc97c82d301f604047d980ff00e2020484d86e90a22425284dc4d303e63ecc97c82d301fe0084034941327421e6c412909aa49f01b492752f989a61bac35d8081035a0cc497c88790d320a843bc87071422286c4d289bb0f321e741ef8391289d4be60f9938f00da55ba269c081066204ac0c284d32213138c8e344d3810206b419884d310f21a6498382a125f211c41f0910913694be604082a10dd20b4c97c93750e0d4be60d692f8a6eb1dd43be948ca60f020419884d30d3221e498342c7858e0ada983c6e7035a1de49cc92f9942a44264b58fb889a7061404081ad02564e3c018934312da0522146c3df22560c22104c03728b106f627294aa82ab16748ea408182aa134c8218081006e06f42718aed0412442419d91650256012c97c869b2ab2143437489d1239a42bc98f916b142a01a403681b9215a4dd414e828b051a11fc058930704aa54ac2ce81cb1fc2110422588e324854dd6384870d0efa2a8443888350fb54c1e23f80b104aa52f4a9552f98676410c44886a709561f6c18f9443107144261048155037a02042698aed0d8a138c82180370d3a12cc4e891cd1ff2285488486e9260622d4983859725f2167490f5307a08604cc8a190f128720c8a97cc497215e00dc095804b22d601b40dc90ad0b2e3e0c7db824b297e45d28eec34d02d545ae095804b126944260aa84d3041244240de808102aa134c57684e30d3a00dc25989d1041204ac025893500d201b40dc90ad0b871cb40588017015a5062104c4d3037a02040aa8aed0d8a138c82191dd22ca012c0e782090d3655648b589d1107242bc57a915b0b3a170a104c33b0d8a43ac8ac94230dda19341048af10cb64e528eec155037a02042698aed0d8a138c82180370d3a12cc4e88997239a42bc4fb8a1523ba1ba498188b525f216749f0921ea5f31b148a88af5263147760408155037a134c57684e30d3a00dc25989db12ae41444cb89f713a242bc36290eb277a1cb43268479260e167468e869d006e12cc4ed899112962744857812b0096073c0c292f922b6471c116834d020211fc8ee5307a086454457a91430b6245842f78e9295eb012c2494aed89c61aec29787df06764594025845513be412c4cb8a212ab255c4a1147df806e1a7481693072121134e0aa808109a61a6c35e955913a23fe44d287990f360cec3ef8e990d16012c09990f114b750e456047df94b61af404084d30d360554aac89d1134a1e6c444833b215e138c87581bd26ea20f40998aed0b3e1f7c4238af51d0e3152576c1550d7a0204269869b2ab227444d2879b06761e6485781bd107a04cc5608391063e3ecc9ba80711ff2143427186e921d61a2c003829b057603e407f817515da39ec0518052a2af211c49f4f25904624fa52dc4d30d7a055404081bd114a3c9474c84790d3655643be864d13a2265c4d28a5b0fbe2422792c0810d7a134c79295590efa1a2c8e6804b142a31c487850db914a20f44bc90372a4a2704a128291284d3c960de847902aa020435e84d3114a3c9419d87a70d36138caac850d26ea1df4345864d13a2265c038804300964c7c4f5813313c215dc15d810101f143561608d891cea0bb416b4f258d36327e3cd887327a5134e35e8155010200dc0de84d3193e3d3c79287a7067645243538c550a163ed441188470e5a13942cf92a700da12bc099955f13a22b041c893ec9e4b1e6c040869d09a6327c3c18f4f0d7a055401b84e30966274451d85971e4a125c7c18e9920fa4e744994f258102134c64f869d006e138c25989db12ae2744857815521d606f441e81331e4a4146036934c9e4b1cb490e8f118cfa3a1e0568052993f05547928e99193e1e9c353833b1122315441181bd114a134c37690eb0102138c78885e50bde3a1a74cc5a71f66)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec0348071020200c40d8829f011225344a88ff9239a27e41a094010cd6448c7fa83c787221e9ca2743418b1a0cfe2cf84e71f99028604f94130d7a0b4c9d080810096169c05084e309ba277c4f392d112fa26444b880fb02020b34856850f036243b2166c1ad030a26a2050c09f009604ac040938f006206c414f95672715027e19f8fb3119e01c404f90e503da43c404081ad079214bc2718c970c4a071204fc3c927660204467833f21e206b416680930202044c087834121d61e9c0998053014600f4050809f078e221c240878b11b60c7c297832518f90f1e0408471035a11421a0c2cd119e0cfc87883c901020e540d683290a5e138c7148c7d03320ea219fc2cd119e0f2401b808113120cfc23890ad188e0204239847108de04ac0498341034e0f1c3c9814e86830d041928f92867f233c040893b035a42b40d382cd058201c41e486eb072a0cfc00794550162277c14e8ffe867f0b3404083950dd6233c49d81ad215a0f2435d82c100e2024c87281cb067e221c29784e309a63a3c4ef83d51fff3f2414a4ffb93be3c8628594e692770f2416688cf127601c479081cb21ca03ec02a82d70a5e138c1748e469e430b3404083950dd6024c1e489890d760b0401b833f06820c946238f92867f229c3bd833e988f259c611d07909a526260408329242e26ac7c584d2927700dc08090ad030a073c112898b12d64ca2467c2cd079200dc040850f03621132269c6bb1e410d06443812b0d4e508c62a8823108e061c84a83410295114624e84d2889b3cdc036829f29b10b361668b9f059a07cc7d983c9006e02041cb845100e243c407f82bb119e259c0b4852f09c6337c714844d041e391a467c081072e1bac83c8ff90536153e003944288a30b340f9808124623fec92742cd87920204a0e845108de0b340d381ad03ce51e2166c3c90dd624eca0e80930f4e00dc16681e7215a544c07d801b28aa0aec35d852f20964bdc51087410ef63ffa166c45107921bac49d941d012604ac01b8081030a11eca18814b12ce41e48578ff928aa233c2a7808108f601c407f82cd05760f2c14a48cf810211ec0c283bb059a153e0e58f12859b024c443818500e203fc87282cd05d6043c7b6878b184630d42a78c4688a30f2449d941d0102233c0d68450919f024c3d381e7278642b407d95130722006c191852f09c6113c7234451a87a0c941e4812b006e06140a4896720f25154a1e832502560f2401b8185029225a44c4893b283a01c404988cf28ca072c11482250202159c2aa80f908a2391aa32c07121ca03fc0808113021e0b341178f6d0c8a1924326878b108a24cc22990e8919f04ac1e48037030a024c4678886a87b0f2449d941d00e2024c0409465035a50f2a32c07101261e9c0f393c3215a43941c8801b158150f6095818528621934a1e896712d241e44c4822f045204040e590e528ab010ca21c4e308a950f601b9328a86300dc3538887029631544b48823108e27dc27592c2919f1934467541d806e0204287940983620a7c648c06d012245ac4a6493b8dd60f2401b808106520e5c648894d12ce2744a0481e7249e01c485695132a5603ec02182bb0d7614bc27184db140e277c3368fc90962142c49d524f81020a7c9275409830a05a29e1c1e7215a03ec29784e31c5211347234c9181020ca4095907910420c243388f2089a71dec2698c90a55704cc3d38c55063e1b4c46d526b8b0e4aaa84ac8a91e8b0d542cf87f087930f24a048081271e06c401880931e6e01b44ce89a112d62554927808902123d1c0f043c9a81202049c781b1006201b41e493c303e6079c0958109030a0224a9b81488793024c040832506521e9c1e4836508af04cc18f43c9a81202049c781b10062024c353845703ce493c1e4895088af04ac049808106521e9c19281b102120614aa0801308ae49aa550c4c30055134e04087950506126c2978c8c879325ac7a34093812600dc1e4869901020cc428690950969024e2698093215a43c404083c910f21a64a0e803f072a0a841988aa11eca0f7c0d383d908de1e4c03880b30a1604ac8518a11142a3fe44b590d3029d1e4e0c38792954302041e4943105421a6443c8331136a26dc5198a170f861a64339879b1e8a1c1c5509498a863020426983c910f21a64049941d06621b9c3bc94310e0e284450d91b313761aec2978f2b213210a421a83d887c30f7c20d83e0a8630f24a12c2a10101507685681e7274a03ec373877905763cac1508a1f27ff284c383409387921a64040887909a600c40d88511054a024c9f8c3951ff94e764b581509fff3e0c7bf40938a22079c04989551432428a7d8c77926e9024e15281b10062024c04881010016001caa280fa9ebb252c51c4a05a73a26721e4c4d301020cc47ae8fff006e1a74502839509c612cc4e889db1f2241e4410931f12ae252c4dd8a351f6242b4878812b0096485c0a7815125f24ef47b283c922d54be635e8e9909b90f260d3804b00e20a741e483d5051602c43e1952b0ce2072c26e815d08813ec601b850f03620a7c7d84a059ffe3d7434e803709a6020419893f121e204ac97c8151140a3c9c4ce91cd0a0128160d384d321e242b434e829d016e142c0258a04a5f31a7401b92f8a7e3143c9f88f369fff4e3c0368081284a0a7c7ae8395036200c426983312862) (ReplayFast.packedGroup 6 0x4040408533008e3ffc7a3c06f0199099e604808105863fa47a3829d00061b9c1334f47810214cc0238fe900063d1c1618fff255a033408081b9181202dc2858ffa9fff30247f88a271e553fa604082c3181201bc7f44ffb9e56311c5108a1f20964364509917d2ab93fa60408047025655fc7954f479812020401881050a22076637382c303b13cc600689a09e2701bc2284c09981237be040806f006e020429986bb09c6463a698c06f245931f67a38c5f86620542604c081271e041403580310a66011c095922c979f04ac7f44b35864a0cb41cd840a93b30414035853308a30334117c93d12b902a6035829d01120b0c37594508103020411780a9036206b485693a5072a43c4025809f054201c40d380931936114434d955909c627448e690791ff2208450a8e79131603e497c800f0d8a02cc8c288b509fe497a228cc9b072a012c1508c08845f08bc04080a9013e3cc41e4c9d92ab108be11786bb010202a40d881ad215a43c404f80930b1a161c27392a718fa34c419494b2845f027c04080a9036206b485690f10126079c62f80fa81532cd41e480a921e20204038822f02e611c41ca8fb3013e0a84049955909c627444ed84511ff226444dd8e7913520f5c07c80ff0f4e04cc192810103960c7c112822b02ea063c3229156966b0f2405490f1010201c4117817308e20e547d9809f0542024ca618bcf135203e44d88ff91cf105ce7d982d3295902a659a80810126027c1e4822f054205cc0548395009604ac6f7955909c627444ed9079215e3fe4410894b1376262c3d392f90d8a38a441c8e7901f6072c7898473243e22d42ce8f21a3ba45d2789c3dd07ae21c443b8325116a4ed462a4e798576457a714c0370256061c0a54def8126027c64d8081045e0a840b98395009630262c68587030e139c2d092a70dd254447f085b92822302259ac0810126027c1178173072a073c2388185166a163401b955909c637bc4e884510f4e42bc57a883d0b3a2fc6362921e966b06143248f3520ee08a2054c101215a02a40c28471039e5564112899113b505ce040822f079201c404982d3166a4e9407c80fb030a072c0b9809f0d360b4c049808119364dd4aac89d1239a42bc50a918b1e252cd611782d30102027c15083c9012642b464d937501521a6caac91cd22dd02a60c286ad007e13242c680a909ce2fc2117c3c9166a43c40408e2908e23ecc038809f012608bc07c82bb1e42530c1508329135216344da818f12d60532117c093013e326c1e48b3521e202047148471020208bc29784e3192e029c73c4f21a01e027a117d4c3065216340c78649029a172c1174e2987922cd48788fb3013e01c4049808103e60a8487280ff0576403c5e7c6ad007e13242c680a9014e063c5e746af8f4e3db418f8417050e1abc12e4def82560ca4988898a9a57556469e84d299371434356949882e7163c0b98193038931f6038809f012603e462fc2bb188f403ca02845a98470a8479382c11f92287c7954bd7a39a556259acb35013e14345eb4b35813e1b9c3bc8bd70d362cd43848c2314212f5e1e480930d5a00fc264858d166a14bc2738d3f015e325a59ad425013d2b360188ffc941b1124223834d07220c8a4d4c32907260f5a4c5c12b065234aa4c4c04b06aa409a0b9c1850b0e16340b985a117ad0f26040809f054a00c428893f10791233e3cf933c87ab040408494fa8793027c2888081054a00c40498ffd07220e5c3d38c91289d0f1e036829f1fea0f1c14c4341a0c2175a04fc0810682027c050c1b1035a43c204fc3411f66020404f80a1072a024c1e4847108e6078487893bd229200c414f806d0d7a142c048894d1ff228ec14c82930ce60aec21484210fee03fc01094da87930d0404080a1072a0f2401b84e307aa43c414f850f00da024479c894d1ff2448a1eac09f0792138c04080a1072a024c35383d508a245243c188871f6a02a40578b35192e155c64e4451893a19346448e1f1c92066495443d5853e0704084940f18be2cd413a935887930d04040809f01420e54049938f00620a7c03683c903c247c435e83d5020203eca9582bb1e1a536414943d580da00c4353938901120c94194894d12a61e9c0998e99136e283418f8871069a1f6c41193ec879300c40e0810927120c9419487a702660c7c1ac910f281d0d06040809f01420e54049804b068200dc271845107aa06b41e493bd22921af41aa94631ff64be21e4c3c90102114404f83d5035a42b4038834109c602841ca8093119e1b143d084ab159a24ec07c90e50596077424d8385071a0e248ba8255063e46fc6f74451813e0d0427180a101260204237847108e64ef43c18887254e211c94643d58102024c04f80a1068200dc1e483d509c6012c1ca845113121af41aa946325f2233c4ef8f21229126260408093013e02841a0803707920f5403884e329c22b3449d90e5046608ec59a8555193524ee00e801f22b1233e025812b0d7a0d542d3946325f222944f3897d138a05ac9d6844288a3027c1a084e3006e012c04080a10126061422893bd06aa169c4874451893a2b341aa90da87ab012c0958101215a11c40c281cf044a261c4c590af12d620f48ad814909560c9412a43c9a83a0d060498081271e06c4018934312da3d1a050c09f012602049d082d3282602847d981f301fe)) (q (ReplayFast.packedGroup 6 0x1aec7a0531199861a044fe86bb0b6205c42ce86ff09c204d40108823262218942ca94d1270227d49d6d0791e814c46370803f01664be603284f8998704cc09a86ff13fa16c42da877702e2009c66186950cee4174356900d0dce02ac51791d92882208c45c9174998704cc09a86ff13fa16c42da8777094a009c4de816f0b3a04c43498805007e1aec2708021003614bc27c84d704ee0a040329079209602cc4fa8a210c4a45442ca81b9115a0ca41a195132052330c5b987db01823cac4474777804200fc344867b10161fec3d0832d0b2a17f431286190c4602cc032852f0a7613e413c82830dbe0d1c49487270eee377a4fed3110d8a23242d8816f0b3a1bfc01092f9298a0b4c4fe903109f21dac370868923114be698886c50b6a16c40b7859d0dfe138409a8133004e04a425289df20f2400c4d989f5275a454497c87a10b1e1a4c37a928aa5f316547dd81bf0c324be29d6c6950cf61ab48c4882323b14c4637f93110bc54e9635e8f4d09ae14b40b953898f8612a44388873090e1d344965311826a1bfc0b7931113ea4e240b8859d09c23f348a8874d2582123c15d82d308ce1ba4037839105364e2e4ce904b29894e262ce84e120ba178c7e693758dda1e0c8a48727111616529aac4e10e5a3f3490e531182661e7c37f8135004204a401f882126221bb42f193050e5a48f490c80b8a62341e42ce86ff00424c4434c858d115a53140b9531182661e7c9e552f9890a092282ac48722491bfe0998027007e4e3c26486950cee19e433d86ad201a0cb497c931102e21bfc8c493cd20a94cf635e8beea0ab1f0425487c3104a209c24388710e9a3d5449646ffa71e1bfc373852d267a16c48ba80ab20aa22e299ec6e7065a1ae49ec86b90dce1f0425487c3104a209c43884871eaa24b44998a09266722843ba9354a6234be4099803f09921ab41968677004e19e4806867b0d2a4e3c094821d0d7a4c4437f86e70a5a28240558675144228bc4d587c1060e1f8c359531182660cb49c78131026a04a401f89a5145e1f0425487c3104a209c438874d090e1624374892d12564ccc33a864f1356185c184830727360e441a6875908c94be6099803f09921ab433b80270cf240343528695271e208c8ec8a2f25f24f2c10e52f9825204cc196882323b228bc4108307069a0c241c8816f0bca4bdc7dd92f91002119ca66885d090d4be642988590e9a533297bc6e701550876099802706e600fc10e938f09921a5433b86790cf61ab4806916120660cb441188c90f821aec37393d8843b04d4099802102520dcc01f84e11e2a072c0f981e325ee087436288c920661e842f885950c4a02e405982f100ca049210ec8230092138429a8f4b13be279c83c896912c627a44fa92f91a6a20d40c7832d246a05342ef8003043a032a97cc4e1020e47a297bc3731036228446485350d763d2c8258a2105861bac3a352e18a3a145c30b52a78d763d2c80f8746a51b04bc4a452638a6a3d2c80f8742a4bf07c407f4abf91422afc30493c6813f37bc16f809e9fcb1bb488042df85be09ac16d49d9810201246f78fe513b24e3c01b84e315da3d2c09689df00de273a4ecc53500920b14018806b1eea256c7e48b57208627648a1813323460c8a4ecc03100920b1409589d89fcb020429a80490d7637bc162925f1eea4e3c01b84e3296e412c5108fe520593dd60358f74a4bf3fc45139020a49f04149fa522d928225e28f8d069130e089a8eec12d07320d443cf94f926e134f627195591a7a3d2a6f7c6ff0102099c6f784e300de00dc29a80491e9628fc4ef87a71f92468ca27515786e634d26f7c08100de1bfc01b853500921aec5ab89df09c6136a6edc625038d34fe49a93d28dff1bfc9c78d3f05c91bfe040810505ca06c40188def01010b96040826723e21bfc1728107090a078c6ed42e581020b0c8ee82e48dff02040828081006247c4172826722ae12140f186ff048947c6172808102020b0c8eec06f21d9457e3ce8a088dff069c37f5157810200c417281ab0dff0b0c03586e70a6a012435d80cd12b63fc49688a270112022c37f8740a1db14d40248f2b208e03325abc12d139d0b968af938f0062020429a804904ce04148ab8b9709d243b424281e3048a2c945c581a706fe064405488dd16ae272c172847ca1db0414035803120ba06ac05490ed1a6204b4a9350ed85861bac69880cd025a3fc4ab48a270d1243b28afc081271e14d40248267024612140f1915ea2df257482584dea2bf0404035803105861144094812d06ca4a540bc82eb04c20b628abc08100d600c429a80490d76099c9708fcf090a078c4ef89e7139e258c09680cd05764a520b4c18f035a052c0a6816902520c941b2831e9bdf01ac14f92631bdd443e178872a9e3f1cb478f50ed8d724c3c3a08f4f2a1d088e82182229e6301ac7988deea1b70a7c9c550958d761d02847c00d13253fee0da94949bdf01ac161908e98fb04ac63e4d3f8102311e16182a11ff5099e6f780810586099a604c7790dce3cac6238a1f10f21a649ff42678102302469f829d1ff6099a83bc325066254ba813d3db0e813fee3bc86e70a6601bc14b8ff91f92284450f87410cd242343848fe990f2326a69fcfe904ce3024040853305860a845ab8d3f0aba3fea7f4c08105863fa27f5c12b1fd63ffe49a89669fd3) (ReplayFast.packedGroup 6 0x14c47e386e122ea113c91c5049807e07e42c0821d0b7218dc31d8c7d0b3a099c01086df1f8f01bc0258531298a13e44f3806512c602cc05a92ad1f8e06e27ddc8c9119a16ea63ec0210036524263ac81712f2440c624c06f25591bfe16486ff0ed52f6634c84a920463eea133c021007e099c059819520ba189405a872d038a07e4252821d09e650649c784e10096169c35e84dd13be41e47c589b313ea290c5ec858d2292061c41485da97b315f42ca83310f36178c2f885ed2692166e3c1938284cf15f49c784e1043a008401f8267215a2f642c68531189213cc2cd80b9133e0e5c3964c4984ce42b49c78bd90a6217b42f885e309da163410e804703f241741fc8065020213843768021007e1294a0c85a70d7a3d343cd806f27c6277c4f38f8b039626cc4b18a43019a0aec62480b90e5606e43c18331269131263cd82b10e5a0d8c198934925812f669c780650afa07e4376905d17b2016c81887270c4616525ecc267215a4e3c03281f9043a168427086ed09f2531413c82830daa1b7c83c90e1276227d47e688c884cf07e482e83f9271e01942be821d004200fc09282d304ce13cc05c82b10e5a0e5c1948021003604ec0d681a124be31d41a4805a89e715f40ca813a87f31bb43c2910e84cf012c169801b004212940c2813720ba50642be938f09c2169c35e84dd13ce41e44be89f512e2454407f858d0bc616242f885370a7230ec30b8825266907e610e8021007e07e49c784e10afa099c1fc8589009614bc22a89df13ce41e48018fc912d2258c4f4859b026e2f641988c4909e602cc08088ad215a06b47dc44f3853a008400d81a7014a071463e909705760b0c2794c49807e02d405c8101034e071463e90ad0006419a5ecc0212aae1cb405a80b90202069c0dc8fb923d20c947a784870819166e01081290f3a04ec982819523d50fe613381f90afa0874010803f0b2a189430c80b901660a74396810106620fe44b390690b36011c29a88ad85863d1a2cdc187215a19240d68bd887f304040c38bcf029a000400181ad215a14d41618ff3212d099e0fc938f09c2087400d859b04ce1632163c3530f3e1fca133c5a1030e1aec02584dd13ce41e4825897d13ea288479a91510bb6175c0e595131046191432382c3110e123c499892d114241220fcc1f900421c043bc821d007e1ddc13384c90b1214fc33b867b0d620b1c0c283f91eaa17bc31886631872169c92b47778a5e012c35d86e709c2136c4ef904b1442426445085e30b1a17c434c90830e77402c3ce935c858f008400d81e7215a02cc05a80f5058e06e20fcc1f9043a008438081870e751c0601f87010eee1a94264473b8ef230ac2be873b0b2a17e42fe853a8e7722b464d43f9985630fc2ac8c2083f31de410e8021007e37bc2d0877707f24c440fc81e7031219246188c2b187e30e42a586650b0216ec59588b901c2312439d8bfaa62300fc0108def0eee1de429a8c31030e08721fcc21d0b4255441fc52399f3622e44984cc386be22e441f917487f300fc0108def07f21dde36f870087f3006c01080ff0a6a1de41fc47018f221bfe17982f901690fe61618da0843b1bfc2708777043a0fe42c68701198626ac7c58f4089170d742458f889e83167c7a04cc387f200fc2c681330eee08743cf86ff004204a466193050e5a02d491c80652061330e3bb821d0e020fe42c686ff115a330a7d1c34d1f11330e2cf852f0ef24d04768470187f21ab42c686ff115a04cc3bb821d0f3e1384010812902e61af42cf931113be41e480189f5260a4d54558859f0a623f3475688890e023b521fcc6ff0eee0874270813307f228bc83c88211e9a548c40c43f999861ddc10e86ff0d7a04cc196879f09c204a49d983f91e9a277c8018819260a1f9494387bf20ba1bb4396949c9ed71d342438f4f1ed50fe63bb821d0dfe3e8c35e84ef09da13840998021007e07cc0b9852d22660d349e1881900020fe29d9c7770dfe3e8c27784ed02661384010803f2766277c22a8f4b000207cc89993c3869a0db40d380b901660bc48568f0b035a0ab29d9c6ff0a5e330c0998777043a13848018819069a1f943f5913323b207cc33582c3254d330e3bb821d0dfe3e8c35e8133065a1e7c2708131026a4ecc2978f4113be3e2c82590031366290c51088190be216242f6834d22664d240fb81f30a7e3b4c66187e31dad4ece35e8133065a1e7c01081292622277c7c590031366290c982928720ba1cb42f885ed243a4d2641287ed0f7e238477752878dd2402a7d1c133065a1ddc10e879f0dfe04d40108129104e4a1c2cf931113be400c4d9830923b21a647d1531189c24e9296ad4a510314a1e3bb821d104e04cc3cf86ff026a1ae4988818f256e1ae4413832d0f3e0d349438819104244445178a470f7e1fbc45085950c3221c445192d4a62300fc196802102524c447d18595061218944d589ad0172432489686cb0006053a988c6e70d324f648ec4fa3807e0e5c2ca81bf23d5330e45088b30d66185c4fec6f120511dde4fe8777026605c40b7859d0dfe138409a81291e8241e44fa85e30b6e18bc35c859d09c214bc6618fcd22a2123c2338249072206e41949348998718e42db85e28eef27f40b8859d0dfe138409a81330b6216d435d877719861a04372931122ea228445c8f41209628842978fa29e83))) (q (q (ReplayFast.packedGroup 6 0x30a46048131026603f403284e1043a009c252805b1322046c76987a10a6213e413886d50dc226f415f86e51f821bcc1cc83b305aa35c27e0c7a1254e22848e4817122e93b4e099810109c204a4769879f06a2167c35e80490a623d347c789df086e400c9b84ed38b3e1af4024853100de4f8a4c8cc29181204cc07e821d004e3b4c6048133043a30a40e8810101fa12f42be84e1025200fc2cf89611322192c96693749da7074408084e1094a01244b09159057e01bc9068fd5019125867a5904d12c126460c789910bad30a6604813301fa0194080857d09c20874013803f094a42b40c786491f82167480689910bbe208c82b805b1da607d40b69203180a30bc61483510a921e8440d8c3f09f214bc1d889bca0af19240c78595065a186427c82790506406e1a38bfea01b3024856818f026608740108129007e072c7698137065a3f1405c89ab135a4324896814d029e06b41cc88d29da73f04604811301fa019425e821d0b3e3b4a7e0d0ad0c9230240c78113026603f40328101097a138410e8129007e45444fa88211322072cac08fc09f8b20643ce832d085e0c227e0c13302520e64769879d1f813b4e0138021003612942c787a100b603fc27c82710daa1b844de82d70dea1d7494585b522c526464ff899113ee25a44fa88211ff204cc01081291da6089c11681a708f202e414e872d0dd20e644699371052a053c160832d0d8a22d47f081711e45302607e84e1043a04a42d08c09215a073c0c486490bae27d4857804b02c530262d08101043a04a402381d304ce25e488182bf2745258629a8545858a033a133c1d3008e061c0b141378afa486207ec13701fa00fc2be84c90d5a4e3c10e80210b2a061c2fc86010c4a186405c80b304ce011c0e980bd17c60a744b08ce30a8a113a4b0c29d0a8e113a1f0ccf919da15646724267a15a073ca9c413781fa00fc2be84c90d5a19e433b938f043a009c01081290266403419685950c4a02e40598bd907320c244d589ad219244b490588d3246a42b207ec03f09921ab433c86770d2a4e3c10e8027025204dc37380fd0266403419686bb12fe444493640fd826e00fc26486ad043a008407e80930a6a074c162803f09921ab4049938f0ef21c047958e8b1d62289c2ae896081fb08749c7803f099219dc356813704ce012c35d86e70cf61a54010852d01fa16743bc853f2aee42b405980b5034e06e414e88790662302438393c507c103f601f821d271e1324356813704ce012c29686bb09be277c4ca956b08b603f421a842910f20cc415083d884cf22a42d3956a826f00fc26486ad0d2a4e3c10e8129026e04cc1cc917b10e6089435e8a4a844b19ec33b9318826f00fc2c4857d09921ab433d8677271e08741338137044a0d341aa901b0bca16b48ba88b5118221cc44a8fc5295d406e2c4938f007e487c81988731182231c44a86171f8b4e6c29b875503a602f43be8d0293070fc4201831c844b00fc1338137009616242be84c90d5a19ec34a938f043a00840948225016602d40d3829d0dd21bfc0dc8185039e456c4bc90c920ad1bfe1ca887906620f7c4d889b51ff225ac8698150844b00fc13381370b1215f426486ad0cf61a549c7821d1306040402586e9044a0a840e286fe844b069c02581b9030a073c8ad916712f242bc0019103130e089423c8fc5010214dc29c95332035260e080803f04ce04dc02585890afa1324356867b0d2a4e3c10e802101720a744c18185039e456c4bc90af2192261c76986e920af4124a9980810a6e14e4ab0901b8c2e22d41d1901aa0930afc48c4ed388e24ad24c1c29d00964e3c37fd0ad0a62074c227c6e9057e01bc8898fe284cf00fc26486ad0cf219dc9c7821d004e008409484f3201a0d3c50780b3259642b210ec021007e08740fc804b089e412446486c50f5a40bc13386790cf61bfc819834d06e20d7c80b84f301660464087806f0a624ab44ae90d91031099e01f821d089e41240fc88c90d8a40bc3d6826709923b4c2d085f120ae206c517834d13053b4e01f84c90042087482481f91192113c36287ad09e602cc03280b9053a04a4133902f17b20ab437484e100963b4c29684d913be3f244d9905709f240c4370881f24fe4c5c48c50578f3a1a642f885ed065a4e22769c02111921b143d684f30166019482b92f90be2206c40f835f26f13af675e8ed30a8e3bba82bc6c50dc21b7c40f9100a05f1ab43d084c92066458c270858d069a208c2d08187205e404a824c44f043a012c13381f90b4e1af4824905709c213744ef89e720f225f44fa928700b6163479a9013030e072c2ed8c7d0fc614c476b50678f362ac282bc6bd043a169c133803f09921a54356879b1562277c37d852d0a62024a824c6bd043a169c13381f9007e22843a688c5119a412426486950d5a1e6c439882520ae1172824c6bd0b4e012c010801b094a138426e8f8b1486098c22e932d00b6160637a9028889f07e410e8581089e232446685c0889f113c2f1844f0b02167413381f9043a009c01f84c90b1a1a5433b86790cf63d542f290670b8218dc3749048a0cf4f04806832d235a4e248118818a093024c3cd86bd132627947e3c5310df5113e2c0821d007e16e42fc844f227a1322227c1f90b0208742de85b90c6e18ec63e82670c5e167401f90490d8a00843b791010d12) (ReplayFast.packedGroup 6 0x43ac128868705c2095c791832d068e29e212bd0eb04ae22e2170d0eb0d221a1c41f8cc322ea095e1cc91f514f908c601f84a5031600ac15b817b04ae08c215bc5a1150a44fc12bc62f0c922a1a118c64924062a1a0aac04b22b620f40aa8492843b06e442b4195834e06b442b418da3a608920c5c0fd09c208740108129007e12f415b85890b1a17b40ca813302621e74196823107320c244d589ad104243248968a2f031a02e4059829d05c2234c396814f0d321ba4905917b23b2095c33a8295215a21cc1c086bd0d7e1adc15e818b06250b8614e879d065a0e64184882113622f647b282b10f060ea41a48dcb1b8e157c6e4418d8f3a0cb41cc8309104226c44d6912d135643240d38151031a0a744698f6517b21e0c3768998831b0e6405a879d065a069c1878101061226ac4d68821220644b4517814d02a2000c0178035031a14c47e5418d865a42b40c681c505c21bb490e872f08f2193420384011b990b86864879d0d321ba48bd91d90cea0a6414d88730d7a1afc35b82e1062720cc4a28a4e861f00048524231865a1e74abc8399061226ac8648f8b08aa000400391cb0d9648920cac0fd09c20874010803f0096174c0c2857d03a606544b08101016602d44fe81b8832b04a410e80fd09c20adc2be830f0a62074c2e981850096178c2f8858d09de13b425e8027004200fc2528195046202e414e86c506261e647e9904286271a4c22786ec861f294c8378f4c8463046c01f80a509e606e4118833106320c4c18786ff06aa169c66546ff8d8a458218cccc504ba05742d3835b197d065607e82b70afa14c410e81d30ba606142f185ed0be2163425e8021007e129405980b5032a13cc0dc833106321bfc1268983198e2d0c2b08cc093070964a0646ff832a02f44c182330c821bfc4c885611d6e39442148d96863314c40e98319017a260c32086ff132215842b58eb31d6e3ab475887e10e961d4c7ad49919d9e37740ae830f1c151bfe5d78b7302ba0c3c5bc431986322d2c678856119d50c66013875f0eca3d6c34983550b4e0c64665457d856e174c0c280fd0096162425e857d09c208740138021003600fc2529261215a04ec05980b503721bfc87280f513fa14dc29c875f0eca4ce482046ff804200fc15b85d3030a42b405a829d016606e40d3857d24c204ec07e804b0bc617b42f8858d0b1212f4270821d004e04a400d84a503d208cc4c880f913fa160482086ff0f5e3cfc37983550b4e1a4c52e8ebd0ec6209449849fd853a2c8a4c8c1cb053a012c094852d132227f4591c45513be3f2479349fd8a6e2f724c8c04b06aa1af42d3816b20de135a2e9c0fd056e012c2f185f10b1a16242be84e1043a0084094803f0ba627f44c8819b0c7e038c0fe80b3034e06e4198814d12ce41e4857845513123cfc29b8616932327f42e980fd056e178c2f685f10b1a12f4270821d004e008401f84a5132242b405980b5049a069c0dc829d08de0cc40a6896b136a0e541eb4991839e283c5f38be317d2169c2b0904313222c8c05d80e505822f6a4fec5d301fa0adc2f6821d003627f4a8981cf17ca2f8c2a38be893fb174c07e82b70096178c2f8858d0b1215f4270821d004204a401f819b027627f40fe90ad0166069c0dc8331029a259c83c90af08aa26242c08bdd9e7e41024fec04b03d219044c886bd0b4e41c441e49918096410c40d9163069a1b148ad906f08a9174e07e82b70bc617b42f884bd0afa138410e8027094a074c29889910b4e174c5f28c25185e066c05e8561027619044b09043103e1b1434945d383a614fc362898317c62fa42af8beb0e923d6c09d85d3134f184c29e499183a62f9c6168983833618fc05e42b781fa12f4270821d004e0084094803f094a264405980b5034e04dc14e89a70b4213cc0c387a7056e099c4bc897521923e2c4b4814b076a1a4c15f9088876b1ad4a5542b7804203f401f8991016604dc02d801b21ca072c07c82bb043a02d44d381870b420a740d384bd0afa04a415b835502ca25e44ba897d219225a4523814b2836000c84b82970dd24dd215bc02101fa00fc4c880b3026e016c00d90e501f2087405a89a709e61e9c0c385a1032a12f42be82b7072a06e419d8409130607f462a863b0c82201c81742b783960b9c14e84a5056e0d341da8165283241b473c42b78f4e18942528983038a08d411982b70fa620d418e8473075e21b460888051eb50ade15b8473182a301c60988f311ce0ebc432886918990ade3d382b70fae21ec1d7831c856f3154496833d18c20adc4fe49a7826e016c25e8625032a008400d8133134e43c4872818f038a05b41f883fd080610241cc8c07180611e41a888350f421f6a4d3c133026e016c27080270252129460480490f42269c2da92530d8a45644639163206601bc1cc920b10460d340b6899d0c8643644fc893d0c8a0c140a285de934f04dc25e80490266016c0ca84e1025230a481486f10b022f740378535134d30a66048133053a18940ca81a709c2009c094817717ba3ca41948c290a6a0b147a589df200626547f38305135219cc21292a698531b149454bdd83720fc40e8818f03fe0e645ee4c09826604a41a8879f228213847c58f4c932315f46048c29132216542fc85fd0c3204cc07e8065065a14f429884f904f20a0c36f83471bba377c2af8dd89323)) (q (ReplayFast.packedGroup 6 0x30fa436c5f101ce08c42be4857806e4f9425742318b7a08c441a48338be21b8427c47358c8e1e5c3be8c3e8d6f2fe460984291889095e0d381b1092e0922073c6e10be215f4419816f104613840738649031e17744fd8f9112a6201435b886d0e6a095c34384f121dd1cd69d781f50c921cd4332885690db063c32481ab02122ca4590862f22751cd632493af00e207d40f980f90cca11e41768c13071a4bba12bc18f0c92095c39a891115162cac4368109095a43ba488c925124624449008c13188a05d40f98425180921b63248b2b187e30c4084854b0c5e080c2908c2a8e6b1924404862f0406244c30d8735184a158c59247358aae1cd4596425784ae54143c1891310af30fc404cb290aae30ba12bcf87275e05d40f984ad21de530c53d835104ad1ade2f880e7031e138441186490d6e1772402c5f10dc24be23e3ca290e8d14ae7fc92668a0f125c12544bfa30643cc3a34137854629fa073c5f10e321b842be883302de208c27084bf101213e413e826f04ee0a040318065026e531483c89f527ae531483c89f510464e04073413783c227c487240e7900220144048835026e039c0bc44bf8be213c442b8a730be205bc2be882309c21ab425f85870b1e1f4c3e384b70a0e29dc1cc83510f3e04b49b889ab2222432452387f30cde1ae48e893751c1243c2283c6ad0e321b8441990eb02662b0422b802b03460e1c0ba8ae310da0e8c24b852b0a0e2a0c30b452b8dc214ac541c4f90c5e0194126486d834650441d7852b10da43d2540c031036204140454a7f8a223ff253bc351283629144a38fcc90af215c2f84a738be215f453b8a728a0f00ac283869294fb0d949754a798b1e1972539c6e109f216dc14080650c5e2b8c5394a778af215f253ad4df0fe529ce0f192ec8a5716dc40245278a5617f42934a698efa1e5c2dfca691a9116f62df85bc94d3191c03d877d0f2e355252dc5d5221a12ba527c2bb0535260e3ce812f130527f603786eb1fe60a6a42bc6e110ae21624c8c69927b9215e370885693070d3c704471989e21292388c7110e321a4a4b0c85d10af0a0427c483380be13e235bc9f50d1b41e4a6240e78396039c02494c50a62279c4b1868d1fc6078a346c6490b77041c5d840e783c207cc32485bb00e2039c0848b7b16ce10ec5e245bb81f200ac16b868d158a2c6c8808425124a2b5a0b7c57d0be21b8441184e100b6072427c84a504ee0a0402f806300ca217442c88090b761adc296816f1a5a4184998416f826e05e407481e10056063c12b4137826605bc1968347026e19240c78bfe826f04dc12346b78c6e14b402494c50a7a277c4f390790c1613f44b189f50b721adc0c581330ff701ac0188b568d6f05e40e58fe30baa19240f145bb8afa1b842f8805b09f20a0442c87fb0392208c27086450d6e191429685d513ea27dc83c8ff9136634b426b86690ce21aec3e091d9064a530c0998a5b1ec515f62f886e1104613842be86450b76016c0e484f9094a0a040318859106614b42ea89f513ee41e44d98d2d09ae496433491d8906715f42f886451046138435bd4c50c9741e488b45bb8be21b8497c85f109e216ea2e9d0250f2d16ee252857d0be21b8427c827d0502192c2e98b01096e3ab42b18ed112461e5c3ca85ba8ba7192c2f886e109f212942be852f0aae152c25b828104fa3aec57d85d28c9717c437084f9050209f4252857d175e29a429784b7174a15245de85d392461e5c2ddc85b10ba45622bec5f10dc215f427c84f100ca192c2e985550a8e16ea325c05b0be213c425286e109f20194031805f0afa191c32484b70d6e16ec534855f0c962ef235bc6470c9215ac2b08ebb15f6192e492824f049a04dc31f802b0a0a14f407445d3975e158425b8eac8b7712dc5d2457d8be2208c27085d513ea41e437084f909e2531403284b7177630dc75c818f030e152c2b18a551d9e135c77686bb0eb113ce7c687f089271fe434943cd869a072c0ab913287971e14376852d0a624e5a1c0c7850dda1b14464926886331e6c45487ec862704248f4430f890a119a15bd4c50a620124a2f42678c6e14f211ec947146d08c62bc8aa30bf216e20a3c18b007e129401586870cfe43ac264812d09c208c415b85a1061e0404856804700de051c0e982bf286a099a0a3c03f0cfe1a1c87584c909c20c3c11e80b9215a01bc189872d0dd20c64196805b21d62a045398a83028e151ca7589ff0bad0c6611e90ad21d609443488687007e2a1453c83190af21e74551834723ee17e42dd8cc28633016c2988a82862743ac128832914f248bc1c48a7f069229e453987d7079a2a3211ed0eb0c4a06e4052823d06522a1453c8a7514fe2a8c3eb83cb15190c3e09680b3016a069c0dc829d06520e5c0a68967129625ac41089ff136a262c46783050612175c2ed83d7069a1e7448094d085c301bc7f98292856f08c401f84a5031600ac33f84c921d6094c15b81e303b607841cc82bf14fa29dc1d482d503720a9c05c42b7a1d609440bc817b0af20adc02d8637065a16dc53c8361068d0ade541853121e108c601f84a5031600ac33f84c9056e08c487586910d1a1a1c170817f150a167c1b98361073229f40cf91bf0766458c54785ff0c1a21942ca8a8d00b6472441a88e3272a128453f42e18af205d431d85b704ae192c3328a8684af) (ReplayFast.packedGroup 6 0x25344a9916b104226347d98be504563cf40e58f5502f506362f681410126145c29b83331f06191423b8475045206343668a0f123f1bcc458887f0f5e0e8c4374229872a06b4198887905420f644d889b91042263c5de94c3039e061411444758bda050404985170a6e101c1998f830caa191408481ab0a5214441518f8712a62634115847512362ccc0e0891e9667328c59b843f01ca31aa48fc3fd07ce352c21b8d2088eb3e1c151851103560424645809d0382102423a44778a2e101c7c18645124e247c599810908ed2cce49384a50bda050404983331f0601c401f8b33175a073c0c28a0f21d600ac0778bde975b145c0a0818c9667145c2f6814101261d243a885370c9e3e0c32a80fd031a009c2528a0f20821ebc260869295470f9439445179546191432a8f830c9e17b419981410a2e024c29d86130c16140c2cc938f021206ac0e18f55174a2f44599818501c64d825d2c927124229ea5bdc69d169300dc2804aa38c8a3e0c32785ed0666101c0a08517012614ec27e86bb0dce1de45518b2d85821d0257dd3c50e0d2a8e5108a2716f649340848aa28a2f0cb4096851717c626b4abc898f225a2bec9c78037029d2bee0848faa8a2f0b0428b81851f6604b404981cb040e3f1480189bf07322a84aa98443115216c429d817b130255e4308860b002655b2550c185069a0d4483d4517825a0cb43ce83990a2d29464f785728a2f145c9728308828319147c18333080e050248ec0472961145e2208447069a0d3c1a888a11f6e4c320a0c1d1020e012420f8a5120d2261c115813d02820afc789441f83a2041c116898720d22432203c5ed080d0cce2f68333080f14b4298808086673e0c23885ed0c8a0ccc7a78699083e145c203850d006e12d44cb89eb09c615bc1108c18921b041c0e891e2880f3d3c486891d10fe17b43278f830caa129401f818b099219dc33d867f0b063d548b18407012601c426580b3081202d2203c1d11542185c03a802b00862d1c05c840707ea4b6c5604aa180e606dc05c802b00862d1a28bc41f1f0611c41998f4f0caa296401f851694b3148c4a2c60b0b31145e285841f1f0611c41998f4f0d32243443f891f10e217b432786550c8a145c4a28081020e28b43b785830c2e06dc039808103a201245a380b112260bac13782d4945b1de43738705236e15ca4a2c64f128a14f429d818da9861a647c186e907322fac5f4818c928b193c29e864f0a761b3634c85ed0c9e3e0c32a86e9141e2fac8208ba4883f3e0c23883331e9e24342f6864f0caa1b34288810908e211bc0188945145a296420f80e301ca314420482a31ffa1074657441f8a222cdc5d683f50812107c1518b4e94b304240e8812316924df40c98b36945b042404081231745251608485290c2613f40e1808102462ce2366c1ab1f050cce7c1846f0bda193c32a864515f62cb45fc8109066611de7c384758a221a644a6895713e615cc3ba8c090f364f2a199c109012614dc23a847708de1bb43c18b210e4e302428585250d7a01b42528031035644d452c928321d604cc7d9894d12a2255c83c896b13e601142b9856f0d9a1dfc516833309be16749b091bd15410cce004804d02a20ccc4a24bf98c8a3e0c2f68afb17f211bc3c18c090d7a11c439684810a164e3c27190a113a2276c4cb9079129627ac26d8baf0012000410dc2210436052a604cfb7116a24aa5fcc6451f06193c2f68afb165a024c29b86550d321ba45fc8beb0cee19ec6048fb7116a30467aa916298131ba434c8be897f31a64271850d0a462fe43cd8c038d7a4cf4a34908297f311bc7db88b512563a143ac84291b152fae2f6864f1f0600fc2648f550bde160c5f486c5116a458c79f904325c2283c4c04be98f361af4a99897f29862f9e8888bbb87322eea5f2c6c5094a3d6c5f1c39917bb1e745ddc32d17752e9633f86790cee00fc2528071012600ac08f80f12a664d7a5a1c50b0a1a52640c584a5007e19fc2659220965b11c4237810703a201245a182bf01a225744ad906921b23f244c389e9168e2ebc5d2840d08220c945968bbd0dd22f6c362904326312f6e35e900a977b1e741cc8bbb825a0c225d7c783271e1204271850b0add2e961c8920a968f0a74227872c968707440838123168607fc0c986130a7a06ac59c4b4396962d1c29e84e30dea13f45a485110f0629ea596c1a7030a089a57dc5ed15f6191432a8f830c9e2d0c049853b0c1613f45968599271d2cb635d957916f628845964b7ba39a40dcaac803f2986132433b81549687024c08486bb0a76140c27e8b230ef214442b989e923662cb6795842921312c8e35d8b210e4e1cbc5808775053a10a420f86eb251e1d02590c69520ba138c28791bb28012c06393872f0eea0a74160953495f73e0c23882c501a2258c5148a8e954714442b94a8f8a7e3cac4ec4a8d9e9e475a541c6770cf6458a53dc51514ef41743934a7388aa27c60038d2e924b1a6452544bb80c613d425d49238d7a012c2d3835527561fda489c12505d60be43b74911a0ba3ed2436c987045520ce23881ad135115fe270857d8d3a0d0e01b84b284a30bc40898511090108c62bf85b70f4105be128834321d5039e2f8857d01ce05bc3178d37046105be419828104fa20142f880e7030e1c640b786e110da191c39a8ae310ba2a1c40491590f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc2458c77021e044c8f68287243a3ed401e825d068a221a0f8c9ab12a61bb408481ab006201b451141c5808a05043a6864f0caa3d540e282d30bda020429b81f10d7a15ec7d981f326d61e7c3c4858510f604c40c1834d10fe26364d5891b9f221f9a43fc12d060e0c2c1948391090e11a243dc12d0e9a05dc30b887b0de6526c437832907220c2437489ab10da19d23c4c699025a0b4c3a686e90cea26ac9828819090e3e8a2bdc6bd010214b402585a70d161bec291c9df10da419c2c641f1828207142f680810a6e01141698f550e9a193c32a8fb71fc21b1490f894f15063cfc4d7881f24fe475434c88190f56185c49389ab03e23e4450b84692ab20e74a4c9414899f1af409581850096169c26e8c3b187a279c3f19034838b17b426785110a1a142c0a080491f06041c7aa80450e9a14c464d949910da19dc33d85ef243e1e6c2bd86bd107a148c35286b10cfe19e433b803f094a062c02281410e9a193c7c186550ed64ed449387890a7a184c282802b00ae01441438f0b224e0e3c23280b3038a0fb241ecab112b515ee0c28c4912ba40dc40b90b30fd61f9462544cf9eaa01147c1857b20f241a4298883d09c614c42bd906900923e0c62484ce8d2f121c94a44cf9f0601147aa857b20f241a4298883d10da16342f786970402133c3cd89a4907b01246248f4d22ad15ee7c181070c8a27a42bd89d12ab23e0c083894d0d3e19144f481411eaa14c42b980450e9a01bc41e8487123621b43ba8a2f1422193c01f858d131a13242f78583125621fc97081b70dd21c3414e8b350f861e643cd8bf0931b0124083874d0cee19ec3bf921f057603343748bdb12b5246e3ba8141008a1d3443885ef12551dfe33b877e907b21b450889d1107a428a436c6992a3120f643c87e7aab216323bfc6790ed51b2e84388168af713842bd469f835600c496c4697809241e48578817040214c435e84de8b97167426b84d90d7a012c2d8457b8a6215ba291c2bb1e8d145e0d380b08963138c83a94b6844b207c7f74141808a050429f85ed1bdd05061128141008a193c7c185ed0b063d546f7853b0c22184c27e850509620614262950d094a4e3c01f87010ef230ac5458c210aba132c59544c5802603f4ab681ab006214441518c9089633ecc0f9936b02f644cc07e834d243511de6f787b3099111d625290eb20821a4c262802a880f138c8c643838a1e1cb2199cfb704010cbe34e92dc844b0504022864f0caa17b42cc8def0443182c29d4141808a193c7c186450bda16347aa8def044a05044f489ed20f23fe48e6853f006e088444386a71bde0cbc285853b2886134c281800726d61b2c397432f806e08ae27184ae84431a6c28684b4828319142c681410c8a19547c180450bda1634112864f1bde221c11584e30a76184c28c85031e1248f449381ad038a32241108bd2845708ac6f743018e521cbc3ba850b0ae508ae29684e30a7615d428c85030eea3c22112cdef0a5a00dc27182248283138c297850d2ab21de48d74045828216342038044845317b4040418d84564c844c3404589c60112026d003137e1112022cf830c8a0114083804d0a1a46ec256404d9f0601140a088470c8a221c2f0804d1fc20b149df80d082ab412c7a5404d806e1a9c0aa87db18aa1a240969581009a26ac194839929c505560e8810702aa0024005812d01960cec8348471035a21b20aac32503a2041c01b804d067611c40d681510b9608aa026c3510f3e54041834045808a01344548141031a221c01b864f1f0619142f685e1044a464451091cd206e12bc2858155247a3c242388927122e393a0aac681248a05544c042258a1e08a4085d1b9095d01360228141031a221c35388470c9e3e0c32a86450f421f6c2f685e101022ddc29d861309fa3c243978927122e0a7440d916307060134180872d1c8a0424591404d835a0714a074045828206344238f830c8a01147aa8fe0808b4524285803729d21af435388871f6a0a748a4850b006e011426d8009000e013410d872d08e20e540d682250ade042c199856d065e12c2199c9d113b620844dd958126560f5a197c66b0d3e1a5c14c877f1ff228ac4d88269065e0f5a112c9e913da3fe48e682990cd612c210dd34d25a608a20c6c0370282211c7c186550c8a143425689d113b6265c83c90af129627ac114856f0ada01c40808779031a3f8435e883d09ae136c004821b1f664c7c34d822500b603e44cd82bb134a292c3cc87e702662832112c50d010214dc2918e451d02246c3f08e84831b167426b8af50d7a16c20a0cf830caa19142f68333080e050428b818d0d3a00dc27184b3132e27ac114847508ee089452c8e450bde17842cc891b1d0239ec2bd8e850fc21b148b142258d3a00dc25989db137608943668fb5243a21c41ca81ad06620f6a366c29d0e5a0e540d6833107ad089634e80370966274441090af0cee19f433f8155044a3cf474344779f06142c28685630dda1e0c72585ef0bc2246c4908c211d463a547538727030a1f84112447589c61a7401b84b3132e27ac11489db137615d42b787750a1614345468395035a0cc41eb83db053a21c45d742298212143c2b7418d866617b47c1818d271e04240d58229072a0cc414f942707ad08a67c185ed031a4e3c0d580310212417428b86ed02820ccc3228f5300da) (q (ReplayFast.packedGroup 6 0x19e43288105006201ac024837f047e08e412183b705c608be11780ca85c70414018806b0a6201240d481d7270a1af4171859d21f10b8e9c28133226605ec1b280511f02197c7cf876e83af2d5c00689df135a075ca968fc50b19075e35e84df0b3a0f3445e41a9806201ac6078bd5001a273c22881b1035226b44ef82bb084e54b494a86bd0f3e137c2ce85a52266075c1a68985060e273419382e2876f08e4022812d076e17bc7aa858d0f9630ca1dbc12d047208fc022813d0bde3d542c687cb194d0dfe0a080450a6204442e986790cae0414018806b0bda01245cb8b2509d20edc1dd8191846a09040e38b4b17160dfc0c888dd13960b8c228812d12261632171c42705c611f2489c0450bde3d545da87cba26620948a143bb964a011459c85ef0b1a04f45da800d139e114441289ad12b654b406584391f8a450c5bc43b782822c9432b8049008a076c5a583b7167217bc7aa858d027a2ed489983cd001a20948a189ad10310ede12081b503322e2c5c08473076e0eec5b98bb7072e22643e5944e8cf3041409181ab1672187c0e186090cc5174e0888531008a2bd42c4858d0efa21cc2e981070cc6181c31988951dc62edc17c8913050a1e5a2e9c5ed0222050429885d30cf201142c4858d15ea2254328887310da3d542f785831dce4b8441281db00e604c40d981a522660e448bd91428cf3011457a858d10e621b47aa85ef1e7e1af4412879b27a1174e328804515ea1634439877d0b1200fc2c084c90cee19e435285ef1eaa160c2e98f3f104a3b9c7708861272a1e5a2e9c8730efa225430b8ee300e606cc2e941118bda050402480450c6214f430885fd09fa14143318bd1007e2bd42c684c910da21cc44a86b10d4a3d540888239023604648998f0b130e236a5e8c0450c6214f42fe86630c16184c30885310c8a01ac018810517a214443be857313d64b449584bd1808a55b400780131eaa16340bd817f0396078c1a680cb12ba256c4e98b5722861af43cd8f5682230114439877d016602d411a81b922660cc408892b31bd52ef68a190430dfd2ebeaac91b9051d2eb61b29288974b14c4271850f020a15bc4f489ed20f2473426d866928012d1e2d384e31d2d2cde24682fa966b1a743dd4b3383620ca49b64b2389c228aa57ac5ed271d2a3601b806f1281292e0cf80bc8283292c018806b0256050402487710d7a169c7e34a8b8d4e1a4a52cc6e90e0a1c1c285829d054206e405c4a4b8bda050402286bd14964e3c2c6886d193d292e0a08049006e04ac03789cf13be52da515c6bd202926e601b800c93370ba425041418bda05024a1c5311f4215b43379486828301140a0877d0092191429889430a2201ac082857313d227b483480cb03a621ec0978958931f20e488d4959806224f24a1c0450282250c2c688730b123d54298877d009217bc2c18f3f112a263c31889590cc6526454188c90eaa074c7528d030aba08e45e4498f807e1624022939b1daa30d40c281590ca233d430b823b03be08e411a80731cc602c42398b4692b301142c4858d0bde3cfc44a8873007e1df4318919312b1261e1cc917a92b3132476287551505250e0a0886d0a62193e28680450c8a138c8f3828e8a130a74037872d057e0e54971446b8a32185a116c5190a1105060958141045a17b4235439d873a3fea235c65110f6193c9c7810500d600c47aa85310702232437686c500922d5c228895b0576032c7f7876b039614f43c0846b0c22184c305956d007601042f7828706e2206a43dc8c90d8a27742f487ac8c9f138c46486c50092122c41c87a11821122e01b869d0966250c4ed422d8a6208b220fc9d1060301bc49a42cd869e4412116c04903e2074c0a086510bda08b47b1822712b22dec7b1422d83e2074c37686c5069e08b4252938f1eb2041494f8818845b00dc1138819220a1a744d58f91220612d42ae91e2844f1bb43628f59094e138c29e94e083e3074c87583991fa63f8c339895b1f9247420e2c95d1fc505060228645030a050423c8531083d050637686c5009223242988c49030a073408380450c8a257483490371466261c4f4881721660b34113822d0b3a0d340d381ab08de40cc40d872d0cf61e643d085f306022cd49c788710d3a1f0a022c6451f0601140a081c50dda1e0c0f88fb7277a080493f8f6b0a5a061402381cd020e01bc0d691f1255907c60e2804502823e0c32281f1091604b402481070f061bb4298864f035600c4590806b294e288a327c5310f3e04b43c1874d0caa277c83c900313d24c147be8f4f0e5a2eba245c14103e201247c181c5008a193c2458365131e3d5443d498f8a62041c3c186ed0e9a19140d58031164201ac511894d20f241a4a5b8f751e2e0aec7c4939f174a14f243dc53109160d94083806f0caa279c4b19481019519567a694b70af713849c7448b8a62169c63a41f1828207143c186ed008a1d343278f830caa0b4c9d086bd0efe1dac29685370d06043c99a904115aa04ac0c2804b0b4e1bec4ef89e7132a25f40b38971069a3e24236831f08de121c4908391064a06b48948fb4821f4e8429682d30e9a04b43cf810f03e207cc43f834d1f1211b424383911ac907c635e81850b4e48fc83786fa821f4e84296874d0f060b4c3bf86bd13563e2c0f8948f00e21bb43a6878305a61dac36086c70efe) (ReplayFast.packedGroup 6 0x374c4478143036632621b1c0a7010214b42c68093055a138c8568071047e079c63b8489269e09141cb81b8855b163405380810a5a0ab2049c0a7010214b41b180930b1a0ab61bf886d0c9d024e1b1875f014e0c0c856865700e201140498af509c60ab411f83810372170a1c0d0ad00e211cc1ca838104764da42e9438190ea393470f886511310ab637680a7215a01c402281e710f60e0493f80f50f02003c02a91ed117a0a1c0dc86ab068a0972049c363014e42b4022877d10da21cc049866f055a079c43d8475054251fc383447583724c8a156c093014e0204296836310da193c01f80450efa1b1418190ad0ca2195c038823f0f9206e410e80b1055a0a9c23a84c10bd21f2a260d043182111d682190eb094a1b1429b88c10eb602ec23a8055202d024e05380810a5a0d8c436864f007e129402288730efa1b1418190ad00e2169411f90eb2986410c02580930ce619e40dc821d14b202c450882ad054e41e426f859d0f96130405d47cba086458c819884106b519e611f804510e61df433c8afb0f95169605380810a5a0d8c436864f007e0114439877d00e221ec3ce85a528fe29621b1c0a7010214b402286450d7a0d8c436837b193e16321bdc77d09c618b21b1c0a70d7a1d7c040852d215a01c40228af509c6241c4858363047e22948758e990f4e135c4f3897d06f603d40e581e100960d544f1437b8102007c7d9821901760d547024363814e0204296875f15ea242c48386ed0a6e0c0c85686510cae01c40f38c7701ea003c00e801f00aa212c0d9824102ee1a4c05d86c10ea211a47c491ed06f60bec1b1830d04b9212e05880b323da1c7c42586c10dc5242e05384e30d7a42b403884e918ee169c37d89df132e15f2483c0a715ea42b403880450d4e1a84274882510aa31dc7aa8b468ebf029c040804505a61d9c3ac875f0eca08fc8758907114a13a43d3858d09c62be475386930efa1a9a483c0a705a608fc04087650ece410c2f78c10917b02c4812879723d90c0e85683028f9321cc3378669072a0a8457d868e8127029c025823f09d2410c36280450c8a024c29688bd11ba16943e4847310ea1f2c45089b1137641e453184db09be138c2ce8af522c61df4411890a91bb18c40c880448f93029c11f84e9117a01142d287cb08e621d43e448bd8cb600fa3e5c39509d208fc02286790d1d1f260228645136226ec83c8a6309b6241c271877d15e91a3e1988f648cf30a8457a865b89c61f7a2e9c24109360bbc0584093814e17b404945a5837242b403880b10e5a1df443986990dd24e9c52c44e9814e011435e88a50f3613a402585a712460d547c7850989c214b404044e98f36011445280a70d7a08fc7d9813309d23d5c99b845c89d3029ca618a4308fb3e445bd43bb8dd24c0a1dbc77d10e61a6452c432796f600fa11fc23f0f3a0cb45f189ab1f222084517804516f62bd4171c8730d321f0a131c68f253908fe053839900e20114096823f0dda1a9c17186bd0f3e0d44452937104c644448018fb3148e26fc3fb83b7064e011445285ff0c02195c30f861b0cbe0ecc64381ad24790ede05380450c6a14e432880ff08f25182193c59d014e3ecc0228663215a07848788a5529b614dc3b2928a85c708fc19385b10bda0b8a193c23f10721e8457a832706ff3d54171c0a7010214dc31888390f4224ec36286ed00e2011479f91630ece1d5494b8663215a03d40ee925c847f04b40538399008a08fc7d9805504c61e8441c858d0d36193c29680810bce0b8a131c8a526e24334131423f825a0e6411f8243014e42b403886c50f4220e41bf81e121e216c493a80f486ff20e43d080a70b1a1a6c327852d01020c9e2f389d505c7313c1bb86fe847f08fc025834f22b6246c4bc423f825a0e6411f8243931a4dc211fc0450d8a16c43d088390cb6458a026c351114a01349b8422f8f361a649e542278f4e16c441c91430dfd083e35e879f132506a633f802a82834cf4517413f87220e54a27411180de45e2053c1410092011432285310222138c5d28baf014e18c429e84a709fa04fc0e581a883af02e411f80b48353138c29880490352075c103c5b1127612ac0bd41d78dda48f427180370a621af4a5b902d13be19b48018fc90fba19ac376923d0d4e1e9c85c87510e5601bc7d3829d217e513a0d4c0370d3a122c81686bd270904fe05386310a7a17f430581110b3217b40a0811109c601242988645174a01145d780a70c6214f427e85fd0cc604fc54984a70dda1a9c2f78f5519ce33848ac87e119d21d5405d87c90e4d04fe0f18239046a142405b40a7808a14c408884e30bda04fc0538cdf0c6a064630c8662814f04fc3228045028214c408884e3175e1bb40248ba50bda306c0e881cb020e2e5c0228207041e325c723861f014e0bd433181250c1216bc02e92a9079a29f4882923c827f01bc298811109c617b460d865115d219140228baf006e012409f89cf1292277c4ed94b70afa089a09fc037008a04b409e813f147e325c6e885ef0fae09047468e8f11ea391a088c5ed028214c402480450222174c0358031020a19e432b82e30c2a06a45cb8b25077613a40c841a98282011429881110ba619e4082803100d6012411f823904860edc11781a903ae4e1435e89cf08a2277c26f859d22660afc1b242e3808a050429881110ba6))) (q (q (ReplayFast.packedGroup 6 0x1143bd86450dd601b40ec8297054614bc35d8741144e287c92685410ca213841e280808ca315b404285748a83143c271856c878b0114318804d0a7617f4331860b0c26184404f956d001e004c7aa9301047f012c11f428f813e08a20ecc09f134628a40ec852d0451076602680450ef6425204fc04d0a66027c37582c300de076457a81050cf2027c0ec85ed15ea013414f853f13b10766037804d05861bac299828f020a144415181d900024452147c5ed009a311c03782c30dd6027c022877b0b1a21b4439908d053a0a3c0808107037202dc2858705142246cc795428f80de013416190ec813f138c04f41558e56120444c86a6813f01bc0aa804d0a661914022877b0f9215d4082856d0a16041c2f6828f0ca2040405b82410372195c161809f0a82140c4a286a70e5e1cac3e58d7d1a1a0f143eb8d608f970bb43ca827105b1027e04f8d8c82ab0134161829d0dd60a5c0aa899c8f9301344f490791e951d7e3bd8ee524b6369a387c12b137119e602491148c9f46a48c145f38b623c522f4c67b0e4e1cac431889907fd179e02480cc8ba701bc16185350092034a2e1c86911a913a61928331065a3eb2053c01b2611024e3ce8fe6810f012c2d394fe809b013405380870982277c025847d012513062d3804b0d7a28ac28486fa88fb01b411fc0310256273a026c087047e024c0538045009a04cc56a84e9021206ac23e8479114a198c2ff861f0cbe324c2608b3e89d3029c02681e11eaa4d8223ec5af0c6a4d82026c04d0bde11f20c6c79f114a0e64a76404d814e3ecc043823f0126011432280810bce01340f084e9226501367d98109009a06ac1a6818d09d305ec0108c7d01fe0b441bc418d839607cc45284790732063223ec5ed012600c446e86570a5a11f42718fa90126143c05384e30a6e18c404386bd008a19147aa84af1302265c0bb89eb09d111f609688dd014e078432b85370c62021c3cf86bd012601147aa858d0b0644cc4c08825065a0d3430b83072426444452387ef1c0222841698191873e131a043c0450b8618c40c88086844b138c7d44087814e170c29b8631044a16c47d986c50126195c0f0952d26c244cc0bd8981025a0d3409a86170de63cfc2f988390f3a206470489ab08fa021a2e1c0a70451169634989bd09ea12e2260c2f509410d7603281268617186c29442259eaa0892156c12f26ca0c12112c093055a0d744e484c1014e011416988c9044a18c418583910322131e0f3930a86170c2c46e82259192029c16980810be60892185c0930982029c46482d3055a0d743ce812f03ce12147c4834d06151306156835d025e024c0228875072e0a7c195879d061220844d881b107bd0dfe3be82a309810d76821887b055a1b1404980a7008a17b42f7808122c614dc3ad806d00624d0c8b589ab13a228445bd8f6317ca131ca9e42ad86ba43ac30c85ed05590d7641c86c50f42458c46486330dfe08fc049804506ee48a4137835d0c02195c0fe81cf08f21284084812716890d762f6823f10721b143d0916311921bfc1bb825305590b1e2718bae855b029c04085370a5a024c02286450b1a1494271850f175e0d7211fc093014e0114322823f06fe195c2f680810a5a14dc16383571eaa0ab42c6852509c6143c5d78ae506bb2b9c8ac42ad8f3a04bc42182ad07320d3c185c81d06150d5e2d88380858f029c2f680810a5a0dfc11f80450d7a1e7c1ab8825058e07842d2859d06b91696040852d104a0b1c0f0879f0d7a16945218a3d1f16400c26f8009065a2064184834d06a20e4424492c48b4b0784412827505060a0413d8e010fda0b4c785848911423e22163c6bd0b4e1bec7c682c686af3d541ab44e98a5a1494287837b15ca2b9c740856d0d4e23942744357909a029c35e85ed010214dc296837f0ca2195c11f8093008a19142c6852509c600cc287837b06ae2b945738e7b1d021a9c4c087e102ee13a605d8e8486bb44cc196812d069a0d7418390cd1ead1306288869910e61c3a1c0c1e106c244ca1abc04b025e3e14515404d9f6644cc7fb81cb03e60e6423c804c847f17b41bf80a7010214b41c08093014e01142f78f550b1a08fc412879b0d7a3a6461d84c1195208d49b08cf70096055ca7f8e11114a0d5a260c14303620cd46f14381814e020429b837f0cae024c29284e30a1e17bc7aa823f1d3239ea049c09306ff029c02285ed01020d8e3188190855b23241af881a812717b4049423f84ea0a0c140827b20860d6c37f4093814e42b4328865700e2011404083030a5a14dc049827b050609d415683630d8a210c1bf8381007e2bd405880b30efa21b4439829d0a161c3c5089079098208fca61904306b61bfc8ba859d11821bec82094af0f92562a260c1e7091209121c0c09306c6210c36282ad014e0204296865709c615f44e890790b9616643d5905b0dfe232411f876886ff024c1b18843055a09d4141827b014e02042968303215a01140dc887506fe2bd4271857d1fb22744821835b20f2172c37f437f90ea1df415088970f2e3a946ad8bc9015e15747624363855a024c05380810a5a42b403880450d7a13a4412879b03ce31dc244890b0b4e091457a86fb037221b443989df0662532a156c093014e020429b852d0ca20114322858d109a138c15686bd06f61a9c1b18e99066e3d542c28c55183a) (ReplayFast.packedGroup 6 0x2b1c4f489ed239a147a56dc8712a8e222228fd1b30a1613843bc86e7095a147c3168f2b0086530c0f982bb01fe016c34c879d01552b1e10a850b020213843bc8a9b8a5e15c252ac4871265278e4f182148c5b14bc02585711f3a1152254cfb32b0d08563bc82150a22295417882f9149108563bc8113139a085428681c90a5e3ac210acac70c5a044c4e68071215a12940fc803f00561de4875810109c21b9c35d852f160e016c07186990f3a2a6c33a8993146a493425491e90aea121c10a8ada958f18b408989cd215a0404270877900863ecc06f84550a5e41e475889e90a1a15d432487768c5b044c4e68071215a1de4563850d094a00fc0c58ae5003a036c06f862d0a5e33ca572c02b0582094c16b8aba958f044c4e680710ef22bfc57e852f1d62072406f8a93807e062c0154a7d831e051a531c03128a529564e687790a22040427086e70d7614bc2b88eb113d227ac02d80e301ca41e48d98a130d32402c6768d9b09b61cf45f78709087e012c3ce82a52a4d29261518d48945714443bc86bb0a5e15c44f489eb20f24b4426d8001000e4ac250ed2070089278e29384b6939b1b7c3c846a98a661aa24c3c2a300da2694ab1491b8d3216c4a96891b10e6261a4e5c6e9054601b4ab2808d00962534295952c931b07849c249858b1a143c11549458d4e0cec95046db806228722e6c04b098211f44ef410b8216045c85681010b9a251404084e10a5e15c436d83c5111525163bd810b010213842e686bb0a5e42b42c68031123601b48c7491b806201140f0913326c2095c68f45cd8102042c297811509f21b7c445877b0ef21732445c4b71d611736040811509f2042c2e646db808a27a44f5907925a21154000800700960f3604581e104ad042e2978115215a0404019850f09c6222c02283cd010213d448d85270db61dec08585709237020408a84f50dc21b7c856850f0a5e3acc7588eaf11fa1de436d43cd9116011427190ad0a1e00cc297810101c6072448d8cdd1cf624fc60c83cd02b212bc9b08997220a27ac423877b0ae1222e856810109e20204071888a9237150c27e85f90a75222e271850f006612bc271850f006614bc4e889db132e41e44ab89eb08aa422c2b780070c8a095c04546dba15a040444586db1e9d222e27880450dc21b7c85681011266125c36dc03309c212bc4e889db20f2255c48d84548b9b1b8436f86db04f213848568101096e13b429786bb11161c9c24086f126b2125c49986450ca615bc29d89e91d66309483c85cd09ad222e44588871e9e14bc14182790b2a0d2c19886030c1614ec6ec491b800e06c404549198aaa159c73181c91c99244e0e4877d20b9242e899890784be0b52400c6390cbe200246ec2bf088521ee47b88fd1cee191c2b285f11c99212e4258b8d171e23dc5c8484b9096240c47d8bc890972efc47c8bc290832f144818bca8407080c02247e18bfe18041d946a9858a033c82387428cf33ecc9d746638aca154c5ca81c9174518b60e881cf00a517be362878326bd17b636f876c89130aec37489188757410c56043a98d8a1bcc460944487030ea430a83aa86f73d248ce943886c70e44868839a85fb1ba415090a30abe1c1a147c39105a60e5c2634229809628aa0ecd07909b1075e2b085d6813f00dc4a04087808a1224126404d80de4bf2022c045009a1dec04f808700e2076411486b911460a3c296858d05fa42b41b187a31442287c8258fc906f6515478f81d7053a3c9c0f380f50576153ca8e41d7813e013404381d9008a0a3c2c682290a5a1e8c510904b28aa0dec17e90ad0d7201c40eb80b7002608d427184c129b6135a1bdc04d010e0a3c1b186310a3214ea1b1c1d9008a0134147858d0a5a08a435c864506f50bf60228363051d08a604f82291eaa013404f86bb0a5e076441c8087008a1dec3228631149214ec5bb858d094e184430985fd09fa138c3168663247a1a9c18182fd0d860e04784872f05561e521c0d0ad247a1dec3eb8381046a17b217ec6a71eb63d641cb82fd158d0e06038877b0d860e040aa81d7001e3c3a1c0c6c30d921c748f68c211d2a33940ac83808bdb02dc38e8c21193a050c6eb4541865e27420ecc5ed03b10f1636f879483b3027c043804d008a1dec04086310a7618442fe84fd0cc642b40ec86a90f1e22544398bc91d8a157475241d9813e0204318804d0a7617f44a24087813e0134022877b03b217b4040852d0c6215041e285110b1a3c3400780130c3217bc7aa8663010e19e43f0881d8d7605ec3f6c04b0f931bac23e8a1f0e79021e022809f0bda020431885410c32198c7aa858d0a5a013435c88a3104a1e6c04387c88fc30b040f347c98f3607848999361069a4b7a1e2c541013e17b40408631009a011429d86110c2617f430584fd0cc616341e2956d001e004c7aa9301009a076416085410bda027c0408631009a14ec2fe804b09fa0114308858d078a184c305956d001e198c282852d03b20aec3bd864503ce03d4080857308fa27aa33cc8a1114e488c40d91df0f3a04bc1969343069a26ac1834541813e17b404086310a5a0134022877b0c8a143c35d853b09c615047d085fd236a19e44f4804b0cc619ac8d9952d114e1cf23d1c6eb261d19e6287877b236a15b433587a28caf017c03280f8878b1dec3c78511112a3c720ecc09f009a)) (q (ReplayFast.packedGroup 6 0x1ed6100863f049910ae00c84e70132326c7228e8519ba39ec215859f0b4220d44d7478f8032139c10080990ef22e743c78e9b0ac239fc27e853b0bf2181c31b863d0c7e14a474a893120fa092c2cf8835113a06e23c7c01909ce080404c87790c62196429d860b09fa39fc2ca8c9a8e030064273820101321de438086310a7617f427e82030cba125c49089271d4a3fa473f47018032139c3808777091e308c24b4777803202643bc878f0c8e3a6a380c01909ce026432491708a0f06e428346b38356095a2a2c96b13d9116e6a1856716b503f6288807101f90ff616189fc85cb080427e85050e01082e27584ac840302640408def058a006435d8fcf203e3caa00cc0990ef21b9c00c808f0416116c10082e5058a1aec5478a1f1f920ff42c695792086450c0998a0b0645131624281b90491116e35c820b00321b9c8a38a1f201616321fec533008e074ca77420b9a7a0062100c53f003106a6286869b2151023e00c8099188d010e890853a804b04240d5808e8033026435d80810a5a1de43738025001e00640218fb3009e015406f81a910da0804285850d1686526464d8701016619dc1058a1120f246cc5f784df09821d0484c879d0b3a0b0445087ac84170a7402286e70e0e50fc22d8871054e0ff480b88511265080604c81a910da009404080df1f66003c35d80450ef21b9c1008709053a488427e8d2b0a76163431b917d127e3edc77984c0840302644368025010203bc7d9804300361aec29687790dce28442a2907923662fbc2c684df09821d043ce859d0582253ca9483670f1e21cc44b8e1b02be340a0d4c0250132020407880ef1f66010c35d852d0ef21b9c28882a300da06a443682c10e12284450d877723663fe484c829911420e44236836700624a32012c09901021de437380250202036407e82010546082c03682a314322554018808c841731c4445870884030264040802501b203f408090ad0402026443680810a5a01143bc878f0c9a3a6c516887308bd08060128113013221b410582c10102036407e81010d7614b43bc86e704021c2438286b3054221c42b8848713d213148d988a12131080643686bb0dce28445f780250132020406c80fd04160b044368a11104241e42a2858d0f363edcaae82008d670094089809910da082c160808101b203f435d852d0ef21b9c3848705054221c424384c5114222e43598a1f250e117a262c045125a41f4427879084170264040802501b203f407280e302021aec29687790dce3cac0d48a21144e287c43690ad12d6493450985710ae61c143268a0909c616349438fb70f3a1edc3da8cb92986082c7dc40258132020429687790dce009415d80eb01fa06a44368f2b1442287c5098709054225ac8e6809910da03f435d87790dce2824aac886d0e120a74382858d007e1e743db80b12986069c7dc81b883531b9c151806d052e3fe44d18a111452409a012c0990102009407a863f0dce1de407e81a9098a1ecc2c686990e120a7415189cd807e4882262c099010218fc29d84e309fa362c1608d2b03e506a604c802501ea131407ec50b0a221434a4c803f01fa12940d444c5898a1a6c2a2c4e30a89131650891b31e561314160802d007e07cc39dc06d22d513162528099010218fc29d8f2b0c22184c30584fd058213240f381f30cfe131401540258132020429687790dce01a401080110046009428280e900e21444151873b11161c2450887771ff20a5c29d82c10bf2180c303945d12df00c48b5488b8d3216323bbc2a30a221b9c5088a1923663fe44aa923b0d66464414c88a1072211a42439373091d1cee038877928dd19e60dc824e8a3f19242bb4211896e062a04cc0990ef214bc28f82110a1a25bc0e489cd1d62149c0388d2b28e2403a2a2ca11142a41e48e6946708a9145e022884714a9128e1ed829d0a2d088628890b08423128c10882210eed128e35d852f09c20844025854508a9116e34c887927310846110851f09c2116c10884a32986278c7ed898c89471a64297879d28ee2a6a108c45b0d32147c7d98221008a14bc35d809909c21de43738b9f03e61e744c98a0913ca28842e5874104220aec4f1807101e9116e2c682218a3e14bc04c84e10ef21c6427893410442116c2518b070e7600fc44590f10cf2014c32481f50316287476c488b8a5e34b42d089e72ad625f4ab9473b8a3e116c251934109e214bc3bc85111115116e11084f10a3e13843bc86e708b63ecc39d859d0b3e28ac22a80071536530c099914313c6295a54dc6990f3a515a515c2210a5e1aec2a2c7790dce15124f1c10914551cee29786bb09ae15168258a211659116e11085a10582116a110c51f0a5e1aec27086e70a8a016c34c89e32132228454d8d2d009616844ef80e70e7618dc11085b88e771a6435d86e70e76452a54dc52f0ef21aec37384e10a3e151402d869913c61d0415d93410e3202647d981f301ea029c008802300f201c429d85110bf2180c30386370a5251742cf8eba93c714bc35d8a21143e412c26b8d2d0b3a40243ce936a8a8b4d0428f852f0d76026427087790a8a0aec9398f2b1442412c696948a8a8b03ec0f381f3031230c204cc0990a3f14cc27087791e961aec373904b14423fb210ac1d30a89026610a850b020213843bc8099144e493454d4099ab0a08544f180990202) (ReplayFast.packedGroup 6 0x15542b388751cbe127602d8e4a88b701142cc90ab0a721dba1e8c84b0ad615a42ab8e491cda397443a805a833305541ca820305961e1424e82ef05ea27ac1e8845b053e2d3c3bb819f0332091a22dc45b072a3dbc3da88970aca154c5bf81c91701116e1ca8b5b170a0a7c44b43d185ea0bbc0aa839504060b2c3c283d10aaa15ac2b3845b053e3dbc44b8e35039238b244bc0710eee067c0cc80c701e9116e1ca86ed1a9e349422d81c900b61ddc82e851b0c2a225a1e8c2030596055424e82f513d60bbc3c283d1053e35542b48557115527ae11d85990a7203ea455c39504060b2c3c286ed07a20a7c6a08d231a9a1ddc0e4805b0c2a180482e889791321ca20aac39508e6080c16587850dda225c17782f509021cac2c8867720ba1dfc3b6886103920554271861d1c5a2dfc2b58e2a912f0b2c3c2827f04fa148414f809d05e2183c5c78b890abe156c5c688ab170d183e13f827d0c1e39542b0855d1cd222ac725460f84fe09f42b585690ac6394c4558e448a430aac08982fa84071e14376852108e60e5410182eb05d20b9c04e829f0c1e20c42c88e210ac63892418c39508e609fc13e8f6f1062186c022859909f613aca088e1e906315542b585671cbe0724725461b9cd215a42ab8e4903923972307c39508e61bb45478b7d14aa50442c88599a10a0112101c52108e60afc13f827d04f609ac10191ed05e20bbc0828b628407148415f87850406166414f8105169916661ca82bf0b3235d45b0856b0ac6155c3da8d6f13c635c22ccc2bf0dda0e04a0887770b2243ac30a86010c1e184c03981991ede02c400b859922b2229432f85310a7a369a101c521072a11cc15f878505ea342c6b6829f28221ddc30082028b23120443283af0c020552290c59114321bb4154878512e60afc4f5852109021cac449877f0c7a080c17d8401016d080e08d82f50c9a11e410145218dda1e1415f82a912e616444f58a6f1432148430d810102360bd4509864d08f2362446382038406360230dc2fb092a0744326810716822d9c3db8a1c8b2329bc50c86ed05521e144b982bf05d629c40228897020e3c7c418861b0b223dba538c2e905d61bb4154878512e629c444b4a6f94321bb43c288a1114a1b143b5939505d60ba45378a5514e3041c33c4a6f808a18c4332883094331bb4154878512e60afc50c82eb05d2041444b88a1114a1b149ca8a55008a18c432e90851126120252aca5511d623b45c64a55977e23bc5c7489785d20bac3c286ed04fe09ec5478897109622743b3876315362efc5d98a7114de24042a38bc7175221543fc8a54953709fc13d88ff120629ac5368bc1176221543fc85490d261c845d3489785d609fc13d80451056217444b8bc70ece42ac5da854917552a3e5c98b8f0ece2e2c2a98549171a2e2452bd0ab008929563908692945b2b7c5168e7111d639aa516c8e711ca39a2515c79d24f9286637682a90f0a25cc15f827f04f604144f5852d14261b143b5863d145628643fc885d008a28b455c8ab716421a4a516c6ed0f0a1dac3268495145a240c47d8abd157636cc349872120ba143c6cd4a2d95522aac6c180bb0aca244c6be4a2b9056011451582f5092a19345b34a2b9456360447e8d829457240447f8da894332dac6d882f51b0a240c47c8dab1b6e4af40224a1384fe09ec4528855104a2dac6d88db905ea18f46c2865f11f221846db49eb84fe09ec3b686c510aa20942988da293c7495402249738d4e4a6a493c1c920b9248666b8cf1120633ca48bc1d32265227644e82eb05d20bb44208b92913b36bc5b782f905ea36d44818d88912f09fc13d885d10562f341758db890a312041fa80b6906301148428f1e8f6f190431f876e87a311cc1e8849d1b020bec380c2bf02250f461ca811b07a21ed46d48e37058210e43bb819f19f10f4608d870107a21ed63bd83950f1e1bb43bb86150c0201cc0cf819902aa031c7b780f5057e2d9c2ab85691b3e1e460e48d8e8f1f2e0c2ab85630ad238cc7188e2b0ef307247b747778dda0ebc43288690efe1ca21e8c3951aaa384c71b8381061a37941e883cf1df232ac43281b3075d1c063be82a11aa9179e29885e68cb31844303853d0edd17d615f8db28b8b410c1b18322885718fc29e861301790dbe2fc85fd0a790b961b4837525b60dba110c6090759084e32e8044840304ac256897302d50266288850d15250066100852d003202643bc86bb0a7e139c109810101be03f42b889e913d641e496884db0002001c11092b12159088600c86bb040214b4273821302021de404c853f01be03f42b889e920f2135c2cf859d23664264795862d01c610ac32482e50a7618c474d8ce305f210fc3c886dd135d084e215801909ce080404c870104421924172853b0c7e18c46718b9b04263922172c0190c92080404c87790c0a17f427e82031cfa3a6c288850d05c910ae00c84e7040220c43bb4221803208043c782210c8a18c432c89170a76182c27e85950032139c100853f0d7614b404c877919363e842b6804b13d2078483c932f085508863c7801909ce080429f86bb0a5a02643da853b0c1613f403c8221193639f42e284d71cf6412c2dc8a211f6607842fa8f2a8b8b167c2e288351d010886100801909ce14fc35d8221295632b2110c69900321de437389df132e284c9db822105c9)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c3aa807f01d60bc415180eb0efa3452178c11b058f1df432681991b5102fe05f8701017e0bd403f80eb05460afc04e8479022d02fe078875500fe03ac3be813d14ae02fa09ec27f04fa469c15f89cd0a1a13d42718e7e817f03ac27e926f01d61df403f80f10ece1d5417d852d057e01c405f84950c9a35541448e3707ce02c4163803e817f21dc150813d1ab501fe07582f105e60bbc1e880bf00fe0a9c43b877d171e39cc307813d90c249ea05fc3d105ce0bbc17980bf01d501fe03f83d105de0bcc17880eb027a212c2e1877d1ce639a443985670939170e17880eb00fe0f4417782f3061513de30886f50cbe1b143b6413d85e20afc075807f07a20bbc17980f1027a0c2e3be8b8f1cbe1554734413d8a6e14443be84f71ca901fe1e882ef05e603ac03f813d054e21dc185877d1ce50c2e4308ace827b0b9c17782f301e203ac13f827d06160afc05fc77d1b0501fe07586e907a20b9c17782f1053a22842e1806f20920afc4ce8fc91afe2d8c4df80c3017e111c6598395054e040c11a8c6917ea01fc09e893c8b87011413f827d081313e404043d185ce0bcc178829d01e203ac13f827d08f211cc15386e900da0f4415f841b084e0a644ce90370812011418580fb1e6a0782185c0450a6e139c288830b0efa13e473f440988e60f4420d847905de0bcc17885c30812093a2e1c5c307e2093a2e1c5c31c6e23e471d45c391f6240c71f441d8c8218f407d43f388e611e443084090cbe190412543d188e611e417782f10cca218420483f307a2197a1f9c4730cca0fcc2e188ff12060b9c20e8dab1ae6200c20c8d66883b11cc33283f310c2170c47f80eb0dd20a74153806d052e267481b82e7008a187444a8667083a0e6479a91648ccf1f3c6bb46658b8623fc47c890308e611e4173827f04f636b46db804510b6200c6b58423083232ec6bc823507d62ff22e1c0eb08e61ba414e82a700da0a5c7fc8a1105ce0bcc1788b690b86199c6d9866511f6197c3198da88ccf0a7443884090e16020c636466581e2170c07584730dd20a74153806d052e3fe45088c7105e60b9c55e8abb05e236cc43988f50f421ab42c68db10176200c8978d69196e10646ba8bfb033e0ecc0c391648b8711cc17382f301e203ac13d826b10d2219c43088c11aea36cc20c839910e635a419d8ac106fa04ca22dc2a303710fd623c8d251ab6107447d8cb1046a35521e8c6410c66092a101c8610821055623c8473037103c600c80eb84fe09ac0aa88a705821dec1fa820308b6181c30483d105d60ba417682df1796435458f8b1d08f207a46828423083a387472083b3062a170c31880eb01e23bec015856709763a9a2e1c2c1114e14bc3af43d182aa229c16083f50406116c3bd827f04d636d48cd871b21aa36ec47d8daf0c6218d42e1420387ea19940aa877b0582229c13f826b0cce34646da8d9d23360be410190d507a22dba333c3f50cca05543bd88a704d60bac17482ed179643547638d5d08f211cc0428f1e88b709fc3bd845b0f661d7a22dc45b0b3222742aa8efb05da36ba22dc45b05d60bb45e5854b1d8d116e6da8d9d05f2152c5b743f582aa116c46a86110a7605541fa845b11aa2184332848105da09fc8cd82031a361cbc82e827d09ea2762332c15504fe09f413d826b242a0bbc173820288b70fd40aa877b05821904319863d0b86116c17582e705be54ac29792211a9e2ecc0428eb08b8705543bd82c1114e09fc33243f582aa1dec16088a704fe0fd4320863d0b8619968cd82ed05f2080c07d89d909c2498a2e1c3f50c7a190452b8155099a1dec160845b05d214bc6798e5f1f36108c4018e0c88b71dec6d48cb71b4219348978533022d0fd652b81550ef6170c68d88d50bfe184443083f508b60bac17482e710961ca482e8525106210440dc864d08f239a222dc1550ef60b046ba8da91b660e5432688fb092a360a1fac15511aa218443386110bfe346c2e18a57099a0b0413f871f23360bb438b820308222afc1fa84790372149425286930ffe14ec2978da31202367a1facd811556361c34988f30ffe36121e8c08508f23c7a1e5c8611132016a101c39508e60b044538d891ada50442e141558f0a080c165815505520f4417a849507ea066432686ed12e609fc13e827b0cca2efc5368b5916ce29ac5e0828910aa0f2c5c1845b10a2138c7b746658f0a080c165815505520f4417a849507ea066432686ed12e609fc13e827b021219942b185690aae116c42a8e9d1d821de476d445b8dda25cc362845b0ed61ca4240867b0cfa19fc2d28e9d1b1e350440182890f1e0f8c1f38dd508fe4512332c2f504fe09ec6d48d5516263bdc14488551c6e1b141f183e70ed6379423f87f9100645121fac1990c9a1bb44b988250d8a1db41fa81090a4236a46aa82891c6e0fa41f18ef90f723792290c6ed12e62094478856908b61ca44938e9e88b701c41f484010f1e02dc05883990e42005ca0c43f5977e2d645b388f105122f0c1f48b8287a31bb40aa82a90f0a25cc10182cb0a420bec08081170c9a11e404e81991cd22b646c08ad70512388c1e58e6b11e23dec1fa81ab191d0f2e16587850dda09fc13d88550d8a1dac3b683cb0ff22c8405d4199808a199c2fc866482ab080c165878508e605540cc8521053e0274178872508b6212c1e88e691ce6) (ReplayFast.packedGroup 6 0x12746c481b9114a02fc36284ff027a14c46bf413d893a278c8ca824a81871df409e8d8305d62e3c08381b9017e030c135c9e3049d030e3be8b8f1cbe0c2c06185990c6a336a09ec2e907cd032617880c500de0afc07586e90efa11cc43b82a1072a423482486990d363fe42c789b114220f744eb81ad0a160322062c0eb027a0bdc17980c508e6085e150809c818b04f41788071022603ac374827f04fa09ec13580c5042e06e445e803f0792490a10bc0f105e2044c1658071042e03e429c80f5018a04f417982f700fe11e43268199093a02747378e6d0512229421d8e231bee067c43281fd0766450a10bc13d05e60bdc178811301e20b2c03f80c71f6606e40c2864d03321ada062c13d05ee0bc4078807f01d609fc13e8873018a085c04040c5822614e402d87f5058e0a9c2cc819901890b1e47088fb1c9d0a9e75088e31c9104f607882cb01d61df403f876f0a720a9c09e84950c9a06641638efb114a10d421f86c51c6e33e43b583e9033e1bcc77c81fd076621cc8b2413d854e0bbc07882cb05e2044c075877d10ee0a841ca8d5b1a2a34949bf862702790a9e178811301e20b2c075877d05f60a9c2398877072a38945c78e732a12183a178c0f101d60bc415182cb0a221df403f86e905ea0404084946f064226747fc90371422275c1bf870b092a1ab41d882f30ede14dc02d9497001e004407a81cb109207821d8c511013a23ec4718d591a9601ec022432180da1ba426a8299052e125420d8435013a0bcc73a42f580da03ac15185110efa0bd4019909318e10bd619080f101d60bc415182cb00fe0bd41d8876f0efe14dc1e89496864301b407586e905461444016808d129a255c7fc8a1b05320dfc19043d18a5a14443be84e100b615c48db837e87630bdc17982f9013a10a45af42f581d61ba4151851114c50bc607582e78a22041437482bf0546298a0c9cec111d63b2a064c0eb10ee11cc37482bf05420e548248ff913620f740d3866105de0b9c6b6937f1b0d03160dc80bf854e02da03fc0c90c3203140c980bf00fe03ac3be851114920be41518d4516aa15546a340c9818a064c06482bb017e01fc07582bf05460bc408b841d0a2235145aa85550426351a178c0eb03260a8c062807f05e219342888d46818b064c06482bb017e01fc07880eb018a11e432681990c4214a410182f7054634ca101c60509ed03160c980eb040603142ff86110a51080e06482bf022d031610182f50326032415d80bf00fe03c407580c505f61d3c1d88527094a0aec15f80fb0102078420e80f90972197c01186931eb6260c3d040c58326032415d80bf00fe031407542f58326032415d80bf00fe03ac10182f505f6031624a8877054a354c5ae80c501f607741ca83af1a510bd60c980c9057602fc07880eb04fe09f41d88527057e03ec04081e1083a12e432f84f91ee6260c2c642038a16064c06482bb00fe03c407588710c4e225444d849505f61df429386e9054601b43a783b10e1643d42958a108327032415d80bf00fe03ac15f8071022603ec07c841d001e3ecc06380b502aa064c31481fd0372116c11988770c3a34e2064c0bf00fe03c407583d101920bd42e1866702361df452b86650542125410182fb04961d3c1d886410cbe15442088415033e19fc1d98873067519fe6d28b6d0aaa36b22a8c627112a1e842a88a6714ca2d8c5b3869312021f345b545518f4209fc13e867f15722adc6cf86930aa21ab427a8d8e8cff15542b38ab3156a16946c6466781d601fc05f83d101920bd42e1877d14ae0a8c332cd111a2a344c17c85551699170e330877d0a22170a330c11b016d170e6878d9b05460be405b42f581920f4403f80eb0dd2116c17a850b0c52170c43b8d170c3b218444d45c3834e06e4036803127e5116e150845a85eb032405f807f1a22343c2e18d0b05ea152c5a645c381d614440aa40c980fe03c407582cb0dd201bc2e18473019218740d38155054600c414b89a112aa45a4044461d819204a42e1847301e20b2c03780eb0dd20ba4175807f08fe0a8c14b899d040618740d083b30266011c4ac461d88e61044205861d0d321f5a30ec8710dd201bc151877d2119080e43482028193170c23980eb01e21ba416582e905d601fc064920b248241241c882a302aa02dc20883f590c2531a064c5c307a203ac06482a302aa0bac174807f016e295c12740c98b8603c416582e905d60f4406489a112aa01bc12281a702aa00c408280888193170c23982ed05d20f4403f86410192197c4348861082208d41fa890311f2355a064c64103963f244df85c308e603c413f827b059601bc07586e90ec61d7417682e905d60f4405f807f118203241cc942d069e076c1d98a9d1a4a2a7c48188f911fe348c6948d27008a1fe442e87cd0d2503260e58ff9142226847f890430c3a02f48a1916506460c7c024869910e60fbc1f6870d18ca142c05b808301911876300819f0326104420588950675170e174807f013a0bb417482eb07a202fc03f80eb05420a8c0dc80b714ae0c2a1e8c0bf01d611e41e882eb05d20bb40cc830a87a311e41e8849d8c9a06646c043d181d60bdc16342f18cc2011205fc07f01e203ac3aa8767017e0bc417d83d107cf0b1c24a43d181e202fc3b3807f01d621dc15083951a2e3424430889b0c020eba178c0bf01e2)) (q (ReplayFast.packedGroup 6 0x23b447288df19b233ec67e872111320fa43498cd10ffa10c4666413d83a607c454c8cff11ca237c67d8cfd0e421a4c7ad87fd069e333207bcf6320ba0d3c82f80ba819f0afc6c740c980b213f4064863d0a79032615f805d00920164064877d11d623f447b8565019e03dc0ce8d950eca04f20cec52d03923dbc637904d1ee904f63be86ed0aca240c2b588f711d6012432684fd0a5a01fc57c8eab17422bdc7278721046e1a4c674886303a60a9c133813c81ef016c75587cf1d51033e02e80c90efa1bb42b288fd11d6191c02c852d00fe1b143b580f7019e016c41c8ea881ef072c0e980f6819f1594481856b11ee23f4475877d009209fc067839112ba440c8e6904b1466270c12584488193191c02e80c90cb236d445288e111ce1b146d98db10ed6189c5a888388193016427e91950192239c47088ef114a191c03f80f703a6336c6818d011086126c1f48cd30862241c66740f78b62242a064c05909fa01fc29e863f0c6e34140e9890a818b126c0dc405d8a7e016606288a100b200643bd8533058a1d145138ff124c6012427084e31eea4e3a02cc0c5019201643be86ed00ba1b1446082bf0eda14c407b819d1c660b2c401826b1c1610bc67842cb96062c147ac8f9b1db623c476e862711321c841fd86931eb6377440682ff1c1509ae3628b030dda2c147ac8e330ff2200c3498e0b0e461c8420c8edd1cba21d41c6899b046e2ec48b4839906450676362877d0dda228432388fd11ee15ac48185650092067413f80cf12ba440c8e6904b1466270c224824b09561e8441c93651419092e125834f0afa3d8a125c0f109b61e7417f86690f7906760e581d30b6244cc401880d16162c347468bb500ca169207bc0c9018a016402e86c5057e1df43768531118e230445080f704d6072c0ce864711fa23dc10385b12266200c7cd82a71dcd0676135805d0192031445080590efa1bb436288c7057e14c407b88c116062c147ac819d049639747cd84231006382a125c2a71dba21d41f2824a854f189c44c83e884d70e4406480c500b20afc29888a104fe2c14581826a84ff15ac48190d7019d09ae06480590efa1bb402e86c5018a0afc29888a1118e03dc7ac819d23ea33c2125c79d0efa1ca476e905d11e2076e271927c833b1df47ad904322861c8422b819d1dba23e443a83e31cb90676326864711ee15ac481824b270903de1c881d3008e07c45258a971eb233c407b88f71eb61c8467a40f7869e04bc3ce92e6817b0d3c562405d80b20314064805d017a14c40ed865f0c2a218407b81ff033a23dc2b5890304972edc11b8e62833b3b7447c88f11cba3b6c11b838d1efe2b8c2f840f781ee076c32f886110ce1df437688a100921af40ce859d09be3e2c521845d0d4e092c47e88f70ad615947738bb7100a3a3a125cb03160a38cc34984330ec6367a0cec049114201fc0ce41db914201fc3208639009203dc0cec13d1c6610cc89989071b3d04f635e877d0dda23f42b2913318de0d347c58a430fde1e643cd879f0d4e43ac099836902f62b0400f80510d261b047b640f7809233c42b585650183478c8268c6e817b074c29880bd0c8218e42d38cee817b074c32f861510c202f467a88f719e1017602c80c511420324434865f0c8218e402e81d306aa14c403f8cf11242332447b838509360fa467a405d8a620e443be850b00fe03dc6788ecf03a244cc1a6805d1ede195425889e7020203044e2824702aa110a02ec10500ba2ec207bc0490722240c2b2913318de0d344f389c511b9016606280c900fe14c476c864d00b204f407b88690cbe1824320863902fa3b440ce810517660176090826f050201741bc831529b50676618819d075a06e415f82491b420e14526419d80fe0d641868ddf028632940aa81b90936397a09ec1d30b4e33cc7688641113e197a07bce350092193445080f719e6190432f886710c23b8c47d8e5f046e2ecc2b38399057e31bc0998a0d138a279a07bce3500fe10cc2178da1120e383202cc0c90a623b6432380c500fe0afc6d0875d00b204f407b83991c6903de03f853101923b6432382bf1b4203143ae80590c9a04f42d8819d01ee44ca0ceced900fe0d844018f9b1dc2126c1f488f31dc504f62d886c51612089c7ad9143177a04cca6486ab0d42210c0bf826100a20a1a07bc1db237d03c6821914302660c8a02cc0c50a621b1415f8da10eba231c5838b0901923b6403f81d319e602f43008613033e06740cd8e3500b200ac0788399007a00e401f8f5b20860c8c1ad84e301ed03c6294852500bf0e647b1405984c2016402e805f1766159c74540c58192031407885311db23b9432388a511c2239c3628ee31dc23f94880862710721bcc44a40f180fe1df47f286c50d8222942988edf11fa23dc4818ee91dd639941c6885509362242075c5311db10326022859914ae030e31a862f01860316453877b0a663b92061c76f00fe14c405f86c51fca44043be868919e640cc16a81d305c902fe452859f1dad01fe13e827f01d601fc3be82f1018a0324061847902aa046c05f80f1027a092c022853109ce13e4745424b8a623b644778ee4827b11bc13540f185e2030c23c811b0192055405f846f018a0afc176826b08de09fc13e824f008a14c427384f91b19030e17880c901e2031415f807f01d6030c17b82ed05f2) (ReplayFast.packedGroup 6 0x25402e8059012e153405a86470c9a01fc0398e7f1d62159c5d4853f06de138c08c80ad01863b1c4708ec5112a03aa061c63d0cbe1d9c2d88d9b127e200c7039133084208dc72a407380ea01ca056c1d308560f8203ac097016a025402e80590a9a156429f8e8a80e7025c05a809500ba01642a685591d1601cc43a8ea50c46046444c4073812a01742ac8097016a193402c80750c4601cc061850f037101d675288730dda12041c18a7680e7025c05a809500ba01642a685591d16191c03f86230186143428786ed110a0afc3968d910e561d943b3867b015a3a9c05c88a500ea01cca5782d504be40ca061c09500ba158405a80970ab22e7402c807f018603ae16d938e8187025c05a809500ba01642a685591d16046444a4097816a025402e864700b2025c00c80eb033a04f413080c30a8e188c2f185f1112a3b844128f3e8187016405a80eb018509860758097016a025402e864700b2064c061419d8c8e23cc43981930be23b0a0c9c50d0b1904f677185471d8903ae04b8019016a025402e864700b621cc1b78119112a03ac78387670be903ae47385f11e05025e27080970dca1bb445380cf8a660b149534097816a025402e805900fe033c04b80c30392016c82e836f02321cac44c872d020a01845d4409780fe016404a805d016a033c2b080eb0392016c82e853f06de1cac08c88990e5a0ffc03082bf14aa025a08cc6070c2214f2075c09500ba151c2b080b500b201fc5d9806502420b8403f806502420164075872d1e3613d2075c0b500fe11cc72f8c4f0935033e2408f0914ee0724061850f0a8e1cb443a8ee2818714c475840b5812a017402c877d0ef6157c47b85650aa61bb405a8a771d06072475a40b580b2025402e855f11d623f447b89030aca154c05a80c30ef61df43768885019e39145688ad31cae396c728863d0ec2197c4898492819f1df402c809500ba157c47588fd11ee240c2b28553016a030c442877b16221bb42b5864d07fe124439586a120ba198c11b80cf10aa03ac7428cdd1002200c48b40eb80b2025402e855f0ad61df482e86630d42217a067ce8112263aca061c07f0186126c1c681931d923a041e58eb2818739647228e5b0796394205ac77b0efa1bb404a805d0aca23dc47e855f00b202d448188f711fa23ac2af807f0c4621ec7648c571d9902d64498ec91d062b0c3934095808a025469b409796d21d9c5e54095808a18cc31880c280bb016403f805d057e02542398097014a126c13682d51b3e15246cc40a59cba1524729409788e60afc03f8da91cd20b54136849a812b0afc03f805900ba04f40ce80950e5a1df476c8b151d7e36a42a5850d05aa033c01f818b04c2025c015409580b2017404a85311d5d025602e80950efa03aa04ac05900fe017409e8095016e03ac3bd85490ab61bb4744872b00ca3c6c27a905c812b01fc02c805d027a06e408380cf024a029404a807f050200e405a80b90232055425085311cb904f608280cf024201942988eaf1db2156c74440cf977e2ec42a48ba680bb01741ca82ea80bb033c09e805d0efa01643968f1f090202dc23c810708022e32175c0cf027a01743bd877d00b21e3c175872d10a10bae03782bf0dda01642c8829d05263fe44d882e50d1e3c22172d41110ca269c1d740cf827a01743be877b0dda14b402c8101019e0b8682e872b057e0a743968049072a0b82067c05d0ef60724172855b05d63a843b380ce85d701fc47688e511be392474e8e9f071a128424d823707d2338c21b8e2a85cb072402c84e31cf904f602e877d00b201fc082813d174e04840328e7d09c60b6e82e8060827b041402e877d0ef61bb403f819d00b2156c28784a520ba29dc39580611736016c1b7813d07fe17a444c80bb0d261d9432c413d971a2954239884107e610143b38f63065a0afc6b140c980fe126c1ff409985020a14277885d10562f0202ec05900fe3afc02e85110a1e041482e8bbf00c3048403080650991017603f805d058a0b6c6d4405d80b23afc58a807f033a49243b38efb05aa09b412f82611c2610f421282e519f239a430286130a0a07fc24d823701323c7a02cc05913c60174064813d05d61d9c92442eb827a032402c89e31df6492409e805913c6032427e82e51c2601fc48342e5887a465467c413d8192017402c89e300fe1df409e88a505ca1d9c16a826f05d63dbc0e484e31d410bae082812117890ba62f2858d104a3bfa172c13d00ba1df403f805913c603240ce82bf0597229455c8daf0c7a197c4338861017636b435386a111f223c46c08dab071a21520cec253057e0b5455b413d80ba1df437680c900b2278c27e852d00fe1b14024853d0c7a18fc31b876b027a099c13f819d054f094c16a427f894a07242718af084cf410c9ef419d80b2278c064877d00ba1bb4362836f09fa14f4303863d0c7e45640ce86370c12099c1a6843d085e108c8198e3d1cde19ec1d6826b87d22a8a133c77d00ba45643ce80590dda1b1427e853d0c7a18dc133869322c6417441181da84cf016427e853d0c7a03244f1826704d6237c4788e190ffa3bfa135ce171e021ff44728efc84cf01644f180c90efa017437686c506de13f429e86070c7a18fc8ac819d0ed601fc44c8267120e3862133c8ed11ca10dc12587fd1cd60fa471c424b9be20fa46fb419d99fe))) (q (q (ReplayFast.packedGroup 6 0x9bc027811514f218cc0f4862f01f6439405f80210f4205ec16b85a10d8a039c8b1407580ea020c69d808081071b844b04075905634ec034c08109e201a427c86df0daa3b843be877b0dda3f9452b8633257a29da034cb0b161a02040cc8115176a01a425b8eb30ac6144404280831dc23544653871d0c3e0904773865d1cc2238c3198ee880d3066408a804f00e24ebc54981e90b31016603f80590a62012403a8097016a1e5c3ca8069008a066441584e7015a3a3427c84f104de0a040328bb5020a3dbc78f847309360afc16a8d84815b139c429885d05020e2c27c8c1b1ba20cb40a183311ec64e440dc8c9680d302d404b80750a6201a4323882b09ce3b6c4b08e8880d301fc02c80b50f2a1e5c04b8075009214c43ba80c109c20674056811909de00fc7b785e30be21624090872d057e07fc0808125037202e403480cd12ba43648258be318de3d8a0ffcf1f0c9a16ea090c04908e621d4090882518de24144f28a6082433dbc82e86ed1ec63cfc1cc8be31132267c39741198182138404b80490a620462056c0c109c202d404b853102421a748cf91e1015a4dba090c105033a030403f8059016a1e5403a853109de04845dc8757057e2d920cec07f00b202d43cb87950dda228403a88a50d8a1dcc06085e30be2241c40d40c180fe016405a87970f2a025c060819d009214c4082806b0062076c7b1812d16ae030c228895b0872032a0edc4e31f524e420cec0490a624e3c2718119806e122c0378a3e818301d403f8059016a1e543cb8097009214c445286bd104a1e6ca7f859d127e21541c68281070e03049c7869d09c64472060c10502422ee45c58b790eae10845b240b5812e012429880590dbe1b7405a84e7008a030445286bd104a1e6ca7f80eb8b3a24fa060c0b509ce011427180590dba1b7c1388285012e01d4298807f02320304090938f0b12006443980eb1dba3b9c4738eeb0eae0afc6d24119816a139c02284e300b21b7c138809700ea14c40828567271e162400c88731dba03ae1d4889481832ec45da88e70ab223cc5dc8ba3176e0fd438d40b580ea016436f86dd0506025c298807f1d1a20ac0228e8911e624047478e47093610041fd9173192d025e03a853100b201fc15f80c100321e5c05a86df01d61d5c3a582a70fea2bac04b8e9081d714c43fa8d8c81830afc03a853100b201fc0608795078a2764138828308e6126c16e8d7e81831a9c15f80750a6201643c086ed016a03043ab8ab3156a456485c86930732219c6b8865f0c1246fa060c0590a6201d415f80b500fe1dcc15380c100ba129458784e315d61c640228839160a239c58640c180ea012429888a50d7a2c3c85c83510f3e383c7c7825f0b3a167c1bc804505022134979893e816b1b143a9874f114a369a04bc8a500b901d615f853f00b201d43c086dd0eb21d5408c836f012e21cc44a8db71b7620ac47380451b59025e29f805900ea1b7c3ac875500fe025c45287f51b29025e3ac87490ea21fd4060407580b214fc3ac87490eaa1d4403f8797012e01d405a805b057e030427385b1131d03065568aaf00b902d605a81d1039601d403f80590f2e025c09e853f0eb21d243aa875102321dd415f806f01d601142d8938522660e6406083b3154e35cc6bd88e111ce35e46bb87150ffa1a4a09ec609134d03ae08c836f0a62191c41584e701d604f42ba906b0bcd04f608081051e3e278c3c88f6e81d721d444c8d931b6e439c6d640b580ea01fc02c8797012e14fc3aa8751009214c43ba80b50c8e20ac2738fe312ba41a48258a3313d253147e785750ada16743348101020e0414285826725763c7a05ac07500fe01643cb80970a7e1d543a880450b62099c1cc80b5069a44cc31f853d0c2607fc27e80590a7e1d643aa8119057e0ecc6b98d7b1ade23bc2b08d6d046e2d82060c2bf07662a9205ac531009214fc3a88755016a208c2d88267018217c4061d38f00d600c440c812d295103063ce81da816b16c4133881b069a20644af89aa80eb01fc02c8797012e14fc3aa80490a62229435e8075104a1e6ca7f859d0b3e011405680b50c7e14f427e80c31d963bfc2ac85610181030e298804900b201fc3cb8097114a01d43cd86bd104a53fc2cf853f0eaa167405680b50c7e01143ac877510aa0e341c385f1018603ac52f8daf1c32108448440eb8a7a182c30985310092016404b88a500ea1e6c35e882529fe167429f87550232030c4d58a351e7a05fc007956d0d3a138c16387ba818714c4024895e816b20946838855070e44ca056c0490f361af4452882529fe167c022859d039644cc1a68f5714863e2c63784e124f224fa03ac53f0eb21d243aa8751009214c402d86a7016a02b403a938f21ea00c4096810500d6250422889ab08664dc203ac4e300e902d602d86bd009214c431f853d094e42e41a8879f1f1e16742cf80450b1a138c49f8af70e6d02b602d853f0eaa1fd4674409780b214fc3ac875503a610ac04b88a5057e32f204bc0490a6207c421581d300b214fc3ac807f012e01cc7b181c909c60afc65a40978e921d4402d805d094a138c54a40958c6619742ff865e80eb0afc6ca40738f3a3f4a02ec7a122b21a4c36b879680b3025402e864700e616342718097012a017402c80730a9a02d473f8e8b193601d43768b111e120b941ca8e2c80e7) (ReplayFast.packedGroup 6 0xd441cc91591c460cb46e68345068e0fac1f786ab0e51008e021864d003a011403f80630712127c1c2802317fe017c6028a87151230fc1a8877b065a4562031c01d04ea0a0c14080430c9a11e40228e6915b22b5c3bd86ed00c637dc042838b145a39ac73788f102fa3dec430865f0b622ef48ac9365127e0e6433d84f5096e0d2471183eb0e5502160228df7071e210c45283511cde01a622b817d2891018e23c801d008a1934734827505060a04021807f11b60e1c1b08399145a39ac4128e231cde23c44348f7b0cbe088444840238086193423c801d008a01fc1c4849f071a0e1402f80231c26385447883990496385a011c043071201fc24f838500be0e3400e828305021934022805906a22a842d881f5127e206c01184f5096e346c3bd858d0b1217a49b2405f8266115c7cc86890cf609aa021c64d08f20074022805900fe1df473484a107120a04141838d070a3bdc61f818500463a6c49f84e30b1a20942d840239f66011461f8de509ea050c65585e30b1212dc4c0817f0386062a00ec05900fe191c021852d010200743be80232262017c0cc8189187d017e02c801d00d20a8c031807f008614b402f808080f71b542f6406980b242b40388023003a1df4021852d010201a404286df00f6439406381b9030e0a845f9407b80b2010c2968081010a1b7c8568023003a1df432381e900f602dc2cc9264810b016403180430a5a1022034c05900c60074021852d010201a437b84f880d3016485680630046010c296801d0efa020432381b900d21b7c93280850a5a020436f8187165609142a581e90b3230aa042d0ad00e208eca9585a1043a16640c3862f187101a6038808109f600fc25b821c80c7008c03f8059008614b400e877d0102191c13b8285009e018c032879700d201c4a8981e900f602cc2cc81870e6901ee11a8155046639a2034c2a3057214445344023803a1df4021852d00b201fc0118277050a1e5c03490f10a220a8c15c85be80d301fc00e82850f2e0164021852d01020194140847903321284185402380b2010c296808100d2008c27c406980fe0164021852d003a020487882a300bf13e4288877d0c8e09e436f82b91a9201ec6aa402380b2010c29680810dbe0a0c00e877d0c8e01fc23c8199094239a200ec059008614b404087190c8e01fc02f801d01ce167427880830b3e16848ac84ab127620ec0bd858f255e07d432e401d80be1bb402c80430a5a020438c864700d202143a780bf003a025458b859f1dde18e432f8867012e2a2a00ec059008614b404084f1017e01a402f80850eae1d3c02c80430a5a020436f86ed0e32191c82e8f63073200747d984f900ca03ec0f081990169007602c80430a5a020438c8647069e0074349880b101a1684708401d803a008c82780ff01f2066411c40bf80d2017c042875700b2010c29680810dbe20ac41494890cae13e2042c059008614b404080690dbe017c3768719010a20ac41486a722b2522449d87a10d8a3d6c8b1917509e20164021852d010202fc97c90e4817f094c41586470c7605d453c837716360e144748ad6810b0164021852d010201a436f805f0dda1c6432380850d8a1dcc16884f109f241747b18281009e018c0328399016a066405f91750d260ddc0118af2817f066402c80430a5a020438c86910f5602fc07681dd0276078205fc7a921ca008403b83b31c86335421e8df3101e0ddc0bd40b5962e38e4349886b0766067c0d190e4810b191c4528eff010a18bc32e85fb0b6d02162cf8ef480d3017c3768059008614b4040806922021b1436088a5105213e478280650aae2f32034c0690c6634da034c0690086191c77b8549010a3b02056c1a1237d025e2ff860d0b29021602c80430a5a0604040406980be1bb402c80430a5a020438c8647105620a435386c522b2231c7ad839900d223fc4788d3715922b5c58c838107d101a63238b1315961f8432e405f8a5e010e27380431056017c45286bd0f36378202fc07f00d2010c042882b0c8e139c05a8059012e13c40418edb017e13e4137828100ca02640608eff00be1d643cb8dab1ec610ec21f84291c2a33ec735837725dd017e77b80ad0efa017c71c40c18eaa3bdc2b184b71d8102fe58b805900fe0a0c36f8ef70efa1bb47b189bd073238e40568eff0ece417c07b8dab0872108467d92ef1cd502b677b807f11be28b477e849b07d1025e362882b0c8e02d402c80811d3a2bbc04b8e9b0efa1bb4056885d0db21a4c3fc87fd1d421dac70180f3087a338a056c387071a380c724842508423a843b38d8e812f20ac74e86dd0eaa1d6442e8ea11b1e0e1c21d8e02810b20ac27386470ef6021474e93571d3502163bd882b0c8e020c1e28ef68087191c2738069016a01fc0218085015a02e48ac877b0f2a025a05ccb0300b62bba05ac71915e102b63be8797012f3a6c02d8ed8810b139c32386bd0b3e20a432584d6808701a4273864700b21a8c02188370dba1b84452859f1d3602045778af11d423a4c3bd863d046202ea021c4e70c8e010c4148edb00b63a72021c6a309ce191c3d086c3010a02045778af10dc61a4c3a48503008502163d086470e32016c36f8b031db226f43be877b0dd901a602c80751a76020404284f90dc21b5403488290f4234dc319862f22c5021602c807f00ea34ec04084f10332)) (q (ReplayFast.packedGroup 6 0x16c2e58f8d1c0102b600e805d0b5e0d342ce806906d20294056852d21d6008c35e8059016a1d6c3b0865f10ce02f427184a521ea02ec3cd8e010d2a41745588a3c817b167403486bd114a008c00e80590b963e2c5218e010fee43d43368f96816b02f41a6805d0b3a029429688a5003a011405a8ea70b963a8447e84f2816b02f400e805d069a16740348171014a43ac02c88a509c6011417484a50aca159c05a8bcb0986132a05ec01d00ba16bc1a6859d00d20da40b880a5015a43ac02c802303c21af402188a50ea21d543a48759017a02fc27184a5023e43d44128e011486285c1bf878120ba21543498d071b720c5c2198e42817f43ac03f8d9519d23a1457c843308b238bc18b8692817b0d3402e859d00d20da4052801d0b5e02b43ac87550a5a016401181e10086086435e88a500fe03f405e8d950b9633a421984271f1638bc7278a43062e126c70090cf128902f602284e30ab20ba2056c8a5003a011403f80190ef6133429d84a70de213f405680b50f2a1b7435086d1217220948a640b59df63b1c2ac8ea6815b006437885fd0c2201fc02d81c9078a02b444c8a7a815b1af40218023003a016403f8add010a437470040a580b2007404bc5e301010256124824d034e4fa2042cadd0afe13bc2769017050e4854020833904b901a635e88a500b201a4296808107321384a7240698d7a22943cf87f7147a400c7c780092b01017602c802303c2010c10c834d02f64d84096802106f21e7c12f84a92b061af44528023003a011402c8e010fde016c7924043914a008c00e80590d7a010c1a6805d0b4e13044ef8f8b132e290c70087f70cda2d242c6405d80860d3402e86bd00460074452804500b207841ac8417215a01a48f98e0080d30114034859d127e313c2c6406980621e7c35e87f714863e444c240438d7a008c00e88a500b2010c0348fb300bd01a635e85a706aa13044ef8f8b0b1a265c52184e3006e1fdc33684b280bf078489981790b3a477409940438d7a008c02c804280bb1af4011801d00b221341c380439c02290c51e8f8b2006130479e8fb3280d008e042805d070a0e3403f849f0712010c01182830f2e1bb4326801d008a016402f8063012a1c5420083e900d2410c1cc8c851816050c6e4409585020254396809720ba028e7b7872e812f138c6278e9d1baa1ee474f40958212049c5e18b750f722f02034c6c50dda01148b091750b621d540408c4f094a3d8c05e869280c71a9c3d092a080bf021402e8385071a01fc24f838900460a0c3cb864d003a011402f8825112216343538c5509c6313c1a88e0280bf229470a80631dfe0d44034405d810a193423c801d008a016402f8081189e01742c685f1104a39aa042c05900fe007402284790c9a128402f8081012e01c401191310dbe2b5c56c804300ba22947378757012a3ecc10c83551bed017603f802300b2017c04091310086007402284790c9a025c03886ed0dbe397456b8ad90d8a017405184f50cae1d5c04281851825028e7b18f6f0316283c08f409782120d745c640958102195c07c84f5024e0252042c4e1008a2b5c56c8fb30b62099c3ce8097171a152c08480851ca60d347b790b724f9025e032812701ae13d404acf6f152502162a581091ca644147b7405f8c9a0074022847915ae2b64021802300b201fc29c87510eaa1d243ac8e6f093a229421d8435087e01746fb8e2319b2067c07181fd171a05b48a18109085a047a021c0230c9a11e400e804500b201fc45383c50f2a020414184a11cde18f49a340238c9a00740228023012e1dec00e80450c9a008c03f805f0942025c140849f00860164376808501020254093872d189e41747b7872a812b06144044085803a01143268023012e016404a8084812f061461f4095839e04040c29226810b008c326801d008a02140c28b28810b0074022864d004601fc02f84a1071a018c24f804300b20424396852080c70614620405f8046073c3268479003a011402c807f1cd22b6456b8cd90ef6017c29c80ef01c603a40fe8b8d0336042430d933e80bf073c66c8ad715b239a404080a51cba155c5c68065024e028c06d80e101aa00ac3db819b03f9008e021864d08f20074022805900fe3ecc01184a11cd22b6456b877b00be37dc03183991c4602145168e6b1cde23c44348f7b012a025c04080a51cba155c5c68065024e028c03880ad0055025e29c80bb0cbe203204ace6920ba1c8427180a512263922042c07f0046128423c801d008a193402f8df7008639a43bd86ed15ae2b6402c8085100e200c3fe91010ed639bc34980e514aa186c82e40859046018c02f86bd025a0632031c01d008a193423c807f0046128402f8df72286229473781331cd201647d9804300c639ac47888251ef6220432f86390c8205ea031c01d008a193423c807f0942450c4528e6f02661dec3768ad715b201647d9806302f607d432f886910ce388c56083950676215436c86d30d25018e00e80450c9a11e44528e6f0ef62b5c02c85eb100205d4040886919b21d9c16584331c45017e23c801d008a193403f8023094239a43bd80591f66010c1a6805f0266018c4528e6f010a05fc0bc85eb10020204724886101c615a44254085808a22947378e691cd623c43f288251ef6399c44085af0cbd018e099948480bf1bb40228ad715b2) (ReplayFast.packedGroup 6 0x115a00bc021003a01640218023008a01fc01390ad0036029402e801708e6024c3b4803d0936013c077824f0102069c0958331007213b41ad8097056244c41854097813a0a847b840938036005c43a847300b2008c01390ad00e20e4c049832b135620847c889b1064e128c7b2403d802e11cc02e801b00b2008c01390ad00e2008400e8043008a01fc87587690936093c0d3812b066200e42528a931ede02bc10b4039806e2dec4ed894b02a1005e02e801b00b2008c01390ad003a010c022807f0372093c248809706d602b400b8327007e00f401c91cd15da0a1c50a83bb0d425062056c027012e010c821802300b242b400e80450372093c24880a503ba07a400d8071016202cc39683e507ee032428586e900321df4439869915821c1409c8a15239a2dec97086f3118221ba04bc05d069a006c02c8023004e01c4056881909c2138c4d5938f007e285c1db405d80b2008c01390ad0042010c00e804500ba06e412780b5069e010c0138059004642b402e81b9003a011412780b5004201c400d8097017a10b401f40bd837202c439683e5073221cc6fa40b5a08602d41f183e508fe0c7a05ac323063a0fdc23f40ad8046009c0dc801b00b242b40388021059a206401f89ab016202cc50b872d0a161ba43be9548812f0fa41ff83fb016211fc01f8255085a3e6202ec01b00b2008c01390ad003a0084025804500fe11cc43a805d0936093c0d381bb0662025c056889910ca0e541ed8ded1c46301c5be89b102ba159c2aa81d8815b37ec7368b91182e159c0ae80e71c99025e00d8023004e0164856801d008a01fc02e849b049e0cc40dd887508e600840218097069e410c0568dcf1ef62b841a5827904b61e543cb941880bb006c43a847300b2008c01390ad00860074022807f050609d4421805d049e0e3c0dd8349208602b47bd8e6d17221e543cb89191ec502b6239889910ca21848ba83950d8a229c713409790ea37dc6fc8dfb11ce22644308dfc80bb00740218843014a008c1c48233003621d400e80450662025c6e1862300b9025e00d833110ea11cc02c8023004e42b4038802100860d3c12a9043063a004c23f839101660a7428583d9136a26dc8e68a1716f6025a052c01b00b2008c01390ad00e2008400e8043008a029412682471086105c23784910712069c0dd81b310ea0cc48fe805d069e3f7412a9043063a00a41c883db136a26dc8e68a1716f62a4c28580979ede1df434c918a80bb21d46e08dbd1b86239c44c88611b89006e02c8023004e42b40108043003a011403f87a1012e1df402e80a5049a02fc141841709220e2400d8fdd0f2e36fc194831e80bb009c0568043003a20e402c8023215a01c4010804500ba14b402d80f301de24fc3fa80bd20de172a02ec01d00b202042f1807f012e0164040913109c2008c0ee81cb003a010c01380ad00ba1b1441c87a100421bfc79f898f069a163492e88a10a1a1a6c62789d5095a129c37a820306ee27448e682bb21724c7c50a844908961f543ec918508de0554a69409780b200740118043004e02b402e883900e20114376893b016a02fc0ee8097127e3cfc02d822d24b9025e2c684e30b9614b404b40bf8086009c05686c5003a20e43d08059004642b40388045014a439407a84170ece45d205ac043004e02b449d86c5003a20e43d08059004642b40388021008a279c4be80bd057602d44509175131e02fc20b80a4817f03cc04b40bd80ba1b1441c87a10096011407a80f90396077402d8537127e167492e812b11823c8205ac9e7138a009c05680430956007441c87a1016a25142398395088e27840e58337014902d64f389c513be400c021801d10721e84010834f07320ab4221832508e6018a056c021003a229c3bd852f058216343a1901f09a501a627080ea804f010c0138021003a01a42c6804b0a1e00cc056806d251a53dc4ed9072815b20e43d09409128901a6013801d0efa51bc2c64027804e0dfc508802100da25ba013c043004e01a47b1869d28022744019873b004101a64e4802080bb011446381e90a72520a013c0210096229c3bd852f0d761f22010c01d00b2010c011807f1f660d5c2d881e1131a05ec89980a5004e00a41a6837500ba287c010881913563e4450b8b7b00d21ff440380ad09de405c34986e5016a229c3bd852f0d761cf205ac37f0dd902b60218023003a16c402c81e1226601fc1ab80a500d2201c3fe882300420d344c6881913563e445bd8821145e017450f8fb302f600a401380810a5a246c8ec905d0cd21a4cab886ec80d316c401081e122660d344c6881913563e445bd803106ea3ecc0bd801306ae011449f84bd09de13b425b921306da246c14381a7242a092412e83fb0e5e12043ca86ec804316c401881e11f6605ec010898d025a011441c893f0b1a016c28790e5021604044e5820680bb00c44cb900310322612021c02300b201740218fb303c244cc0bc859d02660d4403440438d7a010c011801d00b2012c2d383550982277c4f38f8b132e25f45218e01025605ac0e580a500622612052c023003a011402c807f215a0934062824680bb1af402188a50046007402c834d0432017402585a709820df44ef89e71f16097c4cb897d148638043fb866d0b1a500403890ad01ea04aca5e405d8d7a008c00e805900ba029429680ad09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x18608385311ede146c0d5812317622cec09e81c2807702ec0c481152ad23d3c82e806f026606cc29982c51e5e28845138a1f239a3fc47e480d1009a468424b829d07221034208848106460ce419a81b90f161e341b488db00c20214028803a83133d3c82e80bb00de1a2408a81b30e5e29dc14e87750586547208ac045017601bc2858f6f022a047e7b78031020a142c29880491e9e01bc488829d011a253483485e701960aec15f81cb0d2d045601881050a7e27642708f4b13be412c9688a210d3e022c81081e304ad02ee5cf8017022a011405d80190d7222a47a7811f0286235ca61803103aa01b48108a2712aa06243448b010a164a0c1e64189973e02ec00c82c10dd6045400b8f4f023e050c46b94c300da408450f8fc9052e0a740fa83911442274c8e6879b11521ae4022813306460d341b483590fde1fdc411859d127e021425b878d0901050e3d3833b108e1f6a08fc0190d2a234435340bb822a2e7c00b811f01761e9c444884703121f6c4a2899d17ae1ab205dc1150d7a2e7c00b8143298607540d18f4f036612dc0a18b9f022a1af4a61801703aa068c7a781b30a361bb43c18a7b12224174252891f023e01147d98133010214e405d87b10c2e01dc2618262817743ac56080bb2855050e3cd81150d7a2e7c00b813321d600dc5bd869d13a2276c99e89a512ae1b947a78783033619f40a184810a163a1c01b804503aa01b482883cc82870a74396850f0285066e3c18f4f243a1c9c14e872d0a16050e0ea806d0119047e08a86bd008a2e7c00b8133064a0cec3cd814303362dec34e950b13a2208c4d28f4f0f0624cc1fb83e3023e48720cdc1430676045435e8045173e005c09994c303aa068c7a786ed0f0624440d98a7b08060fdc04b83eb0a3641f43d787b11176185c03b818d83da06920a1c33b0f36045435e8b9f002e0da418881430b3a3a640c68699134a25344e88f872ab2530a0c6c33506760c9402290eb1e9e1e0c0c68823109e542c252905d12220fdc90a907d09de02ec040418d8f063d3c19d8045026643ac49983f7243a2444240867d0d422dec4ed8957127e4144029c4bb00a5050e1888369069a0cd419d81150d7a01145cf801721d6050c34a869d0d32487425281bb1e9e1e0c1fb8081017641f20a1c33b0f36045435e8045173e005c0a187f70fe622844118171134a2744aac94c303aa068a0b8cf4f0f0624a20a1c79b064a1af45218a3d1f2226cc9438b7b0f823d3c3c1891110460fdc499411582860454a61806d0b3e0a8c2888031173e005c09986bd02e206841c894391ffa26840d381ab12aa125c0f091ef011905c635e86e90f321e9c34c8bdb02e243f451e8431213d050e2738115298601b40cf8b9f002e3d3c01881430d7222a40c6849703c2066c0ee81e91e5e154c49b41e985821bac45486b91442287c4e9896b1f9207d414b8391053a103420883250676069c84f85c7029907762ea859d26c1066e16086eb11521ae403689f513f646cc7fc89531e5e24dc0fa82970aae15241c8829d0116069c208418d91521ae40368031258627d44fd91b312a63cbc49b85492505050e08a94c300da067c5cf80171e9e00c40d9850b02864b0c9fb928282872e7c00b8f4f022a244415782a903661bb47d9905d094a078425b8143067642e495584c32791050e7d9859f0266020429685390286060c04b87b10b6d04567d9813309d604543cd88270afa27444cb8a3b13ee4b0c0f086bd24ed04562758b9f002e04cc87587a711120cec5608115128a066c62a411582661e9c19d8ac1072206341b48b9f002e222401384eb006e208c42287d103ba07a4287806d095e27444ed8ff912ae4a0c0f081f50b3e487452d921507e2191408a824683eb1bac85d41e989d600dc00b872d243a07a496189f513f646cc7c89191126e152425741e9892e4a120eec4eb006e2e7c00b850d06f6167c52d86450c9207840ecd0ad0a0d075602281010212125c65641bb802e3d3c27784ed0376485448841bba042407c7a141b38dda1e0c53b41a380621e6c2888699130d0686560833b0d324ff20cdc67d0335067e4118827033b1e9c4a2419b86f63a1a0c6c7a703a9062609990eb0f4e222419d88471582251462a94391e210606454809c80af015c1678264803b137c00e85d282fb0aec14941719fa24a1c51e415580fe1ba49f54143869a450c35e940b09ad0486024853109ce3d3480384d90b3a04841338017119104ee374806f02663f245ed807f22861712092cf4b1ef20132090c59d0b3e1b1445a8266823f19ec1914119869a1fda085c2a5167903de34c88790a224f3a076c59d00920292074c3d707ba0c9443887da81c338a410f94aa81b70e2c1a5827910a9035e040852d23210356289858c819306ac0a640c78d325302062c59d02cd03063b6876f0d6a1b1445083510b3e539205fc049001902f63d0883926c902d609686da80cf0a7c03389b11ff220847fa86731fcd02ce25386f50d25019e0d889a8807700ec03340ad82564d8a052d16f1fc5027679b90f31e5d025e18f83eb0645024e8ba9033104616742ee403d8d8a1ea401e407f8dd20a84824405d8dd20afc03783952ab628ba02cd1430035010e150844e807b23048ba40278f4e0cdc1ac84568047011449f402186a20d543d3955e803b072ca35401ba086) (q (ReplayFast.packedGroup 6 0x6400e955913a241e4a5b81210b62253a085c0b30a1a1a6c00e8365007621dc3be804909c614c4aac894313a2191c32690790b964ada059c0b30d3200ec43c83310a62012400c801d00de04ec4ef8121021603c4a278f4d0d7a1e6c33d84e129324f3a085c6e900760a841c883631ff226c450883df21461c1c0d6855b18de54b2059c019003a1e9ca27806f06c6267482581210b19007601d801d006206c4927407f82161e0c82e8a2280bb0a7c048401d803a005c02e80b300fe05062c680bb806e138ca5b89df132e55643768783110e4d6c784407f8166007400b807f0dda1e0c4438f090242139c2858f6f13be00dca73407f803a00ec03f8120816f41747b79374816701743cd803b0662007400b80b30dda1e0c32a89df132e3f244d98b7b1ede29dc4388fa70f8502ce02e86bd0f3600ec34c8154812f1b043c386a527a901fe4ef8fc900fd017600e8017007643ac821914300361b1445a83251e4645d41338823107e16d41a5825b0166017429e93bc80bb21e434c805d0f89007601d83952306268c514801d0a6a464200ec03b072a460c4d08ff1133a412c8a180490d7614d400e403b8176006405d803b2a4e005c078914300360f8c1f790430266025c1d080b7008a16c47db892d22c219dc3408aed0e5e160c28a851b18c102de273803b22ca02ec35d80f12286006c1f690430266025c1c8852f0fbe0504a618f6f016e012408083fc828300eca9380f101760b0437586bb0266450c1c8806d0536267482584d70b3a446205dc03b2a4e005c078914300360fbc8218133012e459487591450d8a22d413391750b62208c05d8911277a1394871852d0ce21f7a05dc03b0d8a549c00b88b504ce16c42d985b50b3a410c8a1917501e2006c1f183ef07420e8c05d8fb301ce139c04080fd0a6e185c30c907d0eb218846ff8e850876362a05dc03b0d8a549c00b88b504ce16c407883910342482a01dc14106ca062409992110736068c51780bb0076006429880490d321e6c35e883d00de2ac44ef84df05c61674243874d256e119408382bb019905060a08189007602ec29886990f361af4022801705ce0afc0378ab112b6179c4868101092e19e2045c08d01160a740d3840a834700ec1178188833f040c34f4189828200ec05d81332a9e49044ce91cd0fcd05060c4803b017604cc0d181bb033e55342cf86e9002e1e6c413869901a2125c0dc81c302823d420e1c411081e0a7419292bf2091067e01d80190176067c4fa41bb8076062417380ba834700ec00c80bb141606864ce904b0241067e83c8120831300ec05d813306ca553c908879b104e1a643e08a2f0b3e1a32068c18f0c921762030c18f019100ee05d81330076067c030803701a21e643d3859f03120d9490884e521c506263d3867b0d12067c0d0872d0a1e067c344867b0f4e068415f829d002e1a7403784b50386274451a8a431ff20cbc82482930f0619bc1c881888343005c7a7869d243a1cbc35c83190a1650ca068c03b00c200dc0cf80bb026643acab4801701a2068428581a303761e0c0e8921d12e61a543cd84b513a23e447fc8a3b146a1f04192914515820d341c892f50fe50746ab48017026602ec01d8061006e03440d0850b034606ec3c1819f05521cb404b82bf069a0da416a81c314861fc4450876b0d6a1fcc3368fa483873e4486492b9096906ee0cf88a90376070c14e8097009a0d344ce89d30fe1070e35c80171e9e1ca44b986950f364ee418c41bb8eea24dc27592711441068e2cf803a83430344ab4803b00c200dc05d81a30b3e06820d1d569002e00ec03085972291068600b8f4f00de1ae445482c503421dd449b951d09d6288414e91cd0e5e1a5425941a18dd61204784829d288d0346ab4803b00c21bb437780d111b217e408fc6030b25034601d859f017655a437682df11520b0c030819f00de04cc6dc85970fa6557c39f8ac080c300ec0308f4f0176047cab480d1036614cc35c91911442412c7e740d19e9e4174252806f0a163dbc082803103421bb43898533058a46445138a1f1fe225547e480d10116468424b81a7072210420d0c031020a01bc87586930d6a068414e808d129a41e47e741a19e9e01bc90e87290a6622a416287750d521d0c0e88a27092e49340f48572823f00ec03080bb00de1a243d387b1022a047a0c4c7a70f321a24341819f213e3f44450834d0ed63e6415d832525721f0208fcf4f20ba06cc53b872f0a661ae437582c30eea0a7462e874080c300ec0cf80bb0266005caa7956910a61a243d88647022a018405441158a361652054d05d14ee1cbc179872d05b6041489c8bc080c3224c2ca403b807604cc03080bb014701bc024803709c614c451f40619122553c3538017028500ee35e803b20ba02ec0308f4f022a22a4ab480a90d121cb405141159e9e047c0d940a9806202ec08280611e9e228482e804506ca0e6cab484870d12119c83e81e30f0604540d580a90e5d01864508045017604cc00b88a306ca0e6cab48f990d060ce419a805700c204f40f1830e827b193404240618dda4174396938f1ede1cac27784ed0f0a0a1a01dd05d008a02ec099803b002e0d94aa792112ad21e6c4128689009214c4a7f859d256e1934030808502471cb432a872f13be21c4a5a4085820e14c40d5812317622cec09e836f0385) (ReplayFast.packedGroup 6 0xec14f81b10a5a028402f805102820e541988121008226dc4a98117812215740444041803a04cc0f084a50076014c0d8808f053e01441ca8017004a0cc402290eb07ae0f7c237887110f2093448881170996010415a4141811e0094029801d00760a7c0d8852d0142017c0288395066202ac090898d1d324e344ef92d1132a02441ef850b0a220472090c47102124c1a055c06d00a5028634e81db09c6001c79c4053804a017c00e94c30d3a014c4c68e9921e21af429680aa80a7009400e94c30076023c02f8051072a005c198813321d606b4238868510e221e43c184e300722dec004800b13b628fc4dd852d0d9a02047da84810cfa1a84029405f803a00c401b94c2804b00740998ad50f4e007401d8017072a211c02f82a1024202040508193028211c4012869b2ab206bc4e889db00e23fe44dd8e7901d2195c35184f48283028401d801d05422b3487840a1803a028401d4025807606b43d3801d29861ab401293ef01d10486047805f002e211c11386bd0a5a016c08cc045127e16742c680370d3602ae271909080bf005c423808f044e1af40138045003a3ecc01d86a718a61bb4443878322923ed445089330c42163439984990156017c2f18369010253f405d8543060502ee0228847110e015c7b6873329e102ae00e81e126c1023e00e8fb302661aec0478f8b148602ec0288121015607844c68e9902f222a43cd8118824302ec04789df132e2dea08dc01d1f6604cc0f08e992a29035e01d944f07223e5205dc01d02662b540478f8b1486277c4cb86bb003a3ecc099858d006e02ec0f0898d1d3205e4454834d0fee19b428040bb811e412c510801d017616c42f180d6817700ec23889e7138a00747d9813302fe4a040bd834d1152072c83f40ab8076007435d8fb3026611c408d814122865212047c6bb003a3ecc01d813300a2023c05581e1131a3a640bc88a901460d3400480010a5e02eca6181b10b1a05443cd85f681771aec27184d68157023c02880170d76011400e803b035a02ac2968121108e016c2c680370176259c8d98ff905821bac7978f270e822284150877521d1054e285822a824302ac02886bb003a3ecc09081410b624a020a0c03b003a530c2968180824302ac29686bb0cb602ac34e852d2726014205dc04502a2002449f859d014502ae01d805108e206b404786bb003a3ecc099808109c202ec08d80370d3a15f44e889db263e252c0a880090146136c2ce817f250205ec1a688a90f36072c05587390891046e00e8081007606b4a6184ef038204242978b3928b6323205dc01d01020144270803b08e206b4047801d1f6604cc2c685e3006e05fc940817b069a22a40e580bb138225ac0a8800908a902ee1ca8444811f014400b803b064a0cc4423808f00ad028e26f850909b9015e353942080a32e7c00ec03b026600741b280a30f4e513c18f8391064a01441619183133a2684825896b1fe2015c0a981ad029a012429a85d3041a27f202bc01d01461e9ca27839100a2460c4ce904b00ad02ce27084eb271d015e35d8fce80a3028c00e836502661e9c18f833d00de02cc353803b00920144090853109ce279c83c896313ea068402b859f067e45444438fb52582452405d8f6f05920ad202bc7d313b901460518227016600741b281330f4e0c7c192944f072200ec02881070281014605980a30a62089c35e8045009200741b280570dda04cc3d3831f067a01bc35380270076078c95b81790b3a007c02884df2172277c36092d1050e123412683f90236142c5404141808a068c09e8140834706b429886ed0d4e163432a84e30176277c83c847b0c9a26544f483d707b615bc14e949e8343072c0f181070195015e363805683130124a214153aa5a4adc35e859d2975036e7e489b30f7e047402683c12305028e05980a300760cc4099801d175a0d940c4879b034201bc06d938f1ede138408e81a30c4622643a687830376277c4f389691366258c3df8823104e01142f192f10a6205fc0d68152837713847a641a38f3606cc7a68825296a277a08ec87110ea06ca06dc0b303421bb4051818900760cc4099801d175a0d9487581b1053e036c18d8457074a1ec408e81a318e606ec2ca80451902070c0e38617119a16bc64187eb18fd071e63c85150ab231ea0e1c4ef020a3f5c59841bb8bf216242cf85b718fd068e6ed803a823b06c482e8c59038e146c315872e81b700ec14f81b10342028c0c480b3026600745d6836503460d2c139827704b204740f181bb0c4a376c1d2944f0d06070c06d8875113220946af41c3a762123c96241bb83c600ec1a5825904f20d9462d81bb18c6036c42c848f008a09220ddc8250fc61d3463341a380760a7c0d880a3031200741b2827b050209d41c4838b056a04740f191330b3a068c1d28ddb18c609244138044834702cc0d080a303121af43cd8049003a0d94a278683258a119c9d888a1104a14c4a7f411d8362040c0e0811d165d068629a80a303120124059801d06ca00ec03786eb058614fc6f784e1024a3d2c953829d053e277c4f388a1114600fc7b78fc912c6460c06685d3072247e40e591548313012405980f11ec60e4435d853523060ff437582c3133a268c8258a291e9615a43a041558d3a00dc09dc0490a621af49f0410b8e861d0445086b50d723c8a059c10b0166))) (q (q (ReplayFast.packedGroup 6 0x22d47f0912120b6314c2dc8044813b13040958a5280cf00dc00b91490a161e0c0308a43096a12bc334866d09c21394022884721d2228445a806700160d4407587f680cf169c5124061802e3e44050858d006e027400b80a100c2221c353858d02863e2c86483950a9e07d2030c0a11f1643240308d2f0a9e1632030d0c90732005c44386a71f6a0a7490780a1008a211c62988b1117622d43c191490dda3e2c7c884c100c23d9c39694010b1901862c28017008a211c44389330702019c0389297015e1464030861680cf11bc03340d78256400489680aba382059a050ca031f1602ac060800b0142167c8c886bb1f16432429a89f10145030635d85a100961bec29a80a281573e2c00b88870d4e3ed43c186ed053a139c06080ab0452002a060c01709ce3e2c05093bd0a5a34b2055c6bd0b3e3e2c86484d709ba14b4003839902fa0302050c017110e1a9c00587a1106a1f6c0508fb5116a01743c1892b06c248bc1fb40a19f16432400584e714e5026e03e8017110e1a9c005812d26e21e8441a87db064a0c24182834d00161e7c33689d1041212944b38799002e221c35388350fb60c94339812d00ba009440d916111421a1c27380cf1f66023c0a7803100e200ec549408f831e4e1a03ec017110e1a9c005812d20f246cc41093710f4220d43ed832506120c14336807d002e1e8441a834d00ba221c35387db064a002c09680450b1a16c40f2803710361a0445b88af0a02276c4a58151127e44cc2708f4b1302078492e81ab035a146491e407d802e1e8441a834d00ba19c4012881b1142429a030c1310319017e3a38741114251d2028c4e10a5a016c34c903e804f06ac04440258f421674005883500ba009c01280510d5a017c44387db064a023c018800b025a1aec29784e709ae277c83c8fc912d227a40a88061034e078424b82450492040432285750ade1dd403e892b1a5e22e2047c031025a4c4a02fc7a1106a006402e405189ca00cc3d0883500ba1aec287852f210212ba013c7a1106a0174005802709ca01447a589df1f9214fc27892511bdd014e00c851880a3009c3d0883500ba167402884e50d76167401b8153275a2742028c4e50f4220d402e86bb00a600b402f852f09ca014202fc00b025a43c4856852d09ae42444ef866d0d36400c9828f1e80a701c427287a1106a017435d800b025a00dc02990f1043a14b4194819509ae087c0a8405389ca13c4040852d00a3135c83c89f522a1009e3d0883500ba00fc356803b0992009c02d8fb300e229f4878403b80323dba013c7a1106a017435d85350b3a012426f907913ea277c7e486ad007e002c26484e122a249448c188b903c6123c89240258016012435d85350b3a137c00ec7fb13bd006e8258a211e5d002e01d801d00be009400594c309ca014400b802704e609ec8e780810a5a014c821914300360d2c41a805d0d76023c33b868101361674848869b110e1e34155872881370074005802700be530c01280510076014c68e408f802e20d402e86bb22ea44dc450859d09ae4244825866b14423cb202ec6c5116a45d2029d1cf010214b400b84e50d7a014c2cf84d72122412c34a869b1442221c15591911f69009e00e80250016530c2728051002e01c402f8fb300760174296802703c242b407a82bb01361af4029859f011e135c84889df0d36265c04ec1532291026e00e800b004e42b47d9807103c203d4a61805d0a5a00942728051002e04cc8a181830b3a026c3b387650b2e3c8a04dd0430576005c35d86eb05ae1f7c26b86c9106a412c8ba8a211801023e35d859f11524e34848904b0cd628843a34027803a002ca61805d0392009427280510076063c2388c0d0b2e009c24c405d803a009400594c300b313c404040538662209c3cd90e28083293c07a400b80be00ec0d8800b0f4e0a7c020813f14fd010601d829f00da014c020800b0362009402f8051002e0164160844d1e4e1bac4d089a312aa28a4044854b0ac646448a1810a80b30e5400b829f00da3d8c8a4859f0a161af4048894d12a63fe451d89b705260a641eb84210ce610a43fb405380760a7c00587a702660c9418f8365002e00ec83b839100b201040d8802500be00747d9806d282229fc02b80530582113445486b9013a1524a8e40538b0e221c25290eb0b3e139c8a4891101ce146c26185b70056026c64c4041807606c4012805f0a1e13ac25789db12ae0a7c7af400b807606c4012805f00823cec28789db12ae252c62f800b00b9010601d829f004a00ec198801d00a601840f08fb3026606c40bc834d22864d842ce805f21360544005879b104e0cc40d88395289a023c1ef887914ba0102047c9b1136a3fe451991230f810106a2686ed20ba139c1ca83310362266428580910d7a01044a84053894a009401d81b100be00744b3896d129625ac7fc895313fe28e44da805320ba01b40488089021215742b081e103ba209c82194191e4e035a029c03b0662009443c869907be1f141c8882701e10106825896b09ba00240a840258076014c0d8801d011e0a7c02f8051072a005c0128331008a01040368121131a1af43cd80f70f06028404880890a96158c2b08ed88143009400e803b00be0cc4028839500a60a7c0d8806d024226343cd86bd129a254c7fc8a3b136e0a4c08d842907ad0106055802500a6) (ReplayFast.packedGroup 6 0x40478f81cd001604b493189b90af501a62d891de8053006c00b80191191006e45a809b009600a435d801b0182028c22a80451f6e01a200dc8a1117222d429786bb0035026e45c88b51142002c02c832d025a1e7435d8399061226ac50190a6805b002c02c879d0d761a645f3897e805322d435d88b91142012429a8029005a002c02c80cf1e96137c27084e50b9204fc0ab8a21143e457c34c809a827f04b433586e723b24e3c51780312971033e02c879d13be400c5dd402d818241bc5004029916a14d402486bb11722284067859d0b62137c09581d30282412c4bc8a21123a05ac0ab802d0dce00a2067cfb7008a22e445a88a1127e138437580ce8053410c19288b9116a14d402481f103a63edc02288a100c204fc19891ab1e9e0eac18e840d126600a4409871082b304ac02c834f103240149194157858a14d43a3402d869a22e41a788b72086491c45a8535058a074c02288a1028225b401689e72096258c51082150e8614fc2b58cf0805b14d435d812b1e961bec270859d02ba475433b814f005a00dc018803b0991050629a82c51f16280c8818f4b0e8615a410a413f858a074c2378325065a0cc4821849723560c741a6915b12ee1122099c0451f6e24a2094c69d02421f0c3e2879d10462772090c32d06ce13a208dc129025e54a2088c04510e221cc45c947a82170e2410240f780de0b0c32740eba09628cc26f86710f7902ee5178ff9218102be27084e700160cb405783730b6234d4022879d009224fc899882303ee07bc05d938f007e160c34c82e3145e4bdc36288c9234a028497084c881770cb4096879d0d3a00dc08887c0815f0dcc2d88d352a5a011409e40a18cee45b204dc4e509c21fec9c7402180b2002c0308017111200840a186950d5a026c1a189d120f2130444481430d2a1ab41a189d120f2002c02580af0a5a02042f180a0815f172c26d86bb1fc1026e02c8017004222240a184e30d59008602c800b013600848bf80590982002a052d0790981026e00b883500b20cec4448c550d2a1ab4272834313a242bc3d3800b030e026c45a8fe100ba16742f0834d125a05940e784968137005c41a80590676222462a86950d5a13941a189d120f2030400540598136018400b8059014300647f04059873203dc1a6801701d6222405d812d013620d43d0806100b2277c4cb900304160c1435680a080b303dc052859d01760d3400b80eb111204b404d88350f42042c4d58305064a1f6c35684e5015e0162085c0f7014a167405d834d021605d404d801701d6222409688350f4201847c890c904161ab43ed8325060a26b48968947023600040038151029e069c0c78497048a42f4856411b81ee0d3405d812d0b3a029403080a30ce23824273915109b214b4878410b825a012c809897912ea3e2c801924b014503de05d8017013620d43d0805d004a0d3c809906f018103ae05d812d0b3a029404d801707260ca407580f70146277c8018305242e0d3401240f786520e4c05d812d0136018400b8007009600941a683051356432486840eb86520e4c05d812d014a005c04d88350f42018433786710d760c2402e82a1135626b4410834d219240044d88e79202620cc7d981751fea01c485680f4817702942f180810a5a026c2d8804b0b3a163405d84e309b102ee03089df132e5562057c52d09ae136433880091ec1029603080a513be3f2490640a580fa0292055c03100d624f2052c12d002e026c3d0883500ba0d347f0859d0092018496586710fea137204dc061025a4b34030812d07324dc44d58f8b1f22556404d805b09c226b44a383510f3e130405590f1014a167c8a840ab825a3822052c061025a0e64121409b810214b43fa9367271901f600c806080cf2744a604061814a019c05780611356005c44386a7025a026c9b887a10b1a1f6c01b8325060a0c241a7866d00fa274428040a58732019a04dc067025a01844d5958100ce02bc00b88870d4e1e843ed83250732019c09680611356328404d4067815e019c030896d002e002c3d38057128a0c9409580a5030e053c00182c1072a1bac14d899d20960302052c0eb069a02ac0058017015e015c09587a7064a25140338061138625b4022858d006e3e4c0a781a7036206b40ab82c1072a029445088b7088e11bc3c98249248e42b2052c00b01d6005c0578057025601844b683250d4e1e9c2c68037029e055c0ae89451f2606b40d880ab00960d34033917510361a0435a86c30d92178c05d852f014a0c0a075c00b002e02bc02b88870f4e0c944a2806700c2270c4b68bed008a163401b8f93034e06c40d682c1072a03ac220844b08de48aa075c1cb03a642b412340ab8016005c057805702560c94030897912da0d5407580f7030e02aa07bc00b06aa019c4548017015e015c3d38325128a01844e1896d008a163401b8f93034e06b41608395089650bc22140f188de0922075c00b06aa019c4548017015e015c09587a7064a251403089c312da168c2c680371f26053c0ac82c1077102be03380611486005c4118847106a22a435c80af1e8a002a057c79f223d028619287da80cf005c8a4806112f2019c2c68f6f0142280480985cd069a1e8441a805c814301844d5800b0732026a033c06713a20284005839900f9028603389d120f201844bc8017013a1e8441a93bd0d8a)) (q (ReplayFast.packedGroup 6 0xe645ee89ab1f1604b403f804900de027c0dd80c280ff002c02c839917ba20844d889ab1f22005c12f87830dda01fc5bd938f20ba05a47b785370a721c9c2c185890bc621f44c0861680ff002c022805907322f744d5825f0dda005c3c189531f220cb4018806d16f641740cd81b1019e0e0403f82619b9215ac6e54169a0ba1bb400b878321e23dbc393872b1e9e11c40b4425f9406408212ec06b017d037602c80171f6e0374071425b8b4234d212cc835001601644d742578c32084a12ac6ed0f064a92129c06f211d0946018804700d604ac49a424f825a21c444881b1072e0ca414f828c84971af411f888c84931e7402c42438c8a192497f42419eee1f7211dc049019508e6024853109bd08b60358105030e04ac018833103622f3c0299531129615644ff85d8819704b4018806b017e02ac22889ad12ba0aec5ee881901960e441164237839611b211ac12d1ffd08ce81191d8846334b42d09062845f1aec06086fb1f6e167407140d781ae26b2116c1cb04570d342364227929628e43e0409d8d7a0d542d387f3148629147c59001013908862ce8022843b16ac30b42198b9e12ba10bc79b2691085634c938882d31b340304093802a024a066c0cd02d1083611493a4834306840f94207808e1b2a102c04927c5080e01b8c5e81c31394070413d833204f20ffcadb1e9d07f617c825083f329e40224195836206520fbc6b927f507d62d394da83e3011c37c41ef808e4ab20f6c2a31ff907a6018928283cb1ba449c41dd8d722a42047c187011d009601285b0823b21e408e41439112050a0edc48905a50756444851683a3129454941cd87320a3a0e3c10507a9070e50780588383011487441af86a646b2099c0150265025e276809683471bb42f741978cae02020c9c015131d063690180448303005482d417f8a1a52620bad043032d05be00a87ac82cb0054819415d802a3c8a0abc01522e9050600a90c2827f00548b140a1802a028207cc0151505038e00a881a81bf005440f409b864a00c40d8809b001604b406f804900d634fa06fc09b01c6037c00580cf025a06c401883250dd60f1c9ce899c81c7026c0f9800b019e04b41b981b100620c9407186eb078e26748e690d912d63ef40a4820920f654b2071c7a10fa6462206fc6c5002a12947b180cf0f4245640b7835f107645d2067c34504ea0d2204dc32500da026609581b100625494a144033806200cc4b3814e806700cc49a406992824d2a029c5db2216053a020c04b0182046c3b84029806206c45ee8b532135006e09091c6802b006c00b88c9013614fc01480150212079c08088cb0a761414297877b0d76228402980411f6654b407a864705761bac03687472a3a289c926865080a700a400a81090036005c464852f0ef61aec45084e700a5005600d8017119214bc3bd86bb0052228404c80150c9a014e3f6952c8083012c29786bb00a5005606784e3019e138400d80171192006429780291642026c29f88cb0a7617f4109806901c6037c378860b0c26129c3bd88c3114255b4009801500822072067c01b002e2324297877b0d7622842ba89e923661e9204cc09b0036005c464853f119614ec2fe821300d2038c297877b0d76191c273857513d241e469684d706e651aa034c09b0036005c46488cb0a7613f43bd8029019e2efc5d3850f00d2139c5cd805b013240c2034c0cf0036005c46488cb013614ec00c852f00522c8427e8ba70ef62efc282853f01f200a4287801b002e23240f98fb300d23c3c00984ed252103e629786bb11421fb2067c09b0036005c46488cb0a76141429f80291186191c326952d03ce033c07a845323c9033e00b853f0c8e1934043853b09fa0064378860b0bfa184c3bd800f00aa013c07c81c900b6033c82e8a7b09da1cac44c921481f30064ab68f0d09c618b2067c64d002e0f1417b91e48137006c00b88c90a5e00a46f7809b078a1b7c13e82ed05f213e402280cf07aa03ec5d8864d03cd033e00d8017119214bc3bd80291142012408287308137006c00b88c90a5e1dec465809b0c8e34dc76c409b8036005c464852f0ef637bc27086bb1142011476c864d2a5a012c029c455209628843d240298036005c46588c9005200ec029809b0a764d446f7409b803600a400b88c900a6232c29d801b002e23246f786eb0052295c3bd803b11421aec29784f11db21cf43268a212a5a412c2694029819e00a400d801700de232437582c30092026c45080f923060e441cb904306ce0c8c09581f91372414a07cc01b002e232445089a3145240ea067c01b002e232437580290586026c450800b072e1aec29a84be819b06b4994408783ce021a020c81110161a4a014c01b002e232435d80290dd622843bd852f0e7a288482580410096134c2bd84da8083006c00b88c90052026c35d88a10a5e1bac3bd873d1442412c513924d143e3f2402081f30be50106297877b0d76005c37580710c8e02cc060857509b6002c0f98fb30202001c1cb80408137033c04d801b002e232437580291196228435d877b0e7a288451391cd249a033408090ad23d21384a2540cd80e21cb44e6922116f6033491e86f10a75033e00d80170a5e2322066c00f2a56118407c409b8036005c46485350036005c464877b0036005c014806f11920b0c02488a10e86289c7f880d3019a) (ReplayFast.packedGroup 6 0xd47d9800703e64e3c7b7818b148101e60128009008a00d4003858500f21cb40988891024a121c42381bb125a22fc922923d254611aa092c0791122009439680090b1a00dc3fa86a7001604b43cf852f0d76228c3d18a21144e473486c904b13a649342e58125069a0c1c3f7832510461f6c3448153247904963bd80351f66001c0f98183256e004c32691e9230215b203cc009004a163401b800b0f3e14bc01a87dd1356280c3d181e0804b0024003803503e617cc0048045000e00d40f9800b00f2049c012834d0d664822012c00b0dd61e7c092812700da00c403c8f4f001214bc112905d02da00940098007090e011435d81d103d217ac2e5892d1266412c99941e9800e00d4a8b41d1800e00d40f981d101010096005852f03d220641a6802483d31aec01a8fb3000e07cc4d58f8b03ea135a0b6c007090e002402286bb006a07cc00584e1010205b41a680250026074623b8637226505b63cf812d103226ac8888941148e13443fb87f3114247fa093c00900161bac3cf812500f23d3c00384870a5e011435d8035108e0754496877511421cf40e8858c80f314bc018800b025a01b437586bb000e228c4bd8a21144e43644e9893d249a01e440c845d069a16742688313256d01e6375897b144200c48e68009130901de4128a2a804b00d47d9800725d10026003800b025a01dc00c84e70a5e1bac00480250b3e3d0481f807913be41e439684871e9e400c4fa8faf22a206e2012c0090032139c03b86bb006a001c0058373004a03d43ce803702d901e6273800b0f3e09047a0400980321bac29784e700ee1aec01a8fb3000e07cc005877b1bd200541b980f509e200dc00480810e5a01e415d80e50e8228848e6904b02a6135c910859d0026477a03cc6471f1201e424240f59f66001c0f98f6f031605e2004c3290ef61bac29784e700e21aec27880ff215a03d415d874114424734004820881ff191c03cc18f0332307a03bc00b025a001c01a81f304661bac0368077002a0dcc01281e902421e7424384671f120e4415d8309218e0a6a03bc01900da1bac12284f10a5e08cc2708031001604b435d80351f66001c0f9879f0b3e40fc09280e709ae121c7a789df1f16412c80192d11486288412f805f0376016c15d80fb01fe071c032807700f251f427c850b03fa1b7c09389330ca649aa012c00706e60092119c24509c2002c0968007006a07cc2978de9002a0dcc1248232848b1aec003803503e6002c040852d00321bac03682450492121c7a78259002a0dcc2338f8907220aec14d899d134643645148bdd106a017a12fc59f001604b435d8007006a07cc7e192d5213e0d34450846684b31aec01a80810a5a139c2cf84d7209628847c58a4313be25a47e4900300160064375903f0f3e09141248f4f000e121c018812d03e609641a68fdf2a062284411887f0576017a12cc259034e53747d783eb268a4ae212cc14b011e15e47b442498dd600d40f442458dd6139c01a80810a5a002c096800703e637a400a837303d208ce03684e7006208cc242818f035604248f48545029508ce37586bb1f12119c15d8391053626744d1904b13f228a426b87410e8e167447588e5011e177a0f4c031000e002c19481b1140a3fd2098c00702624c520f0c00b000e07cc19487dd135a44b484d81a7035a42b4247824483a3143c022800b024a00c4036812d000e288451390d914122554828848528fa04048f241bb9e9e22cc1cf86ef252506ce0f492d30add0626003813107390496096832925f63fd201ac0070016062427080190a661bac161806f03661aec7a5812513be279c825829d1f92258c51091830bce1d041c88397020e1dec0dc848f006905b634e816c8367002c096818909c201ac018819b80921dc47a54189800e14fc6f7416da64e505a012c02504b1043641c80e2818701249c7806f006e25244f3818880ff1f741cb93ba806b3d3c208402f85fe053a016c0310565001e005805900fe0cb400380c30492005c1cc80dd17ba45ec4168827105e26ac4d688711f2243244f7912d041200b43748c95241a19d484e86bf00e200fc0b68003005e00d4469829b05320af437e870304d2139c4b2810d029a069c05881010a3e42b2086c18f0ba204342bb416d802e001c005839900b201fc12480c301ba209c8bd887117ba26ac8648f91041200b4374909d241a32544d6912d065a04b491a81e1092e546a016c9110366068c14e8f6f057601b41494007818601fc00586bb02da00b43758006805b1b9c016416d89ca1aec1249457264e000ca0b41698466206206ec32d21fe2f72061c07f00160164334866b0d321a74003c39900b22f744d590c92222291c7c58017018603740d193bd057614b414d84e7000e136a06ec05907322f744d58f8b219205a2004c66921b2412c7de800909b5030e02c8351287501fe0058399008a016400b8bdd135643247c5807f002a16c47db80dd01c60dd4061816903461e0c96380ce82d3481469786bb0a5e4e3c00384e109b5033e00a8059065a0e6400b81a30f064ef40b880e5019e0e041308b70818701fc2d880171f6e038c1a6800b01ba005402c839917ba26ac8648f91025a01141248e09241a006403883271f662fc479f86910f56098c0e8813102da4b8429c864280ff002c09680590d7a2494005835100b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1b98029001600942d8833301c6064c43b88230f3a1a6419580bb0f79009600583970052325400480050d8a001c1b9802900161e840b2859d27164302002c00b0f3e009c35e8035004a014408380090a62001c0378049025a00a4436858d107a0cb40d085e705761ba44d28253145e0014171834d0e9a121c7c44051808a004400381e3098900d6024800b025a00a434d806f13721ba410740278022001c0138101020e078c0128474804f0024003806f00161e7c02486bd0b3e139c29882b709ba081415d89df20f2072c80189f522a20cfc3a692c1069a21fa012c00b0f3e00a48ae87dc803b002c096803722a6082c0144011800e00740f980110be600c400580290a2200443cf86bd004e0424012402780161e7c00e80290a2200440228007004e04048f293770909009e00886bd00161e7c01880290a220096012888b130d009635e800b0f3e00c401485110d36261a00ec04900ea002c09680ab12a20074018806b0206009a00ec011001600c4035812d017e268402480ab12a2011400381e3003a01d42428094803b002c860802880230024003801d05a607cc0148031002200541b9846d0722009401a81ab026d0096003801d03e600241698011002a0dcc2368391006200a40d88136802300c4004801d09ce00a4151800705a6144403386e900da0094008808d12ae01e44f9864901b215dc2968fb08023002400e84e7000e0b4c014800b0202071c63b852d0a6e0144008953b207d01e64a689571ff228ec50d8078804b00a4374800b0f3e0092033c00b0f3e019a00ec10500d60024003800b025a00c400e801506e61b140248531011e032c2ce87a102c901e6005879f0052002400381e3090a1ba485f846908c622843a6834d0efa20a49ed87ee80eb0a8c0144067805214449bb4035800e078c2428f88805b2bbc7ac40298052002401686c5000e0dcc00580350b62038c0c988230f3a0484a8585f1271d00d6014802d000e0dcc00480b3006a0b4c03880f5034631dc27880ff215900d601480b3005a0024376800b0092019c3cc87a10f56122c05b938f1ede191c4158595010601e401a406780de002c0968029001200b4362800706e605948c4859d011e039c01b938e805300b40038373005216c4199952d0c9a011404295168053001c004802d06e6005437680a9024200a403381f305a6504c93f846d03463e2429687810c8e20ac24183e300ea21746f34067805a0054003800b009214c408280ca8053001c016812100161e741cb8067020a00a2054c031001604b4016806d00121b1400383730f4212ac49d81650b3a4ba4047c0490ee2531203dc647042602e203bc3df07b2069c078402d80161e7c0048007005a01dc02286bd00f607cc7d9807118ee42b4087808f065a2094a858f6f031602a2047c009000e01c40b98c77215a193413f85390a6e14b4376800b0d4e1fd402d80b9011e1cb40988973254605dc3a88692811f0ca423d8dd50216392203dc00900ee00b4005879f0dda01bc024865513be400c4d98b570fba00dc396858d20ba3dbc90e872f065a20948224077805a0024003800b016601dc038859f02e631dc29690ad271a063c324810f20f220a4a6b4077805a02cc005879f00121bb403b832d104e28ac82e8f6f024601e6005832d00121f7408e919880ef00b4059800b0f3e002437686a700ee1f74396923d243a142c7b788290c8e00dc2cf8a5a80ef00b44d58f8b0ca900b60048007001600b402286bd00f201ec03b874d0f06043c247892f20fa21c404740778012001c35e807900f63ecc0f9882500ee31f4054c00b0f3e05e493b834d23e501de016807900ee1af403d80fb0012001c16981f320ba002c196806d00621bb42c480a9021206ac84d836d12ce25b41a6882112a62f7451183910eaa11b2054c009000e0b4c05488c5032103ee43a808e81b304240d940a9801214e429b8fb3000e07cc0228485015209340da80d90c2e04d40c4821d02f5023e005832d072e06c414f8bdd22560f7a03dc0090062002c0968007020a012412e85310ff626b406589df10321d3411c834d027a500a03bc079001200b4018800700161a7411284e3027614b403b93a080f300b4005879f00f21634004800705a607cc005824f0dda143c9bb8065011e1e0c0ea4065810203ec032807b09e9023e00484e30a1e0114036852d0392023c2a186290152193410d40a9808a001c8d8408f962239f4741875511c23a1203cc031001604b4024830113a22612016c031001604b40048007005a0cb4413801d03e63ecc273859f00a61af496a834d02f2023c09a8f6918f900d644980a8805b002c3cf8009000e093c01a801d03e60b4c273859f0d7a00b403c874d021e3dac96081cd10460d3453a40798012167c27386a700161e7c37688290c8e01e439384b70d7a020429689e309ae3a7c74d8f8b11be4c7203cc009000e0b4c0f9878100f213e402d806501f501e600487810c8e20a42738fb3000e07cc04085370a721d4436794f304ae3a72016c00b025a0ca41cb81b1005a0c2200ec00b0d7a3f3c024801c80cf00c40968b32806b00c400480070a1e13ac25789db132e255c4fb90510b3e3f343a68783091e090c49588230ba9002600c8008804b1a6c99e806680130024003803503e617cc01280790a822dea012c0250012) (ReplayFast.packedGroup 6 0x45a005c00500161e9c00385a3006e1394009801d215a001427280370b461af42de81bd09e22e644ef9079132e27d42578561230d00768a8910b0199004e00281b1138e470c714401180960012005c005000e0ca446789ab1f161302003c0050b46061c095800706aa53549194007800a011c2d181870256001c270800b0f36209c03c85db13ea27ec4fb90af14763e444d9881702ce058c2be834d039600441cd848508c6119c450909f20ca19a435c92110f7601ec3ab875d027221c4439811514ed00460028331045a004c7b780da801700142d1800709c2011c0c3812b0016006400880250f4e0e6c19d831d069a0072012c0050016006400885a3000e1384023818702560d4c00ec167215e27d400285a3030e176c2eb8fcd22a2191444492d6802300140058019000e016c2d184e1008e061c095801d002201d42c0806f054200941a6816712f242bc8648f8b13ea076c1b183b521ea1bcc00285a31f9a45443a6848f08d2077c0f5926a804b001400585a3000e039c00c8047002201bc03a84e1030e04ac0128363133a40dc82589f9102e058c1da81cb21ea00142d185d71f9a19143a692c10e964bc2012c0050016001c00e8047002201d43d38211064500760028187025601ac2888105036254c2005c0050b46001c0738047030e04ac353806f001622440ce835302ce25e44ba809f2006233c19284b70fb600a4344923c8017001400384e1008e168c0c3812b001600440248f6f004a1ae429982c30dd600740b38979215e280c88189f50e824c6c456401d800a061c00384e1008e002c00880491ede009437582c30a661ae40c587a7069a0c8c18f83910fae460c00e89a30fd21f1a012c005229214c44148230803b001403785a3000e039c35c853305861bac8c18207133a268c4e98a2903ee123c02f4011800a168c0c3812b06a61e7c80e87dc801704140284007800a011c2d181870256002c3cd882700f2001c03a80190d32004c1cd8011003a0d340b38975215e26cc4fa87c10f76034419281b91e310076002839b008e061c095801d064a1f045178a37215e251c40b81630bb212140e586472591007618e8f990f62009c0c54011800a01bc34c812b0062144408280112a620c940d38f19003a4fe43dd4013800a1a640c38879132228d451b8a17128e0bf42ec4007800a002c03c88270f36011c2d18187025601bc041839b002600c4012800680270014059938f006e1a740564007800a01bc03c8047030e04ac018800700260c940344013a0ba0c747cc87b1002604542644083800a0cc411680b321c64e3a03cc0050b46061c1a98067865a035c40c400b800a011c2d181870256002ca6a8166803b00c4082819f090a022a005c005069a0d4c3d39521000a019c1a9806f0b46002c9c5836280170014033835300ea1ab40058587003201bc01f84c90f4e0d3464d80470b46061c095831d064a1f5c2988207003a25b44bc814d02c6072c03c8ff91422079403dc74d22a901e600282a10dd200640ed8299258211b41e1864714ae3eec778401d800a168c7c594c480170014033835300ea1e9c1a68047025601ac00e800b2a3d01d60028047025600dc20f820a80cf001402385a3030e04ac033816712f225d423e803280cf00141a683530f4e01249c781052a4201460028031008e04ac0d890da80930014037804709d600142d18187025600dc04f896d13f6053c2ed8325104620a402b4033800a011c0958a8d271d00961a680248053001401885a3030e04ac1a98025a45a059a00ec0050d5a00c42d18187025606c4152814b121e259c4b6834d06a63fe44a987a706c60244191850b00261322008c0050256089c0a7400b800a0e6c1a9879f2195001e002806b008e061c095800706aa48cc004c09f12f1001e002806b0062011c2d18187025611f4180803312ea259c5178325102e059c714834d06a6069c0d8839b090a0c7420787990f4e21c44138b34800b001c00281f3003a17cc0028009000e004403881730d7a002c3cf852d18ee42b408081f300520094270805b0d321e241968873104a19343be87bd0aea493451b4025800a0024003801100e205cc35e800b0f3e00742968c77215a04047d981f3005203f4012858d0f120cb4171864d0efa294451a4025800a3ecc0088009000e01c401480fd003a21b4005879f02e614b427186e9180500760088009000e00147d9807118ee42b432484e702e614b408082d303e600a4005818f003a009400a83730d8a11b41c880490ade142c2868146809327a44f6882113f22f743d08092804b00140048011000e01c4273859f041900760088005000e00240388c77215a063c7d9864909ce05cc29681010052277c83c899713d2082c2b7850b028d00160028007003a002436285b1032602bc014869900161e741b980e310460ccc439952d02421ef451a8531020e19343be89ef0ae90076004800700de001402486c506e600a400e8699015e14c401284d90b3a038c0b2882323b628bc8999069034100960028531003a002c3ce8007004a01bc0248373002a00a44ef89e7200626cc4b18bdd2882068482a403589921eac013c51d0b29007600e84a500120014362800706e600a43d0815d0d5a163c0b291890b3a16d427385310efa191c07381f900f63a6c74487490d25009600480050d8a)) (q (ReplayFast.packedGroup 6 0x138419183912306267482589f9200e05bc8088156803b001c002805520860d9c0958187003a27747b184ab104600dc272831f0b420c94029401d800a061c00586eb00d602cc02585a101821aec4ef89e720f2265c7e4896912fa27d44b8801d0a1600ec42b80370432461a00ec007000a002c0598071030e01548218367003a00fc0c58195063e0c940a6401d800a16840058071006e01e400e90ac80f300140c3812b006e03840a783cf032a0efc48a406b800a001c02a83672086002c02380651ede4e3c0c5853509c20c8c18f83910fa6460c0ab899d2096401a032c00500de011c0c3812b006e1c3c04f89a112da460c02683bd029d01560058055000a001c03286c506560e5c097879d0612208451789ad225a43ec7b7811d0f7e208c4158181016d0196002832b072e04bc3ce830913563e2c0604055800e015449d94890016019416994130166068c03a805b01fd0196002804700de01ac0328f6e80d700140c3814700cb00dc7f54055801600140c38055007e3dbc03289df0181019619483971f9225a48c1814d00e2065202ac005065204bc01b90fb12ce25b44108f911f7a5162013c6bb20b2030200ac0090e1a1c24438937a8017001c0028031002a0a940058055024221e401389dd104601b48b585112189015e0028057179d009e0138055800a001c00586c5002a06c403289dd1072541c0028187006204ac0a48e29064a43d4372805480cb005401881b100ca03541cb81ec80cb00140c395070169015e7ae87c480ab001c1b387a102ea0c7c1c8909d03da2674289896b146100560028007006206c4095806d001600540138f63040645ac4b34027800a01b4018812b072e2f74a3689aa802b001c00587a1095600541b3809b063d0056002800700da00c40958397065254944b689ab016a0c140c380bc8017001c002806d0016048404c400b800a001c005836700da00c4095804b047e1aec79889df014603042ce810c801700140368031036204ac91883970652267486c896b127a0c140ad814c80130054003c0050016002435e84c113be4a1c00285a70096002c35e868b000e1632009c9df009611f2005c005001613840048007008a004c00b80610f36012c260809d1246277c41188a11152265c4ca847d02e21bb43c1857d00e20c9c1ca83311ede41740ca89988027001400584e10012001c02280550096169c35e84c113be3e2c4cb89b308fa290c2be84a5007e3dbc073818b0bc6004c013874d099e166a013c79b000e01144128027042d004e00280090982412c510804b13be11f42d38007008a1bac297897b00262a146168c27186e132c2b08b2680ab00140058009000e016c02585a70982279c4be858d12e2015416986ed00c9015600285a700960024260904b1442277c23e800b00b6001c02286eb0a5e25ec00985e31859002e0028009000e020400585a70982277c7c58997148601543cd809d03ba208c29c802316f6160c2e040558016002402a8017010214b435e8007108e046202ac00b0012020429686bd00c201ac9c7803700a9002e00280090d7a001c005804b0b4e13043458522801701ac00480810a5a1af49c780370016015634e8029880e0012005c00500d6002400380450256012c2d384c113ce25f4005802902ce061400fc1b92361002e00280090982277c4b4900300d64e3c01b8007008a04ac441800b0026211caaa80568017001403580090982277c80188830b4e012c4f3897d12e2412c5108969271e00dc040852d000e04ac3d1800b0dda0b4c3538081008a42b41818075010e029c007801f00aa42e4360875123da2cdc357407580e24c92035c00500120204296806d049500a6002834d06a61e9ca904013800a06142478fbe801301bc004800509c2004c0e98355008e04ac2d3816b20de08a2004c005001201ac0144049800a074c023822102d5002600280070b1a004c023812b0012294a014c005002604ac014803312f2294a014c0290009004e0028013009201ae34c879b008e1ba42d385310d7a4ea2034c005025600dc8bb84ac80930014003858d006e004c0958047060206a2009c005008e001c022806f00d2004c02484e11646169c29886bd231e178c2f889df1f16081c4d98a430b36209410b814518750126034804902aa4e3a009c00500d21e6c0378049008e001c02286b90a661bac009938f00762c8c2d3853f0bc6279c7568ecf12c615844564069800a01bc0248047000e04ac2c680371292279c32a405f8a2201ac151808d000a09444a6405187222f741cd4049800a01ac014c5310495009e3f9834d242100960028031025645dc0634013800a1a743878992801706140d6814a800f001400588270f36168c00386990dd2139c998933d13e9001e00280070026002c41385a301664cc405289f48017001400381870256002c0128988801700140058007004e1e9c1cd833b063a0d348bf84c0804f00140038187247e009683784c08027001400385cc8017001400385a30016006402584c113ce41e44be89f5202625c41a68005000e139c16985a31f9a4544960400b800a001c2d181870016004c038938f1ede016c0a3804f09f216f436f8c39184e15246164013800a168c0c381b1053e01b400980050062061c095814b12da252c4a989ff0122075c0444013800a01b4018812b2a7e) (ReplayFast.packedGroup 6 0x10c0114033800a01bc0018047006e1a6c27280ac805f001400186e90062061c151806f025608fc12e952512ea26844b69013005e0a6200ec01900050056004800508ca11a41a681cb02c1000e0028001030e0564023806f00060cb43ce806520ba00743768033002a00c47b7938f0e5a138490e872f0c8e21c42ef823d0f7d0056002832d002900ce000882310563daa00ec0050002061c0ac806f000601941618535003a00ec2d082b7040e040478f401d800a011c0378003065a00c400ac235179d000e00080030dda005400e8f6f2479007600285a100de04ac018808e802b001400080090b4222440c3815900de04ac023809f0e1e00dc4b689791342053c0a5816702c6533c19281a7069a0bfc0e584151f120a740be400380020014448818702b20b0c0018535002a00ec9c7872d247a120402d868117ee001c17687cb05b20dc40ae4015800a0b0c0958047006204147894003800a00040c3806f0256011c04f870f006e25b44d0814b029e01348d181a7082500060008033072a00e4150801500ae21e434c8331009201c401f800312f225d450b899521460f7c28581948007001c00280090006012401c86e900ae0cc434c88790002005c02a8fb7003a410c02e834d17e21674095804b008a00cc1ca82a122b605ac85681cb00ee26c44db8ff9142e0a54851870705fa10fc2b18bc480af015400a858c80ab001c0028009003a00041ca80390d8a04ac0c380032086139c02a88790096168402b800f2ae6039c717941f1d55015e0028055066200041ca803912f225d4864896921a62f3a02ac007000a0024019804900e20074000839500720a84362801702ba0d34809897921923e2c73c80230a5a014e040876f032e40c2024c001072a00e40d88031026d010e11889e7104625f40074033800a00e4000804703a600ca001c005007200044c5800300b100e60028009000e005400e86c50002005c03095051ec614b44c5879d13563f4c7c58023008a3edc0674023a942001200ac0070002005c011869b05420e5401c80451f6e143427186e926a6005201cc00509ca008c34d812b006e061c25989db239a252c50a8e29029e0f4c28690a2806714c40214023800e0024002801d0002005c36295050046138c0d180f301ca01840958331238e00cc01c8185008a0152011c009000a001c00e8001002e1b14a82852d072a011c0e98fe312ba256c86c8fc913164744821866f004603b45f84023800e0024002800103a6007400b86c52a0a14b40238fe312ba0e544ad8fc923a219bc82581bc803b006400280490046014c01f807100760654025801d066204ac0008395271e138422a89df1f9225a481e815080a70074014c0370d3a1aec29780288093001402580050002074c1ca853501ed00ce0028187025613948e34027800a001c29a8017206e412c7a5822f09c20d340244023800a000479b899d12d6007409581b10062317a00ec07d0001002e01380048007208451790b48003001c0058023003a048434c887900662774150882300d6015c000800300a501ae003802300664f02029c007000a0024362816f0b3a277441183670d32048409581870f8a28bc8578ff902c6076c1b1823680670014005801d02562f6200ec007000a007401186c500161ba4150803306ce27740b7815d107216740c380e70096014a019c00b003a008c15083970652163400280070f421ba4095818700961684019883501ce014e64d95108067001c00286c5035e003c8028304803b001c011800b003a21e409491fb146900760038005006e002c34d80230d8a00744ee816f104620e42ce818727cd0076011800b072e0ca400e957d00a5008e00c800a803b001434d90fb09ca00dc8e2400f800e00140ab813f069a0312005c007001e00740058033282614b429b802313ba3d8c03588230242542c338865a8047001429683970652014c4d58f8b004616347b7938f023a1e74270807880470014003852d0256437c0e484e30b96008a019c005000e04ac007801d0096002c037803313ba3d8c41188391f6e26e4090869d10ea28dc3e24033800a01bc095804b072e0ca402989ab013e00cc2c68f6f023a13843ce853100f345ec3348a0680a70014003812b17ba02f4182400f800e0074005805306ce003c03ac007271e178c2f880e2801f001c029800f0d76138c29787de80ab069c123400f800a001c004812b003a014c35d904306ce1bac025800b0d4e163441c803701c6167402a80710146277c4f3904b132a273c4be8a2112e201ac28c852f00f21d0415d829105163e2423780e9035a0654007807480f300243ba877b038101ae00383671072038c2d485ad0446223c92e83a702810156002812b00de030c270819a80a7001400583970dd6012c35d80530f3a2f744d58f8b0cea1a749c784e108a9014e002801d00a61aec194812f0096163401b805500d6167405189df132e400c7de84b280d7001c0028055003a20e41948397025e012c071834d060a26ac7c5845480ab007422f4053800a0e5c025806f00fe460c3ce89a10e1e163200ec00700aa00740298f6300cb001c002812b030e139400d4053800e001400e800b0256061c090805300e202cc00d803f1ede06540a6821f0181014e0028007030e015482183670016011c032905d007e3dbc9c7818b0a6a))) (q (q (ReplayFast.packedGroup 6 0x5c0048013003205c200dc00f000e004c7db4017808a003e00280070032000c00d8009002600040958187002e012c2d084e7003e410c7b186e9004214b404080e7001e25e48578a1713ea45442eb84970c8a154c2a381ff1259008600380050036061c2d0801f2086012c273812b0086136200fc00b002a00141a780668037006400386c480330014000800b000e004c00f86bb0096006c27080190a5e11547a7904b05821bac0998a21232d007e297801e8037000c000800b000a001c00980210d76012c00d80810a5a00647a7938f05821bac23e8133143e465a011c0050256012c01895428043000c040852d003f001400586bb0182279c825897d144255cc797401b8052005200bc597002b002c00080030041004e00b800b80060014003800100360b4c0098045004a007c025800b02360614011812102221a6401392cf0f3a00b44118fb70f7a19346218bff145e0fec1f790af002900b60028003000e008c009801b004e4b3c0058025008a007c0c282d30d8a012c01c86891fde14b401d4027800a000400180070016008c34c80130222048400d86c50dd2012c040852d005a208c7db877d004e1c1450a8a3301d61ef42ce879d02dd009e00280070036004c0228025003e00b47db864d1086008c0908027030a002c0bf86b120364f02016c0050002001c001801b0016008c34c8013022204840228025003e061436286e90096277401c879d0d1219ec93f817f0eea1c1488382148047008c013c001000a001c0098045004a007c0c2811b004e04848844027800200140038013008a009400f818500361b14025800b02361e8441c9299001d0096003800500020024001804b0016046c018801b05a60a8c374806d001a45ac4d0894d217e3e1c26340238026163200ec06d0049004e0008007000a000c004811b002601c402585a100361b1416984e7004e14b401189df13ce400c4be901312e200b41a6801d08d900b600380050a5a012c0c387a10462208c00740278012000c029401b8032002a009c007000a000c00080090016046c018804b0b42004c06080a305a60a8c337806d268600344bc89a1202625c485f822a8027004c002400b800e000c002800b0096009ca09852d005e00d400080050006001c01394130016011436282d304aa00bc00f864d04fe0614376811b09c6072400d802c805f001c00180010012001401382d3001600c4036934322d625b44d589d1130a048400e802e804f0014005804b0a5e009c0198035806a1632019c005000e00040058045004e007c0c2804b023600dc27194430036277c3d086a7112220e43ed89692aa9007e0018001003d009e003800300020024002800b0a5e1aec375804b006201b49a1847d231e25b44d589df143e138c051858d0b3a048400e802704b61dec3a082bb005f131c0c280c8804f001c1a6881906cd007600080508017001c0028003030e002c36282d32826139c12a852d0c8e16841a08022801700140008003030e002c038872d003a009c7a7802f271e3dbc0a38481009e1e2c27c402f800a00040038009030e002c00e80271e9e121c0328835125a063430c811e804f000400186490e5a02cc3bd8199187e307c36f83c504fa044c27d8f6f139900760018001001612140f3951a80170004003800500da00c40204003800e0014023812b0006002c00b81d31f6e14c4013801d20862fc402e8fe30b3a0d3481c401d800a002c29880730039009e00280070016000c00b8fb703a604ac0238535004e071200ec001000a002400380030016005c7db81d3008a016444481430b1a24b407c858b092e43dc0c281fb0fea2f82005c005000e000c023800b003a14c4019803500324f040008007000a011c001800b003a14c401980350dd2044434c806f02421e74017803b10463edc07387bd0efa28bc51a882120d2285c5ee88190e0e0a240af80d28077001c00084e10f3a044434c81212056001c83c88210b9620641a680e2805f00040028007003a1e740238003001614c401980350dd2044434c81210076208c7db87bd0efa28bc51a8821142e2064382834d005e05fa01dc00500020024003801d0f3a011c001800b0a6200cc01a801902221a6401f806f024201148bd8215072228bc4109069103207bc1a681af090a038c01e867b0f56119c2d684c903be4b8201ac001000e04847b7938f0e5a417403a85f109c2178c1a6836701be20643ce872f135620844388f8b145e136c33487c2806700c4082805f000a00240038531003a041411d8031001604ac0238d311ec500be2f280a0803b002c001858c801700140958047006e002c18089d116f5002e0028001000e00dc001812b008e20e400587f50a6201bc034819b231e549403180bd0ce226ac80c400b80020cec0054003800a168400194d51401000e0008007000a1684001818702560d9c1cd94d5000a0004004804703e2058c242933a8017000400394f4800700140038187008e0564001801d0d320cb43ce802f0066168400586c50076208c01c803509c214c401189df20f226cc4fa9473042900ee00080050012168400e879d00061a640c3815901ba47640b48391145e0d348578f35299e4cea005c6e7001500d6003803f0cf600d201cc005000e04ac0ab800f069a205200ec007000a007436287a1030e04ac02385310fea) (ReplayFast.packedGroup 3 0x3424b90ad0cf100760098007001e00640008003002a003401f8071094a00248218bf10b5216b448f90eb0102162429b8617208206dc1d0802b01de0692006c013000e006c00c800f00220014005801f0012410c02e834d17e21674374812b0062008c9a1806d12f200340b589a1086650da00ac00f000e006c00c8011003e002c0028003002e00040098009208601741a68bf10b3a005427182010396073c0ec40158022007c00e80148013002c00280090036005c0098001002a000c00f802107320d3c0e18819092e26ac498892d1f22432450b877510e25564a1b8071007e2962010c01f0d32005200fc01b0002)) (q (ReplayFast.packedGroup 2 0x2fc402e85ad0b520d3400a8097001a01c401f801d09c213bc91b801722b625e47c585cb0a5a160400f80b1229e044c30b904107423cca00fc0050036002c008801300320004003800f002a003400e84e10012410c5f8805d069a005c8ad89791f16172c2968581123e06dc0df94ae802f004c0018001002e) (ReplayFast.packedGroup 0 0x36004c008800b000a003c00c8003000e00040049043123e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h35 h40 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3031,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,Z3756,Z775,Z775⟩,⟨Z1542,(R Z4975 u76 76),Z1542,Z1542⟩,⟨(R u109 Z2317 109),Z5609,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z261,Z3189,Z261,Z261⟩,⟨(R u84 Z1019 84),(R Z4086 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1630,Z5110,Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z5758,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3283,Z353,Z353⟩,⟨Z1239,Z4626,Z1239,Z1239⟩,⟨(R u109 Z1906 109),Z5307,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z5868,Z2751,Z2751⟩⟩,⟨⟨(R Z563 u76 76),Z3437,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u20 Z1414 20),Z4841,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u109 Z2122 109),Z5459,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3051,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,Z3821,Z794,Z794⟩,⟨Z1558,(R Z5017 u76 76),Z1558,Z1558⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5654,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z285,Z3211,Z285,Z285⟩,⟨(R u21 Z1085 21),Z4270,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1657,Z5161,Z1657,Z1657⟩,⟨(R u113 Z2549 113),Z5782,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3306,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1286,(R Z4733 u76 76),Z1286,Z1286⟩,⟨Z1970,Z5354,Z1970,Z1970⟩,⟨Z2777,Z5889,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z663 109),Z3524,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1479,Z4867,Z1479,Z1479⟩,⟨(R u35 Z2198 35),Z5484,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3086,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z819,Z3854,Z819,Z819⟩,⟨Z1574,(R Z5048 u76 76),Z1574,Z1574⟩,⟨(R u109 Z2424 109),Z5704,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z308,Z3248,Z308,Z308⟩,⟨(R u21 Z1144 21),Z4374,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u106 Z1755 106),Z5226,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2602 113),Z5808,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u10 Z470 10),Z3323,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨Z1332,Z4769,Z1332,Z1332⟩,⟨(R Z2027 u104 104),Z5377,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2810⟩,⟨⟨(R Z718 u74 74),Z3609,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1509,Z4895,Z1509,Z1509⟩,⟨(R Z2241 u99 99),Z5518,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u109 Z3134 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z968 84),Z3891,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1599,Z5080,Z1599,Z1599⟩,⟨Z2484,Z5729,Z2484,Z2484⟩⟩,⟨⟨Z334,Z3267,Z334,Z334⟩,⟨(R u20 Z1183 20),Z4548,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u84 Z2674 84),Z5832,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z533,Z3388,Z533,Z533⟩,⟨Z1377,Z4801,Z1377,Z1377⟩,⟨(R u40 Z2045 40),Z5421,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2830⟩,⟨⟨Z755,Z3645,Z755,Z755⟩,⟨Z1526,(R Z4927 u76 76),Z1526,Z1526⟩,⟨(R u106 Z2269 106),Z5573,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3035,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z3769,Z780,Z780⟩,⟨Z1546,(R Z4992 u76 76),Z1546,Z1546⟩,⟨(R u109 Z2321 109),Z5624,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z268,Z3197,Z268,Z268⟩,⟨(R u21 Z1025 21),(R Z4104 u76 76),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1638,Z5138,Z1638,Z1638⟩,⟨(R u113 Z2515 113),Z5763,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u40 Z368 40),Z3289,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1260 u17 17),Z4636,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1920,Z5315,Z1920,Z1920⟩,⟨Z2757,Z5873,Z2757,Z2757⟩⟩,⟨⟨Z572,Z3470,Z572,Z572⟩,⟨(R u84 Z1431 84),Z4850,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 Z2173 106),Z5463,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,Z3825,Z800,Z800⟩,⟨Z1562,(R Z5024 u76 76),Z1562,Z1562⟩,⟨(R u109 Z2364 109),Z5664,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z289,Z3229,Z289,Z289⟩,⟨Z1117,Z4326,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z5787,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3311,Z406,Z406⟩,⟨(R u10 Z1294 10),(R Z4746 u76 76),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R Z1974 u104 104),Z5361,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2782⟩,⟨⟨(R u10 Z676 10),Z3557,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1494 u85 85),Z4872,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2218,Z5499,Z2218,Z2218⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3091,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z826 u76 76),Z3858,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1578,(R Z5053 u76 76),Z1578,Z1578⟩,⟨(R u40 Z2453 40),Z5712,(R u40 Z2453 40),(R u40 Z2453 40)⟩⟩,⟨⟨Z321,Z3255,Z321,Z321⟩,⟨Z1164,Z4494,Z1164,Z1164⟩,⟨Z1761,Z5239,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z5814,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u10 Z480 10),Z3327,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1339 u74 74),Z4775,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u40 Z2033 40),Z5386,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2815⟩,⟨⟨(R Z723 u74 74),Z3614,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1514,Z4899,Z1514,Z1514⟩,⟨Z2250,Z5527,Z2250,Z2250⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨Z194,(R u109 Z3147 109),Z194,Z194⟩,⟨(R u20 Z1006 20),Z4026,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1603,Z5091,Z1603,Z1603⟩,⟨(R u49 Z2490 49),Z5743,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3271,Z341,Z341⟩,⟨(R u84 Z1213 84),Z4558,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5276,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z5836,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z537,Z3413,Z537,Z537⟩,⟨Z1381,Z4809,Z1381,Z1381⟩,⟨(R u40 Z2049 40),Z5439,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2834⟩,⟨⟨Z759,Z3689,Z759,Z759⟩,⟨Z1530,(R Z4932 u76 76),Z1530,Z1530⟩,⟨Z2274,Z5581,Z2274,Z2274⟩,Z3012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z784,Z3810,Z784,Z784⟩,⟨Z1550,(R Z5006 u76 76),Z1550,Z1550⟩,⟨(R u109 Z2325 109),Z5640,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z272,Z3202,Z272,Z272⟩,⟨(R u21 Z1037 21),Z4144,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨Z1644,Z5144,Z1644,Z1644⟩,⟨(R u113 Z2519 113),Z5767,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z381,Z3295,Z381,Z381⟩,⟨Z1265,Z4674,Z1265,Z1265⟩,⟨(R u40 Z1940 40),Z5319,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2764,Z5879,Z2764,Z2764⟩⟩,⟨⟨Z590,Z3475,Z590,Z590⟩,⟨Z1447,Z4857,Z1447,Z1447⟩,⟨(R u106 Z2183 106),Z5469,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z2889 u104 104)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3075,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z805,Z3843,Z805,Z805⟩,⟨Z1566,(R Z5032 u76 76),Z1566,Z1566⟩,⟨(R u109 Z2410 109),Z5675,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z294,Z3239,Z294,Z294⟩,⟨Z1121,Z4334,Z1121,Z1121⟩,⟨(R Z1735 u33 33),Z5204,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),Z5792,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3315,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u10 Z1307 10),Z4754,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u40 (R u35 Z1984 35) 40),Z5367,(R u40 (R u35 Z1984 35) 40),(R u40 (R u35 Z1984 35) 40)⟩,Z2786⟩,⟨⟨(R u10 Z688 10),Z3598,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1498 u85 85),Z4878,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2225,Z5503,Z2225,Z2225⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3097,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3866,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1587,Z5058,Z1587,Z1587⟩,⟨Z2468,Z5717,Z2468,Z2468⟩⟩,⟨⟨Z325,Z3259,Z325,Z325⟩,⟨Z1174,Z4518,Z1174,Z1174⟩,⟨(R u35 Z1774 35),Z5253,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u84 Z2661 84),Z5824,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z3375,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨Z1354,Z4788,Z1354,Z1354⟩,⟨(R u40 Z2037 40),Z5394,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z2819⟩,⟨⟨Z732,Z3632,Z732,Z732⟩,⟨Z1518,(R Z4910 u76 76),Z1518,Z1518⟩,⟨Z2261,Z5543,Z2261,Z2261⟩,(R u106 Z2986 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3158,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1011 84),Z4036,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1609,Z5101,Z1609,Z1609⟩,⟨(R u49 Z2496 49),Z5747,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z345,Z3275,Z345,Z345⟩,⟨(R u84 Z1220 84),Z4572,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5287,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2713 113),Z5855,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z3420,Z554,Z554⟩,⟨Z1385,Z4814,Z1385,Z1385⟩,⟨(R u40 Z2053 40),Z5446,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2838⟩,⟨⟨Z764,Z3694,Z764,Z764⟩,⟨Z1534,(R Z4942 u76 76),Z1534,Z1534⟩,⟨(R u106 Z2282 106),Z5593,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3047,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,Z3816,Z790,Z790⟩,⟨Z1554,(R Z5012 u76 76),Z1554,Z1554⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5646,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z277,Z3207,Z277,Z277⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4236,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1653,Z5151,Z1653,Z1653⟩,⟨(R u49 Z2527 49),Z5778,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z390,Z3299,Z390,Z390⟩,⟨Z1277,Z4702,Z1277,Z1277⟩,⟨Z1960,Z5326,Z1960,Z1960⟩,⟨Z2773,Z5885,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z654 109),Z3517,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u21 Z1458 21),Z4862,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5476,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3081,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z812,Z3849,Z812,Z812⟩,⟨Z1570,(R Z5043 u76 76),Z1570,Z1570⟩,⟨(R u109 Z2420 109),Z5699,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z298,Z3244,Z298,Z298⟩,⟨(R Z1125 u85 85),Z4352,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1750,Z5219,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z5802,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3319,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1319,Z4760,Z1319,Z1319⟩,⟨Z2023,Z5371,Z2023,Z2023⟩,Z2803⟩,⟨⟨Z711,Z3603,Z711,Z711⟩,⟨Z1503,Z4882,Z1503,Z1503⟩,⟨(R Z2237 u99 99),Z5507,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2959⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3102,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z920 84),Z3887,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1595,Z5074,Z1595,Z1595⟩,⟨Z2477,Z5723,Z2477,Z2477⟩⟩,⟨⟨Z330,Z3263,Z330,Z330⟩,⟨(R Z1178 u85 85),Z4536,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5263,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u84 Z2669 84),Z5828,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z519,Z3382,Z519,Z519⟩,⟨Z1370,Z4794,Z1370,Z1370⟩,⟨(R u40 Z2041 40),Z5411,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2823⟩,⟨⟨Z749,Z3639,Z749,Z749⟩,⟨Z1522,(R Z4916 u76 76),Z1522,Z1522⟩,⟨(R Z2265 u42 42),Z5551,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1015 84),(R Z4066 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1616,Z5105,Z1616,Z1616⟩,⟨(R u113 Z2507 113),Z5753,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z349,Z3279,Z349,Z349⟩,⟨(R u84 Z1227 84),Z4588,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5303,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2736,Z5864,Z2736,Z2736⟩⟩,⟨⟨(R Z559 u76 76),Z3427,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1389,Z4830,Z1389,Z1389⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5452,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u40 Z2843 40)⟩,⟨⟨Z770,Z3727,Z770,Z770⟩,⟨Z1538,(R Z4961 u76 76),Z1538,Z1538⟩,⟨(R u109 Z2313 109),Z5605,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3032,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z3763,Z776,Z776⟩,⟨Z1543,(R Z4979 u76 76),Z1543,Z1543⟩,⟨(R u109 Z2318 109),Z5612,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z262,Z3191,Z262,Z262⟩,⟨(R u84 Z1020 84),(R Z4090 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1633,Z5114,Z1633,Z1633⟩,⟨(R u113 Z2512 113),Z5759,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z355,Z3284,Z355,Z355⟩,⟨Z1242,Z4630,Z1242,Z1242⟩,⟨(R u109 Z1911 109),Z5308,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2754,Z5869,Z2754,Z2754⟩⟩,⟨⟨Z564,Z3460,Z564,Z564⟩,⟨(R u84 Z1422 84),Z4844,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 Z2164 106),Z5460,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,Z3822,Z795,Z795⟩,⟨Z1559,(R Z5019 u76 76),Z1559,Z1559⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5658,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z286,Z3216,Z286,Z286⟩,⟨(R u21 Z1086 21),Z4272,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1658,Z5164,Z1658,Z1658⟩,⟨(R u113 Z2550 113),Z5783,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3307,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1287,(R Z4734 u76 76),Z1287,Z1287⟩,⟨(R Z1971 u104 104),Z5358,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,Z5890,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z664 109),Z3525,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1480,Z4868,Z1480,Z1480⟩,⟨Z2199,Z5485,Z2199,Z2199⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨Z88,Z3088,Z88,Z88⟩,⟨Z823,Z3855,Z823,Z823⟩,⟨Z1575,(R Z5049 u76 76),Z1575,Z1575⟩,⟨Z2433,Z5706,Z2433,Z2433⟩⟩,⟨⟨Z309,Z3250,Z309,Z309⟩,⟨(R u21 Z1145 21),Z4402,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u106 Z1756 106),Z5227,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2603 113),Z5811,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3324,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1335 u74 74),Z4770,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5378,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,Z2811⟩,⟨⟨(R Z719 u74 74),Z3610,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1510,Z4896,Z1510,Z1510⟩,⟨Z2242,Z5519,Z2242,Z2242⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u109 Z3137 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z970 84),Z3892,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1600,Z5085,Z1600,Z1600⟩,⟨(R Z2485 u104 104),Z5730,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z335,Z3268,Z335,Z335⟩,⟨(R u20 Z1187 20),Z4552,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u40 (R u35 Z1819 35) 40),Z5272,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2675,Z5833,Z2675,Z2675⟩⟩,⟨⟨Z534,Z3390,Z534,Z534⟩,⟨Z1378,Z4802,Z1378,Z1378⟩,⟨(R u40 Z2046 40),Z5426,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2831⟩,⟨⟨Z756,Z3647,Z756,Z756⟩,⟨Z1527,(R Z4928 u76 76),Z1527,Z1527⟩,⟨(R u106 Z2270 106),Z5574,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3037,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z781,Z3771,Z781,Z781⟩,⟨Z1547,(R Z4997 u76 76),Z1547,Z1547⟩,⟨(R u109 Z2322 109),Z5627,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z269,Z3198,Z269,Z269⟩,⟨(R u21 Z1026 21),(R Z4106 u76 76),(R u21 Z1026 21),(R u21 Z1026 21)⟩,⟨Z1639,Z5139,Z1639,Z1639⟩,⟨(R u113 Z2516 113),Z5764,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u40 Z373 40),Z3290,(R u40 Z373 40),(R u40 Z373 40)⟩,⟨(R Z1261 u17 17),Z4638,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z1924,Z5316,Z1924,Z1924⟩,⟨Z2758,Z5874,Z2758,Z2758⟩⟩,⟨⟨(R u10 Z576 10),Z3471,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u84 Z1435 84),Z4851,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u106 Z2174 106),Z5464,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z801,Z3828,Z801,Z801⟩,⟨Z1563,(R Z5025 u76 76),Z1563,Z1563⟩,⟨(R u109 Z2365 109),Z5667,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z291,Z3232,Z291,Z291⟩,⟨Z1118,Z4328,Z1118,Z1118⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z5788,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3312,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1295,(R Z4747 u76 76),Z1295,Z1295⟩,⟨(R Z1976 u104 104),Z5363,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2783⟩,⟨⟨(R u10 Z682 10),Z3559,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1495 u85 85),Z4873,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2219,Z5500,Z2219,Z2219⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3092,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z827,Z3861,Z827,Z827⟩,⟨Z1579,(R Z5055 u76 76),Z1579,Z1579⟩,⟨Z2454,Z5713,Z2454,Z2454⟩⟩,⟨⟨Z322,Z3256,Z322,Z322⟩,⟨Z1165,Z4498,Z1165,Z1165⟩,⟨(R u35 Z1770 35),Z5241,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2626 u99 99),Z5815,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R (R u10 Z481 10) u42 42),Z3328,(R (R u10 Z481 10) u42 42),(R (R u10 Z481 10) u42 42)⟩,⟨(R Z1340 u74 74),Z4776,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u40 Z2034 40),Z5389,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2816⟩,⟨⟨Z724,Z3616,Z724,Z724⟩,⟨Z1515,Z4900,Z1515,Z1515⟩,⟨Z2251,Z5528,Z2251,Z2251⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u109 Z3150 109),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1008 84),Z4030,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1604,Z5093,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z5744,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z342,Z3272,Z342,Z342⟩,⟨(R u84 Z1214 84),Z4560,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u40 Z1829 40),Z5277,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z5837,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z538,Z3415,Z538,Z538⟩,⟨Z1382,Z4810,Z1382,Z1382⟩,⟨(R u40 Z2050 40),Z5441,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2835⟩,⟨⟨Z760,Z3690,Z760,Z760⟩,⟨Z1531,(R Z4933 u76 76),Z1531,Z1531⟩,⟨Z2276,Z5582,Z2276,Z2276⟩,Z3018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z3811,Z785,Z785⟩,⟨Z1551,(R Z5007 u76 76),Z1551,Z1551⟩,⟨(R u109 Z2326 109),Z5643,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z273,Z3204,Z273,Z273⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4214,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1645,Z5147,Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z5774,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z382,Z3296,Z382,Z382⟩,⟨Z1271,Z4694,Z1271,Z1271⟩,⟨Z1943,Z5322,Z1943,Z1943⟩,⟨Z2770,Z5880,Z2770,Z2770⟩⟩,⟨⟨(R u109 Z648 109),Z3488,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1448,Z4858,Z1448,Z1448⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5471,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R Z2890 u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3077,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,Z3845,Z806,Z806⟩,⟨Z1567,(R Z5033 u76 76),Z1567,Z1567⟩,⟨(R u109 Z2411 109),Z5682,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z295,Z3241,Z295,Z295⟩,⟨Z1122,Z4338,Z1122,Z1122⟩,⟨(R (R Z1736 u33 33) u42 42),Z5211,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2574,Z5793,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u10 Z1308 10),Z4757,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R u40 Z1987 40),Z5368,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2787⟩,⟨⟨Z699,Z3599,Z699,Z699⟩,⟨(R Z1499 u85 85),Z4879,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2231,Z5504,Z2231,Z2231⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3099,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3868,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1588,Z5059,Z1588,Z1588⟩,⟨Z2471,Z5720,Z2471,Z2471⟩⟩,⟨⟨Z326,Z3260,Z326,Z326⟩,⟨Z1175,Z4520,Z1175,Z1175⟩,⟨(R u35 Z1782 35),Z5254,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u84 Z2663 84),Z5825,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R u10 Z485 10) u42 42),Z3376,(R (R u10 Z485 10) u42 42),(R (R u10 Z485 10) u42 42)⟩,⟨Z1357,Z4789,Z1357,Z1357⟩,⟨(R u40 Z2038 40),Z5395,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2820⟩,⟨⟨Z741,Z3633,Z741,Z741⟩,⟨Z1519,(R Z4911 u76 76),Z1519,Z1519⟩,⟨Z2262,Z5545,Z2262,Z2262⟩,(R u106 Z2988 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3169,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1012 84),(R Z4050 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1610,Z5102,Z1610,Z1610⟩,⟨(R u49 Z2499 49),Z5748,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z346,Z3276,Z346,Z346⟩,⟨(R u84 Z1221 84),Z4576,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5288,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2718 113),Z5858,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,⟨Z1386,Z4818,Z1386,Z1386⟩,⟨(R u40 Z2054 40),Z5449,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2839⟩,⟨⟨Z767,Z3696,Z767,Z767⟩,⟨Z1535,(R Z4948 u76 76),Z1535,Z1535⟩,⟨Z2285,Z5595,Z2285,Z2285⟩,Z3023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3048,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z3817,Z791,Z791⟩,⟨Z1555,(R Z5013 u76 76),Z1555,Z1555⟩,⟨(R u109 Z2357 109),Z5648,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,Z3208,Z281,Z281⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4238,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1654,Z5152,Z1654,Z1654⟩,⟨(R u49 Z2528 49),Z5779,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z393,Z3300,Z393,Z393⟩,⟨Z1282,Z4706,Z1282,Z1282⟩,⟨Z1967,Z5329,Z1967,Z1967⟩,⟨Z2774,Z5886,Z2774,Z2774⟩⟩,⟨⟨(R u109 Z657 109),Z3519,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1474,Z4863,Z1474,Z1474⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5477,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z813,Z3850,Z813,Z813⟩,⟨Z1571,(R Z5044 u76 76),Z1571,Z1571⟩,⟨(R u109 Z2421 109),Z5700,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z299,Z3245,Z299,Z299⟩,⟨Z1129,Z4354,Z1129,Z1129⟩,⟨Z1751,Z5220,Z1751,Z1751⟩,⟨(R u49 (R u35 Z2587 35) 49),Z5803,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R Z455 u74 74),Z3320,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1321,Z4763,Z1321,Z1321⟩,⟨(R (R Z2024 u99 99) u104 104),Z5372,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z2807⟩,⟨⟨Z712,Z3604,Z712,Z712⟩,⟨Z1504,Z4889,Z1504,Z1504⟩,⟨Z2238,Z5508,Z2238,Z2238⟩,(R Z2967 u42 42)⟩⟩,⟨⟨⟨Z141,Z3103,Z141,Z141⟩,⟨(R u84 Z924 84),Z3888,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1596,Z5075,Z1596,Z1596⟩,⟨Z2480,Z5724,Z2480,Z2480⟩⟩,⟨⟨Z331,Z3264,Z331,Z331⟩,⟨(R Z1179 u85 85),Z4538,(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5264,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u84 Z2670 84),Z5829,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z520,Z3384,Z520,Z520⟩,⟨Z1371,Z4795,Z1371,Z1371⟩,⟨(R u40 Z2042 40),Z5413,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2827⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,⟨Z1523,(R Z4922 u76 76),Z1523,Z1523⟩,⟨(R Z2266 u42 42),Z5555,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z2994⟩⟩,⟨⟨⟨Z247,Z3185,Z247,Z247⟩,⟨(R u84 Z1016 84),(R Z4070 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1622,Z5106,Z1622,Z1622⟩,⟨(R u113 Z2508 113),Z5755,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z350,Z3280,Z350,Z350⟩,⟨Z1232,Z4598,Z1232,Z1232⟩,⟨(R Z1870 u104 104),Z5304,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2748,Z5865,Z2748,Z2748⟩⟩,⟨⟨(R Z560 u76 76),Z3428,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1391,Z4833,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5453,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u40 Z2848 40)⟩,⟨⟨Z771,Z3729,Z771,Z771⟩,⟨Z1539,(R Z4962 u76 76),Z1539,Z1539⟩,⟨(R u109 Z2314 109),Z5606,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3033,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z3765,Z777,Z777⟩,⟨Z1544,(R Z4986 u76 76),Z1544,Z1544⟩,⟨(R u109 Z2319 109),Z5616,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z263,Z3193,Z263,Z263⟩,⟨(R u84 Z1021 84),(R Z4098 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1635,Z5133,Z1635,Z1635⟩,⟨(R u113 Z2513 113),Z5760,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3286,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1256 u17 17),Z4632,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u109 Z1912 109),Z5309,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨Z2755,Z5870,Z2755,Z2755⟩⟩,⟨⟨(R u10 Z566 10),Z3465,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u84 Z1425 84),Z4845,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2165 106),Z5461,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2870⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3053,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z3823,Z798,Z798⟩,⟨Z1560,(R Z5021 u76 76),Z1560,Z1560⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5659,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z287,Z3218,Z287,Z287⟩,⟨Z1096,Z4322,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z5784,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3308,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1288,(R Z4743 u76 76),Z1288,Z1288⟩,⟨(R Z1972 u104 104),Z5359,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2780⟩,⟨⟨Z665,Z3553,Z665,Z665⟩,⟨Z1485,Z4870,Z1485,Z1485⟩,⟨(R u35 Z2206 35),Z5486,(R u35 Z2206 35),(R u35 Z2206 35)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3089,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z824 u76 76),Z3856,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1576,(R Z5050 u76 76),Z1576,Z1576⟩,⟨Z2435,Z5708,Z2435,Z2435⟩⟩,⟨⟨Z310,Z3252,Z310,Z310⟩,⟨Z1149,Z4450,Z1149,Z1149⟩,⟨Z1757,Z5229,Z1757,Z1757⟩,⟨(R u113 Z2612 113),Z5812,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u10 Z473 10),Z3325,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R Z1337 u74 74),Z4773,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u40 Z2031 40),Z5382,(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2812⟩,⟨⟨(R Z720 u74 74),Z3612,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1511,Z4897,Z1511,Z1511⟩,⟨Z2248,Z5520,Z2248,Z2248⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u109 Z3141 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z988,Z3990,Z988,Z988⟩,⟨Z1601,Z5086,Z1601,Z1601⟩,⟨(R Z2486 u104 104),Z5731,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨Z336,Z3269,Z336,Z336⟩,⟨(R u20 Z1193 20),Z4554,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u35 Z1820 35),Z5273,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2681,Z5834,Z2681,Z2681⟩⟩,⟨⟨Z535,Z3394,Z535,Z535⟩,⟨Z1379,Z4805,Z1379,Z1379⟩,⟨(R u40 Z2047 40),Z5429,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2832⟩,⟨⟨Z757,Z3649,Z757,Z757⟩,⟨Z1528,(R Z4929 u76 76),Z1528,Z1528⟩,⟨(R u106 Z2271 106),Z5577,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3038,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z782,Z3773,Z782,Z782⟩,⟨Z1548,(R Z5002 u76 76),Z1548,Z1548⟩,⟨(R u109 Z2323 109),Z5628,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3199,Z270,Z270⟩,⟨(R u21 Z1031 21),(R Z4114 u76 76),(R u21 Z1031 21),(R u21 Z1031 21)⟩,⟨Z1640,Z5140,Z1640,Z1640⟩,⟨(R u113 Z2517 113),Z5765,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z374,Z3293,Z374,Z374⟩,⟨Z1262,Z4640,Z1262,Z1262⟩,⟨(R u40 Z1936 40),Z5317,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2759,Z5876,Z2759,Z2759⟩⟩,⟨⟨(R u10 Z577 10),Z3472,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u84 Z1438 84),Z4854,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 Z2176 106),Z5465,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2881⟩⟩,⟨⟨⟨Z35,Z3066,Z35,Z35⟩,⟨Z802,Z3832,Z802,Z802⟩,⟨Z1564,(R Z5030 u76 76),Z1564,Z1564⟩,⟨(R u45 Z2394 45),Z5668,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z292,Z3234,Z292,Z292⟩,⟨Z1119,Z4330,Z1119,Z1119⟩,⟨(R (R Z1733 u33 33) u42 42),Z5197,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2556 113),Z5790,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3313,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u10 Z1298 10),(R Z4750 u76 76),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z1977,Z5364,Z1977,Z1977⟩,Z2784⟩,⟨⟨(R u10 Z683 10),Z3560,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1496,Z4875,Z1496,Z1496⟩,⟨Z2221,Z5501,Z2221,Z2221⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3094,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z828 u76 76),Z3863,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1581,(R Z5056 u76 76),Z1581,Z1581⟩,⟨(R u40 Z2455 40),Z5715,(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨Z323,Z3257,Z323,Z323⟩,⟨Z1172,Z4514,Z1172,Z1172⟩,⟨(R u35 Z1772 35),Z5242,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u20 Z2647 20),Z5816,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R u10 Z482 10) u42 42),Z3372,(R (R u10 Z482 10) u42 42),(R (R u10 Z482 10) u42 42)⟩,⟨Z1341,Z4784,Z1341,Z1341⟩,⟨(R u40 Z2035 40),Z5392,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2817⟩,⟨⟨Z729,Z3618,Z729,Z729⟩,⟨Z1516,Z4902,Z1516,Z1516⟩,⟨Z2252,Z5537,Z2252,Z2252⟩,Z2983⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R u109 Z3151 109),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1009 84),Z4032,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1605,Z5098,Z1605,Z1605⟩,⟨(R u49 Z2492 49),Z5745,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3273,Z343,Z343⟩,⟨(R u84 Z1215 84),Z4568,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z5853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z3417,Z550,Z550⟩,⟨Z1383,Z4811,Z1383,Z1383⟩,⟨(R u40 Z2051 40),Z5443,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2836⟩,⟨⟨Z761,Z3691,Z761,Z761⟩,⟨Z1532,(R Z4936 u76 76),Z1532,Z1532⟩,⟨(R u106 Z2279 106),Z5587,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3813,Z787,Z787⟩,⟨Z1552,(R Z5009 u76 76),Z1552,Z1552⟩,⟨(R u109 Z2327 109),Z5644,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z275,Z3205,Z275,Z275⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4216,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1646,Z5148,Z1646,Z1646⟩,⟨Z2522,Z5775,Z2522,Z2522⟩⟩,⟨⟨Z384,Z3297,Z384,Z384⟩,⟨Z1273,Z4696,Z1273,Z1273⟩,⟨Z1956,Z5323,Z1956,Z1956⟩,⟨Z2771,Z5881,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z651 109),Z3510,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u21 Z1449 21),Z4859,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5472,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R Z2891 u104 104)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3079,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z807,Z3847,Z807,Z807⟩,⟨Z1568,(R Z5034 u76 76),Z1568,Z1568⟩,⟨(R u109 Z2412 109),Z5683,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z296,Z3242,Z296,Z296⟩,⟨(R Z1123 u85 85),Z4340,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5212,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨Z2575,Z5794,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3317,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,Z4758,Z1315,Z1315⟩,⟨(R u35 Z1996 35),Z5369,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2795⟩,⟨⟨Z700,Z3601,Z700,Z700⟩,⟨Z1500,Z4880,Z1500,Z1500⟩,⟨Z2234,Z5505,Z2234,Z2234⟩,Z2947⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3880,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1590,Z5062,Z1590,Z1590⟩,⟨Z2473,Z5721,Z2473,Z2473⟩⟩,⟨⟨Z328,Z3261,Z328,Z328⟩,⟨(R Z1176 u85 85),Z4532,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R u35 Z1783 35),Z5255,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u84 Z2664 84),Z5826,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z512,Z3378,Z512,Z512⟩,⟨Z1360,Z4790,Z1360,Z1360⟩,⟨(R u40 Z2039 40),Z5408,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2821⟩,⟨⟨Z745,Z3635,Z745,Z745⟩,⟨Z1520,(R Z4913 u76 76),Z1520,Z1520⟩,⟨(R Z2263 u42 42),Z5546,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u106 Z2989 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3171,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1013 84),(R Z4058 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1612,Z5103,Z1612,Z1612⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5749,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z347,Z3277,Z347,Z347⟩,⟨(R u84 Z1225 84),Z4580,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5290,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2719 113),Z5861,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,⟨Z1387,Z4821,Z1387,Z1387⟩,⟨(R u40 Z2055 40),Z5450,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2840⟩,⟨⟨Z768,Z3725,Z768,Z768⟩,⟨Z1536,(R Z4955 u76 76),Z1536,Z1536⟩,⟨(R Z2293 u76 76),Z5596,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3049,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z792,Z3818,Z792,Z792⟩,⟨Z1556,(R Z5015 u76 76),Z1556,Z1556⟩,⟨(R u109 Z2358 109),Z5649,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z282,Z3209,Z282,Z282⟩,⟨Z1076,Z4266,Z1076,Z1076⟩,⟨Z1655,Z5153,Z1655,Z1655⟩,⟨(R u49 Z2530 49),Z5780,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z400,Z3302,Z400,Z400⟩,⟨Z1283,Z4718,Z1283,Z1283⟩,⟨Z1968,Z5341,Z1968,Z1968⟩,⟨Z2775,Z5887,Z2775,Z2775⟩⟩,⟨⟨(R u109 Z659 109),Z3521,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1476,Z4864,Z1476,Z1476⟩,⟨Z2189,Z5480,Z2189,Z2189⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z817,Z3852,Z817,Z817⟩,⟨Z1572,(R Z5046 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2422 109),Z5701,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z300,Z3246,Z300,Z300⟩,⟨(R u21 Z1131 21),Z4356,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u106 Z1752 106),Z5221,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z5804,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u10 Z460 10),Z3321,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1323,Z4764,Z1323,Z1323⟩,⟨(R (R Z2025 u99 99) u104 104),Z5373,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,Z2808⟩,⟨⟨Z713,Z3606,Z713,Z713⟩,⟨Z1505,Z4890,Z1505,Z1505⟩,⟨(R Z2239 u99 99),Z5516,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2968⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3104,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z934,Z3889,Z934,Z934⟩,⟨Z1597,Z5077,Z1597,Z1597⟩,⟨(R Z2482 u104 104),Z5727,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z332,Z3265,Z332,Z332⟩,⟨Z1180,Z4540,Z1180,Z1180⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5268,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u84 Z2672 84),Z5830,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z522,Z3385,Z522,Z522⟩,⟨Z1373,Z4797,Z1373,Z1373⟩,⟨(R u40 Z2043 40),Z5414,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2828⟩,⟨⟨Z752,Z3642,Z752,Z752⟩,⟨Z1524,(R Z4925 u76 76),Z1524,Z1524⟩,⟨Z2267,Z5561,Z2267,Z2267⟩,Z2999⟩⟩,⟨⟨⟨Z256,Z3186,Z256,Z256⟩,⟨(R u84 Z1017 84),(R Z4074 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1627,Z5107,Z1627,Z1627⟩,⟨(R u113 Z2509 113),Z5756,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z351,Z3281,Z351,Z351⟩,⟨Z1235,Z4606,Z1235,Z1235⟩,⟨(R u109 Z1899 109),Z5305,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2749,Z5866,Z2749,Z2749⟩⟩,⟨⟨(R Z561 u76 76),Z3430,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1392,Z4838,Z1392,Z1392⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5454,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u40 Z2854 40)⟩,⟨⟨Z773,Z3730,Z773,Z773⟩,⟨Z1540,(R Z4964 u76 76),Z1540,Z1540⟩,⟨(R u109 Z2315 109),Z5607,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3034,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z778,Z3767,Z778,Z778⟩,⟨Z1545,(R Z4991 u76 76),Z1545,Z1545⟩,⟨(R u109 Z2320 109),Z5621,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z267,Z3195,Z267,Z267⟩,⟨(R u84 Z1022 84),(R Z4102 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1636,Z5137,Z1636,Z1636⟩,⟨(R u113 Z2514 113),Z5762,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u40 Z362 40),Z3288,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R Z1259 u17 17),Z4634,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u109 Z1917 109),Z5311,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2756,Z5871,Z2756,Z2756⟩⟩,⟨⟨(R u10 Z569 10),Z3469,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u84 Z1429 84),Z4849,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2170 106),Z5462,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2871⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z3824,Z799,Z799⟩,⟨Z1561,(R Z5023 u76 76),Z1561,Z1561⟩,⟨(R u109 Z2363 109),Z5662,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z288,Z3220,Z288,Z288⟩,⟨Z1116,Z4324,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5169,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z5785,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z405 u104 104),Z3310,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u10 Z1291 10),(R Z4745 u76 76),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨(R Z1973 u104 104),Z5360,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2781⟩,⟨⟨Z671,Z3555,Z671,Z671⟩,⟨Z1486,Z4871,Z1486,Z1486⟩,⟨(R u35 Z2209 35),Z5487,(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3090,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z825 u76 76),Z3857,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1577,(R Z5052 u76 76),Z1577,Z1577⟩,⟨(R u40 Z2452 40),Z5709,(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨Z320,Z3254,Z320,Z320⟩,⟨Z1163,Z4474,Z1163,Z1163⟩,⟨(R u106 Z1758 106),Z5230,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2614 113),Z5813,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u10 Z476 10),Z3326,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R Z1338 u74 74),Z4774,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u40 Z2032 40),Z5385,(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2813⟩,⟨⟨(R Z722 u74 74),Z3613,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1512,Z4898,Z1512,Z1512⟩,⟨Z2249,Z5523,Z2249,Z2249⟩,(R u106 Z2975 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u109 Z3143 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z1000 20),Z3992,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1602,Z5087,Z1602,Z1602⟩,⟨(R Z2487 u104 104),Z5738,(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨Z340,Z3270,Z340,Z340⟩,⟨(R u84 Z1209 84),Z4556,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u40 (R u35 Z1823 35) 40),Z5274,(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,⟨(R u49 Z2682 49),Z5835,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z536,Z3412,Z536,Z536⟩,⟨Z1380,Z4808,Z1380,Z1380⟩,⟨(R u40 Z2048 40),Z5438,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2833⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,⟨Z1529,(R Z4931 u76 76),Z1529,Z1529⟩,⟨Z2273,Z5578,Z2273,Z2273⟩,Z3011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3041,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z3774,Z783,Z783⟩,⟨Z1549,(R Z5004 u76 76),Z1549,Z1549⟩,⟨(R u109 Z2324 109),Z5631,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z271,Z3201,Z271,Z271⟩,⟨(R u21 Z1032 21),(R Z4118 u76 76),(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨Z1642,Z5143,Z1642,Z1642⟩,⟨(R u113 Z2518 113),Z5766,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z380,Z3294,Z380,Z380⟩,⟨Z1264,Z4648,Z1264,Z1264⟩,⟨(R u40 Z1937 40),Z5318,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2760,Z5877,Z2760,Z2760⟩⟩,⟨⟨(R u10 Z578 10),Z3473,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨(R Z1443 u76 76),Z4855,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u106 Z2179 106),Z5468,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z2887 u104 104)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3068,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z803,Z3842,Z803,Z803⟩,⟨Z1565,(R Z5031 u76 76),Z1565,Z1565⟩,⟨(R u109 Z2409 109),Z5671,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z293,Z3238,Z293,Z293⟩,⟨Z1120,Z4332,Z1120,Z1120⟩,⟨(R (R Z1734 u33 33) u42 42),Z5199,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2557 113),Z5791,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u10 Z1300 10),Z4752,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u40 (R u35 Z1983 35) 40),Z5365,(R u40 (R u35 Z1983 35) 40),(R u40 (R u35 Z1983 35) 40)⟩,Z2785⟩,⟨⟨Z685,Z3561,Z685,Z685⟩,⟨(R Z1497 u85 85),Z4877,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2222,Z5502,Z2222,Z2222⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3095,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z829 u76 76),Z3864,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1584,Z5057,Z1584,Z1584⟩,⟨Z2467,Z5716,Z2467,Z2467⟩⟩,⟨⟨Z324,Z3258,Z324,Z324⟩,⟨Z1173,Z4516,Z1173,Z1173⟩,⟨(R u35 Z1773 35),Z5243,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u20 Z2648 20),Z5823,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R (R u10 Z483 10) u42 42),Z3373,(R (R u10 Z483 10) u42 42),(R (R u10 Z483 10) u42 42)⟩,⟨Z1353,Z4787,Z1353,Z1353⟩,⟨(R u40 Z2036 40),Z5393,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2818⟩,⟨⟨Z730,Z3620,Z730,Z730⟩,⟨Z1517,(R Z4905 u76 76),Z1517,Z1517⟩,⟨Z2259,Z5540,Z2259,Z2259⟩,(R u106 Z2984 106)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3153,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1010 84),Z4034,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1606,Z5100,Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z5746,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z344,Z3274,Z344,Z344⟩,⟨(R u84 Z1219 84),Z4570,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1859,Z5286,Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z5854,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z551,Z3418,Z551,Z551⟩,⟨Z1384,Z4812,Z1384,Z1384⟩,⟨(R u40 Z2052 40),Z5445,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2837⟩,⟨⟨Z762,Z3692,Z762,Z762⟩,⟨Z1533,(R Z4941 u76 76),Z1533,Z1533⟩,⟨(R u106 Z2280 106),Z5588,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3046,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z3814,Z788,Z788⟩,⟨Z1553,(R Z5010 u76 76),Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z5645,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z276,Z3206,Z276,Z276⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4224,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1648,Z5149,Z1648,Z1648⟩,⟨(R u49 Z2525 49),Z5776,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z387,Z3298,Z387,Z387⟩,⟨Z1274,Z4698,Z1274,Z1274⟩,⟨Z1957,Z5325,Z1957,Z1957⟩,⟨Z2772,Z5882,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z653 109),Z3515,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u21 Z1452 21),Z4860,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5473,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R Z2892 u104 104)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3080,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z811,Z3848,Z811,Z811⟩,⟨Z1569,(R Z5042 u76 76),Z1569,Z1569⟩,⟨(R u109 Z2419 109),Z5698,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z297,Z3243,Z297,Z297⟩,⟨(R Z1124 u85 85),Z4350,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u106 Z1749 106),Z5218,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z5795,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3318,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1318,Z4759,Z1318,Z1318⟩,⟨Z2019,Z5370,Z2019,Z2019⟩,Z2796⟩,⟨⟨Z705,Z3602,Z705,Z705⟩,⟨Z1501,Z4881,Z1501,Z1501⟩,⟨(R Z2236 u99 99),Z5506,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3101,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z908 u17 17),Z3881,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1591,Z5072,Z1591,Z1591⟩,⟨Z2474,Z5722,Z2474,Z2474⟩⟩,⟨⟨Z329,Z3262,Z329,Z329⟩,⟨(R Z1177 u85 85),Z4534,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5260,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u84 Z2667 84),Z5827,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z518,Z3380,Z518,Z518⟩,⟨Z1368,Z4791,Z1368,Z1368⟩,⟨(R u40 Z2040 40),Z5410,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2822⟩,⟨⟨Z747,Z3637,Z747,Z747⟩,⟨Z1521,(R Z4915 u76 76),Z1521,Z1521⟩,⟨(R Z2264 u42 42),Z5547,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3173,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1014 84),(R Z4062 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1614,Z5104,Z1614,Z1614⟩,⟨(R u113 Z2506 113),Z5750,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z348,Z3278,Z348,Z348⟩,⟨(R u84 Z1226 84),Z4586,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1868 u99 99),Z5300,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2734,Z5863,Z2734,Z2734⟩⟩,⟨⟨Z558,Z3425,Z558,Z558⟩,⟨Z1388,Z4822,Z1388,Z1388⟩,⟨(R u40 Z2056 40),Z5451,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2842⟩,⟨⟨Z769,Z3726,Z769,Z769⟩,⟨Z1537,(R Z4958 u76 76),Z1537,Z1537⟩,⟨(R u45 Z2305 45),Z5603,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3050,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z793,Z3820,Z793,Z793⟩,⟨Z1557,(R Z5016 u76 76),Z1557,Z1557⟩,⟨(R u109 Z2359 109),Z5653,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z284,Z3210,Z284,Z284⟩,⟨(R u21 Z1084 21),Z4268,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1656,Z5156,Z1656,Z1656⟩,⟨(R u49 Z2532 49),Z5781,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3304,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1285,Z4720,Z1285,Z1285⟩,⟨Z1969,Z5352,Z1969,Z1969⟩,⟨Z2776,Z5888,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z660 109),Z3522,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z4865,Z1477,Z1477⟩,⟨(R u35 Z2197 35),Z5483,(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3085,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z818,Z3853,Z818,Z818⟩,⟨Z1573,(R Z5047 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2423 109),Z5703,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z307,Z3247,Z307,Z307⟩,⟨(R u21 Z1143 21),Z4366,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u106 Z1753 106),Z5222,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z5807,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u10 Z462 10),Z3322,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1327,Z4767,Z1327,Z1327⟩,⟨(R (R Z2026 u99 99) u104 104),Z5374,(R (R Z2026 u99 99) u104 104),(R (R Z2026 u99 99) u104 104)⟩,Z2809⟩,⟨⟨Z717,Z3608,Z717,Z717⟩,⟨Z1506,Z4894,Z1506,Z1506⟩,⟨(R Z2240 u99 99),Z5517,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u45 Z3108 45),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z967 84),Z3890,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1598,Z5078,Z1598,Z1598⟩,⟨(R Z2483 u104 104),Z5728,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z333,Z3266,Z333,Z333⟩,⟨(R Z1181 u85 85),Z4544,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5269,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u84 Z2673 84),Z5831,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z531,Z3386,Z531,Z531⟩,⟨Z1374,Z4798,Z1374,Z1374⟩,⟨(R u40 Z2044 40),Z5415,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2829⟩,⟨⟨Z753,Z3644,Z753,Z753⟩,⟨Z1525,(R Z4926 u76 76),Z1525,Z1525⟩,⟨(R Z2268 u42 42),Z5562,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3002⟩⟩,⟨⟨⟨Z258,Z3188,Z258,Z258⟩,⟨(R u84 Z1018 84),(R Z4078 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1629,Z5109,Z1629,Z1629⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z352,Z3282,Z352,Z352⟩,⟨Z1236,Z4608,Z1236,Z1236⟩,⟨(R u109 Z1905 109),Z5306,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z5867,Z2750,Z2750⟩⟩,⟨⟨(R Z562 u76 76),Z3434,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1411 20),Z4839,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u109 Z2121 109),Z5456,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2862⟩,⟨⟨Z774,Z3732,Z774,Z774⟩,⟨Z1541,(R Z4974 u76 76),Z1541,Z1541⟩,⟨(R u109 Z2316 109),Z5608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529911 ok529911)
