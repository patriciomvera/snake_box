import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s529911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711701987074490430) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 9371648630159615164432) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251522628260181950494) (lf 7527136368864564609070) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17248821471)) (node (node (lf 13624270987) (lf 3260675) (lf 13624270987) (lf 13624270987)) (node (lf 32438747488267) (lf 1080959575597105176) (lf 32438747488267) (lf 32438747488267)) (node (lf 918844288368394372) (lf 9150666030031676768320) (lf 918844288368394372) (lf 918844288368394372)) (lf 876587)) (node (node (lf 18143082831885) (lf 3547567) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953460909) (lf 9298059818845317169180) (lf 12953460909) (lf 12953460909)) (lf 15101190289) (lf 1990771)) (node (node (lf 963870386419851410) (lf 3162487) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16845856939) (lf 6715398563727063498796) (lf 16845856939) (lf 16845856939)) (lf 103972048137830297584173080) (lf 9372063017957162926262))) (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 9297942718657935556624) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 105015642808479) (lf 1144009971320127534) (lf 105015642808479) (lf 105015642808479)) (lf 942183)) (node (node (lf 81000834017453136398098436) (lf 3260687) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538124898317) (lf 963882476215304216) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101532535098123517960) (lf 9372026965513663807564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 13429788193594113032236)) (node (node (lf 10805715081) (lf 3359063) (lf 10805715081) (lf 10805715081)) (node (lf 12685090997) (lf 7527046288075924013086) (lf 12685090997) (lf 12685090997)) (lf 1080987069697294480) (lf 68727597867093)) (node (node (lf 6862900449933387776138) (lf 3211649) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 9297996777246626889772) (lf 106115557187741) (lf 106115557187741)) (lf 1810635) (lf 141303956299993))) (node (node (node (lf 1105927) (lf 70926889590849) (lf 1105927) (lf 1105927)) (node (lf 1008911880453062800) (lf 9150548910053085855760) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96718788228421268019740704) (lf 9372080995515052818484) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1089999768121016514)) (node (node (lf 1171471) (lf 3277079) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1144052852273938456) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9372063014101892137072) (lf 1679437) (lf 1679437)) (lf 110621361578709332567638062)) (node (node (lf 3557007385) (lf 3514795) (lf 3557007385) (lf 3557007385)) (node (lf 16577454263) (lf 7896026205547059920926) (lf 16577454263) (lf 16577454263)) (lf 5839151127) (lf 9298276040563618513076)) (node (node (lf 990879889489084556) (lf 107212987596830) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139100905971869) (lf 1135001672419541036) (lf 139100905971869) (lf 139100905971869)) (lf 8389402717) (lf 16980599019))) (node (node (node (lf 13490069641) (lf 141304358969585) (lf 13490069641) (lf 13490069641)) (node (lf 1450151) (lf 783713199668314136) (lf 1450151) (lf 1450151)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (lf 16577798375)) (node (node (lf 87420906365063) (lf 3309867) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 8855220867485170778140) (lf 105015105872015) (lf 105015105872015)) (lf 12322920488879339945998) (lf 9372026984762366017710)) (node (node (lf 47832447000599) (lf 3244399) (lf 47832447000599) (lf 47832447000599)) (node (lf 1116998273120780468) (lf 7600977379558972555294) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 53332287348821) (lf 113039213253971786519593014)) (node (node (lf 105014166282383) (lf 1117005965339246627) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956079) (lf 9371756733043346669614) (lf 69823350956079) (lf 69823350956079)) (lf 15101321375) (lf 141304224719037)))) (node (node (node (node (lf 90119) (lf 141304358953183) (lf 90119) (lf 90119)) (node (lf 35736342749201) (lf 7526983229984559317008) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200686117051) (lf 8855301942174068244526) (lf 140200686117051) (lf 140200686117051)) (lf 15101304993)) (node (node (lf 42334217674763) (lf 3326211) (lf 42334217674763) (lf 42334217674763)) (node (lf 90068884478223274941366282) (lf 918839882200645656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839118409) (lf 9372062987713613070400) (lf 5839118409) (lf 5839118409)) (lf 16040943787)) (node (node (lf 10035244966473436856328) (lf 3260741) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16174817457) (lf 9298086840443081441308) (lf 16174817457) (lf 16174817457)) (lf 13758963857) (lf 16577896691)) (node (node (lf 2214797335) (lf 3277175) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504349) (lf 8264925065921484406828) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930391) (lf 66528440393817))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1597587) (lf 1597587)) (node (lf 88521357631633) (lf 864770298930003984) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588751548590) (lf 9371954891426951331886) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 942115)) (node (node (lf 95118293082253) (lf 3440913) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 1080977167783411736) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906181) (lf 9298167932724164952142) (lf 128107668906181) (lf 128107668906181)) (lf 13429788193593710182444)) (node (node (lf 188435) (lf 3277145) (lf 188435) (lf 188435)) (node (lf 16443154597) (lf 9371720695450234617886) (lf 16443154597) (lf 16443154597)) (lf 14430134419) (lf 112434676557187077582389332)) (node (node (lf 4093911069) (lf 3342721) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021045) (lf 864785692092792876) (lf 139100906021045) (lf 139100906021045)) (lf 1827019) (lf 141303956283625))) (node (node (node (lf 9597689991) (lf 70926621089889) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 9371954874934276915216) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 9298239977124063477814) (lf 141300197744801) (lf 141300197744801)) (lf 7852564549)) (node (node (lf 25840603766799) (lf 3522841) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585039) (lf 9371657643955939688476) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980293) (lf 1163278) (lf 13758980293) (lf 13758980293)) (lf 140203907735783)) (node (node (lf 3557007365) (lf 3228003) (lf 3557007365) (lf 3557007365)) (node (lf 135802505322647) (lf 8264979101420431556638) (lf 135802505322647) (lf 135802505322647)) (lf 119311441748119) (lf 1135043461982748852)) (node (node (lf 990895282853224588) (lf 878307491996762156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808194401697948) (lf 8855446056262632734764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980353229) (lf 17114816699))) (node (node (node (lf 2885787659) (lf 141304224751841) (lf 2885787659) (lf 2885787659)) (node (lf 1515685) (lf 1080950779503951896) (lf 1515685) (lf 1515685)) (node (lf 46734412161093) (lf 9371864829330008408128) (lf 46734412161093) (lf 46734412161093)) (lf 8121098345)) (node (node (lf 113810124955787) (lf 3244349) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651750) (lf 7084360458003596869660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972559) (lf 9372022478413690945710)) (node (node (lf 84023517546408279848181778) (lf 3342703) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 105016045559979) (lf 9150503881753393463326) (lf 105016045559979) (lf 105016045559979)) (lf 48934106505241) (lf 113039213249465437307715638)) (node (node (lf 105014032031887) (lf 1080987063388209187) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 9297978763947629002798) (lf 69823216705591) (lf 69823216705591)) (lf 17114587343) (lf 1153060609606975676)))) (node (node (node (node (lf 286731) (lf 141304358756543) (lf 286731) (lf 286731)) (node (lf 35736342732817) (lf 7084324422609508073488) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691307167) (lf 7600977388355065577518) (lf 106115691307167) (lf 106115691307167)) (lf 141302345441441)) (node (node (lf 42333143965709) (lf 3195149) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204361732267) (lf 1080969471201902616) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468229559387799624) (lf 1144024264971288648) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 8389533797)) (node (node (lf 9731956873) (lf 3211591) (lf 9731956873) (lf 9731956873)) (node (lf 12282405011) (lf 9371909845535072895004) (lf 12282405011) (lf 12282405011)) (lf 16175079625) (lf 16846348531)) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 95507501207548606221221916) (lf 7084360466799689891884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136354476007638) (lf 113643491687329514818043960))) (node (node (node (lf 4630618117) (lf 70927023808625) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454623) (lf 9371810759746200797200) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 9372062977818008420398) (lf 1581121) (lf 1581121)) (lf 1990885)) (node (node (lf 112711552835717) (lf 3195157) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 131948912214040) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296242312) (lf 1144046255204073556) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 69826572574767)) (node (node (lf 1269907) (lf 3440987) (lf 1269907) (lf 1269907)) (node (lf 65425170178103) (lf 7895990176750040891422) (lf 65425170178103) (lf 65425170178103)) (lf 5973385285) (lf 112434676557187076642734132)) (node (node (lf 88521223397517) (lf 927827290380066844) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 9150449846254446313516) (lf 106115557138605) (lf 106115557138605)) (lf 2056403) (lf 141303956054201))) (node (node (node (lf 11208417415) (lf 116061638510497148659695680) (lf 11208417415) (lf 11208417415)) (node (lf 12282355879) (lf 774704900767711256) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695649) (lf 8855355991966666555450) (lf 141300197695649) (lf 141300197695649)) (lf 16443547813)) (node (node (lf 43433863667727) (lf 3244321) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 7379472334386467536924) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 1540156) (lf 13758931085) (lf 13758931085)) (lf 140203773485263)) (node (node (lf 10182981059645553180690) (lf 3178861) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8120705081) (lf 864777995511398430) (lf 8120705081) (lf 8120705081)) (lf 135804116164759) (lf 69827109511255)) (node (node (lf 34636831121423) (lf 927847081589604387) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 9150666019036560490540) (lf 35738356244535) (lf 35738356244535)) (lf 6510338135) (lf 8658067573))) (node (node (node (lf 5033517067) (lf 9482770506746634698944) (lf 5033517067) (lf 5033517067)) (node (lf 1450121) (lf 927836086473162776) (lf 1450121) (lf 1450121)) (node (lf 46734412128261) (lf 1080969471202066496) (lf 46734412128261) (lf 46734412128261)) (lf 16175145189)) (node (node (lf 6420178585566483398790) (lf 3162431) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 9297978754052024352796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 13893214409) (lf 13577380161132323209264)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916399583387) (lf 8855401012569777553438) (lf 103916399583387) (lf 103916399583387)) (lf 66526426865737) (lf 140204444672183)) (node (node (lf 122608365592719) (lf 1080943082922508304) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672815) (lf 7527109347266800336942) (lf 69823216672815) (lf 69823216672815)) (lf 1843297) (lf 1153060609204125884)))) (node (node (node (node (lf 1138821) (lf 140204310388927) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 7084333429808762830864) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309471) (lf 8265069182209072152622) (lf 105015911309471) (lf 105015911309471)) (lf 876645)) (node (node (lf 81000833945388945089052676) (lf 3326221) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438154) (lf 109956800512024) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468229559387799558) (lf 8855446073854818779212) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 7583932461)) (node (node (lf 9731940489) (lf 3342663) (lf 9731940489) (lf 9731940489)) (node (lf 133053390684306) (lf 9372080982320913285148) (lf 133053390684306) (lf 133053390684306)) (lf 1080987069697327304) (lf 1990867)) (node (node (lf 12550643867) (lf 3416479) (lf 12550643867) (lf 12550643867)) (node (lf 95509714816837451367415836) (lf 9297978762848117375020) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 778333) (lf 136905775554793))) (node (node (node (lf 11074117765) (lf 70927023743041) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821505680) (lf 9371864802941729341456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 70922862583841) (lf 9371810779537410097204) (lf 70922862583841) (lf 70922862583841)) (lf 1892547)) (node (node (lf 7527046280383705464964) (lf 3326229) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1144031961552699416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980235) (lf 9298240000213807661152) (lf 13758980235) (lf 13758980235)) (lf 69826438094895)) (node (node (lf 5704458259) (lf 3408225) (lf 5704458259) (lf 5704458259)) (node (lf 16577405111) (lf 9297942726354516951070) (lf 16577405111) (lf 16577405111)) (lf 1761367) (lf 139104933028021)) (node (node (lf 121506840682637) (lf 900827138461597726) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472877) (lf 8855355984270085161004) (lf 139101174472877) (lf 139101174472877)) (lf 2056347) (lf 9445854497302006923448))) (node (node (node (lf 4899151881) (lf 116061638501487749844697152) (lf 4899151881) (lf 4899151881)) (node (lf 1035927981531652230) (lf 85767544340504) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9445602264933595545760) (lf 9298167921729048674362) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7986864231)) (node (node (lf 81605370723245044590043146) (lf 3162411) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403384971431) (lf 9371720694350722990108) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 1949806) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298023791147809767454) (lf 16711622839) (lf 16711622839)) (lf 1108004270019068054) (lf 69826975260727)) (node (node (lf 88521357615247) (lf 927853678659469347) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211759) (lf 9372062976718496792620) (lf 35738356211759) (lf 35738356211759)) (lf 6376054863) (lf 141304224768245))) (node (node (node (lf 11476770955) (lf 3195139) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009300832780424) (lf 864786790262095896) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 11953940565910847266820) (lf 9298122889031309770816) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16712016073)) (node (node (lf 7600842271574581174406) (lf 3326271) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 8855301932278463594524) (lf 11879702701) (lf 11879702701)) (lf 15101190345) (lf 16175194289)) (node (node (lf 118209782210711) (lf 3228021) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845889723) (lf 9371954882630858309662) (lf 16845889723) (lf 16845889723)) (lf 53332287234073) (lf 9372063017957968363734)) (node (node (lf 8191210140627843104910) (lf 7084252365015470014480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891438) (lf 8855274920576303972398) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 12987084341976450695200) (lf 70927023726655))))) (node (node (node (node (node (lf 90117) (lf 141304358985975) (lf 90117) (lf 90117)) (node (lf 18144022437905) (lf 6346391609265000529936) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691405495) (lf 7600923345159537033262) (lf 106115691405495) (lf 106115691405495)) (lf 15101321377)) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 58827831894059) (lf 1135002771930857496) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449960491)) (node (node (lf 10035172900632860393480) (lf 3178821) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11879686289) (lf 9371846795140289593372) (lf 11879686289) (lf 11879686289)) (lf 16174932113) (lf 7986913395)) (node (node (lf 963870385950048390) (lf 3211639) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 6862972516317008347180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 103972048106303450790821912) (lf 9372058511608756486326))) (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 9371729694952907980816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551833759) (lf 8855446057362144362542) (lf 140200551833759) (lf 140200551833759)) (lf 843811)) (node (node (lf 112711552835723) (lf 3293455) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094009387) (lf 1080976068271767576) (lf 4094009387) (lf 4094009387)) (node (lf 14564270277) (lf 9298276018015710412876) (lf 14564270277) (lf 14564270277)) (lf 13429734147099646853164)) (node (node (lf 11879587985) (lf 3178841) (lf 11879587985) (lf 11879587985)) (node (lf 16443187381) (lf 8264916051025648255006) (lf 16443187381) (lf 16443187381)) (lf 1080987069563076752) (lf 66528305913909)) (node (node (lf 1286173) (lf 3244417) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 7379562415175108132908) (lf 139101174472891) (lf 139101174472891)) (lf 2056413) (lf 141303956299961))) (node (node (node (lf 1543626759) (lf 70926889525345) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 9371909838938003128336) (lf 352291) (lf 352291)) (node (lf 106115691421881) (lf 9298023804341949300790) (lf 106115691421881) (lf 106115691421881)) (lf 1876069)) (node (node (lf 25839664226315) (lf 3293463) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637770743823) (lf 6420178592157042720796) (lf 34637770743823) (lf 34637770743823)) (node (lf 5167996997) (lf 9372081028500401651824) (lf 5167996997) (lf 5167996997)) (lf 110621361578709332299202606)) (node (node (lf 5704491033) (lf 3539297) (lf 5704491033) (lf 5704491033)) (node (lf 12282290327) (lf 8855256897381701435422) (lf 12282290327) (lf 12282290327)) (lf 7986667543) (lf 1135043461982863540)) (node (node (lf 990895282853224602) (lf 1135014319085289502) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905906333) (lf 1144008871808499756) (lf 139100905906333) (lf 139100905906333)) (lf 15101305037) (lf 16980598971))) (node (node (node (lf 900799099506311300) (lf 141304358969569) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515687) (lf 864777994168942616) (lf 1515687) (lf 1515687)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (lf 16577847527)) (node (node (lf 96217938927759) (lf 3326251) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 9150368772665060474908) (lf 131403384938639) (lf 131403384938639)) (lf 16040714443) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 3260783) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 7896125284738862252062) (lf 1531963) (lf 1531963)) (lf 48934106603593) (lf 113039213253971786519461942)) (node (node (lf 122606352326799) (lf 1135020364117164067) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823350956063) (lf 7600878309163263246382) (lf 69823350956063) (lf 69823350956063)) (lf 14967038159) (lf 141304224522429)))) (node (node (node (node (lf 155655) (lf 141304358953151) (lf 155655) (lf 155655)) (node (lf 53328528793617) (lf 8855148803294062952464) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115691372719) (lf 9150449847353957941294) (lf 106115691372719) (lf 106115691372719)) (lf 141302345474209)) (node (node (lf 15944059559941) (lf 3350935) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 927847081589604376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6912860233) (lf 9372081002112122585152) (lf 6912860233) (lf 6912860233)) (lf 16846250155)) (node (node (lf 88520417992845) (lf 3293509) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686353) (lf 1144000075715477532) (lf 16174686353) (lf 16174686353)) (lf 16175079629) (lf 16846332147)) (node (node (lf 5972893719) (lf 3309943) (lf 5972893719) (lf 5972893719)) (node (lf 33539064438813) (lf 9297942734051098345516) (lf 33539064438813) (lf 33539064438813)) (lf 136903762043081) (lf 70926621139033))) (node (node (node (lf 873778601320824964) (lf 2105473) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 106113677910173) (lf 8265006115321614434320) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751548574) (lf 9298239972726016966702) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 13060808272824844976162)) (node (node (lf 112710479126669) (lf 3457297) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1135020364117164056) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 9150666037728258162766) (lf 119310502109321) (lf 119310502109321)) (lf 1957999)) (node (node (lf 10403111059) (lf 3293529) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460773) (lf 7084333437505344225310) (lf 134702859460773) (lf 134702859460773)) (lf 1089988771729391762) (lf 112434676557187077582389300)) (node (node (lf 33537319477261) (lf 85764256006168) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399599773) (lf 7896071249239915102252) (lf 103916399599773) (lf 103916399599773)) (lf 2056415) (lf 141303956283609))) (node (node (node (lf 10134560903) (lf 70926621089857) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 9298239956233342550032) (lf 12148056197) (lf 12148056197)) (node (lf 106115557105825) (lf 8855301948771138011194) (lf 106115557105825) (lf 106115557105825)) (lf 16443580645)) (node (node (lf 43432789811215) (lf 3522847) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 6420241642551826022428) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980237) (lf 1228822) (lf 13758980237) (lf 13758980237)) (lf 140203907735759)) (node (node (lf 5704687645) (lf 3260771) (lf 5704687645) (lf 5704687645)) (node (lf 135801968320663) (lf 9150422816960100646942) (lf 135801968320663) (lf 135801968320663)) (lf 135804653084887) (lf 2023543)) (node (node (lf 1302559) (lf 878307492130979886) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 9150593961442522431532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832738461) (lf 9372081034555501134010))) (node (node (node (lf 1812062219) (lf 9482770506747171700960) (lf 1812062219) (lf 1812062219)) (node (lf 1351817) (lf 1116979577059786776) (lf 1351817) (lf 1351817)) (node (lf 55530505183301) (lf 927847081992372288) (lf 55530505183301) (lf 55530505183301)) (lf 7584161865)) (node (node (lf 96217938911367) (lf 3277117) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 8264952078723155656732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16040714383) (lf 1974385)) (node (node (lf 84023517546404981246148614) (lf 3375473) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107371) (lf 9298077834343338311710) (lf 12685107371) (lf 12685107371)) (lf 53332287332425) (lf 140204444672243)) (node (node (lf 105014031999119) (lf 1117015860944044067) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 9371765740242601426990) (lf 34638576082975) (lf 34638576082975)) (lf 14966972575) (lf 9445872513900345000124)))) (node (node (node (node (lf 286739) (lf 140204578889967) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 9297933711458680799248) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200686117039) (lf 8855355985369596788782) (lf 140200686117039) (lf 140200686117039)) (lf 17248821409)) (node (node (lf 42334217707533) (lf 3244301) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 1116998268757737496) (lf 129205167038635) (lf 129205167038635)) (node (lf 1468220762757857286) (lf 9372026963314640552008) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 7584129101)) (node (node (lf 97317584773263) (lf 3227975) (lf 97317584773263) (lf 97317584773263)) (node (lf 102266796671122) (lf 8855446047466539712540) (lf 102266796671122) (lf 102266796671122)) (lf 15101141137) (lf 16577880275)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919687724) (lf 9297969755648862617644) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 136354006221000) (lf 113643749955258445145505848))) (node (node (node (lf 565253) (lf 70927023808609) (lf 565253) (lf 565253)) (node (lf 123705863938193) (lf 8855337954478412857360) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356260913) (lf 9372080992216517935150) (lf 35738356260913) (lf 35738356260913)) (lf 1876163)) (node (node (lf 112711552966797) (lf 3227925) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 136347495596056) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 1135043453861691476) (lf 5302231115) (lf 5302231115)) (lf 62129856700463)) (node (node (lf 1728659) (lf 3539291) (lf 1728659) (lf 1728659)) (node (lf 65425170161687) (lf 8264925058224903012382) (lf 65425170161687) (lf 65425170161687)) (lf 7852466261) (lf 139104933028083)) (node (node (lf 103914654638235) (lf 1135014318951071772) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 9298023798844391161900) (lf 106115557138589) (lf 106115557138589)) (lf 1728667) (lf 9445854497302812360920))) (node (node (node (lf 747680011046158471) (lf 116061638510497148659564608) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11745419399) (lf 783712100156669976) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 9371864826031473524794) (lf 141300197630113) (lf 141300197630113)) (lf 15369543845)) (node (node (lf 81604190059559036492267526) (lf 3277089) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 7600833263271384809500) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 1556542) (lf 14832738445) (lf 14832738445)) (lf 140203773485231)) (node (node (lf 10182981059645284696068) (lf 3195245) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8120639513) (lf 8265006123018195828766) (lf 8120639513) (lf 8120639513)) (lf 135804653068439) (lf 69827109511223)) (node (node (lf 34636696838159) (lf 963875879145439267) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244527) (lf 9298239971626505338924) (lf 35738356244527) (lf 35738356244527)) (lf 6510338127) (lf 70926889558077))) (node (node (node (lf 80396297311661228071944203) (lf 9482770504547611443392) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1908913) (lf 963864884028997656) (lf 1908913) (lf 1908913)) (node (lf 11953940565911115726917) (lf 1135012667535818816) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16712016101)) (node (node (lf 7600770206283894702214) (lf 3211583) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 7084387479601361141788) (lf 1450033) (lf 1450033)) (lf 15101190349) (lf 141303419363561)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (node (lf 138001394393259) (lf 9150548917749667250206) (lf 138001394393259) (lf 138001394393259)) (lf 48933972287513) (lf 136905775308983)) (node (node (lf 7010483411371519295630) (lf 5829873768000938803216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672799) (lf 837765193840148526) (lf 69823216672799) (lf 69823216672799)) (lf 70925010280481) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 140204310257855) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 8264925050528321617936) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551866551) (lf 8855364992568851546158) (lf 140200551866551) (lf 140200551866551)) (lf 942181)) (node (node (lf 81000834017446539126980612) (lf 3162383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204810) (lf 963880277192015896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (lf 8389435469)) (node (node (lf 97317584773261) (lf 3424585) (lf 97317584773261) (lf 97317584773261)) (node (lf 133053390700690) (lf 6715389548831227346974) (lf 133053390700690) (lf 133053390700690)) (lf 1008919579920498832) (lf 2007157)) (node (node (lf 10671579283) (lf 3359103) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899516968988) (lf 9371765739143089799212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 761931) (lf 136905775554777))) (node (node (node (lf 13221601413) (lf 70927023611969) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079196) (lf 8855364976076177129488) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 9298239976024551850036) (lf 70922862567457) (lf 70922862567457)) (lf 1990891)) (node (node (lf 7527046286980976582794) (lf 3162391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123788) (lf 1117024657037197336) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15772278987) (lf 9372026976508780085344) (lf 15772278987) (lf 15772278987)) (lf 110621361578709332567834702)) (node (node (lf 3557007379) (lf 3440993) (lf 3557007379) (lf 3557007379)) (node (lf 135802102669463) (lf 9371729702649489375262) (lf 135802102669463) (lf 135802102669463)) (lf 7986683991) (lf 136905641205941)) (node (node (lf 121508719763613) (lf 918821190502735902) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 9371864818334892130348) (lf 139101174472861) (lf 139101174472861)) (lf 9224371956932425629850) (lf 9445854496202495295672))) (node (node (node (lf 9731907719) (lf 141304359002361) (lf 9731907719) (lf 9731907719)) (node (lf 466993) (lf 963856087935844376) (lf 466993) (lf 466993)) (node (lf 9445602264933595480224) (lf 9298239979323086733370) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 909415)) (node (node (lf 81605370723245044590043142) (lf 3195179) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 6862972507520915324956) (lf 105015105904783) (lf 105015105904783)) (node (lf 7449731147) (lf 1998964) (lf 7449731147) (lf 7449731147)) (lf 131407143362735)) (node (node (lf 30238247673875) (lf 3342701) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526453) (lf 9371810767442782191646) (lf 12953526453) (lf 12953526453)) (lf 1108007568621101206) (lf 65428660084791)) (node (node (lf 88521357582479) (lf 113255335444515) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 9372080991117006307372) (lf 35738356211743) (lf 35738356211743)) (lf 8523604047) (lf 141304224768189))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 927837185984806936) (lf 1400875) (lf 1400875)) (node (lf 11953940565911115702276) (lf 8855446067257749012544) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9150666052579048063176)) (node (node (lf 7600842271574514024582) (lf 3350935) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460911) (lf 9150449837458353291292) (lf 12953460911) (lf 12953460911)) (lf 16174932169) (lf 17248952553)) (node (node (lf 118209782145159) (lf 3277173) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015911211163) (lf 9298239963929923944478) (lf 105015911211163) (lf 105015911211163)) (lf 66526963769369) (lf 9372063017957968363702)) (node (node (lf 8191210140627843072142) (lf 7600761199080276983824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856891422) (lf 9150422825756193669166) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 12987084341976450662432) (lf 69827243663423))))) (node (node (node (node (node (lf 155653) (lf 141304358985967) (lf 155653) (lf 155653)) (node (lf 35736342749209) (lf 6420178585559972954128) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405487) (lf 864786791604420654) (lf 106115691405487) (lf 106115691405487)) (lf 15101305049)) (node (node (lf 13624500363) (lf 3293443) (lf 13624500363) (lf 13624500363)) (node (lf 90067113590792198824411146) (lf 1144009971319816216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026930679425286276) (lf 9372026958916594040896) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16846282987)) (node (node (lf 10035244966473436872716) (lf 3195205) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16174686381) (lf 9371864809538799108124) (lf 16174686381) (lf 16174686381)) (lf 15101173961) (lf 8255348851)) (node (node (lf 963870386419851398) (lf 3228023) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (lf 103972048137830297584074776) (lf 2039929))) (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 7600896307069098344464) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551768223) (lf 9150593962542034059310) (lf 140200551768223) (lf 140200551768223)) (lf 942187)) (node (node (lf 86321394720901) (lf 3326223) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251149) (lf 113255335444504) (lf 3020251149) (lf 3020251149)) (node (lf 15638012101) (lf 9372062994310682837068) (lf 15638012101) (lf 15638012101)) (lf 13429788193594112835628)) (node (node (lf 6493974569610265067656) (lf 3211609) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058213) (lf 8855211861385427648542) (lf 12685058213) (lf 12685058213)) (lf 5839167571) (lf 68727329300565)) (node (node (lf 4093878299) (lf 3277185) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 7527136367765052981292) (lf 103916399665325) (lf 103916399665325)) (lf 1810587) (lf 136905775456473))) (node (node (node (lf 122887) (lf 70926889525313) (lf 122887) (lf 122887)) (node (lf 12148121765) (lf 8855446040869469945872) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421857) (lf 9371810780636921724982) (lf 106115691421857) (lf 106115691421857)) (lf 958565)) (node (node (lf 43431850270731) (lf 3326231) (lf 43431850270731) (lf 43431850270731)) (node (lf 61027123585067) (lf 7084261378811794538524) (lf 61027123585067) (lf 61027123585067)) (node (lf 5167947789) (lf 9372081032898448162936) (lf 5167947789) (lf 5167947789)) (lf 110621361574202983892762670)) (node (node (lf 5704458245) (lf 3162467) (lf 5704458245) (lf 5704458245)) (node (lf 16577388711) (lf 7084387480700872769566) (lf 16577388711) (lf 16577388711)) (lf 103367511432038939215151126) (lf 1117027414004498612)) (node (node (lf 8117414157133615939724) (lf 1144001175226703902) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084401006900703232156) (lf 8265105209906579554348) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16980386013) (lf 17114816755))) (node (node (node (lf 1138699) (lf 141304358969537) (lf 1138699) (lf 1138699)) (node (lf 1908903) (lf 927828389891653656) (lf 1908903) (lf 1908903)) (node (lf 1728707) (lf 8855355995265201438784) (lf 1728707) (lf 1728707)) (lf 16040911015)) (node (node (lf 113810124972175) (lf 3178813) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 9297942725255005323292) (lf 131404458745999) (lf 131404458745999)) (lf 13893197967) (lf 9372026984762365821102)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 8265060166213724373022) (lf 34638710399019) (lf 34638710399019)) (lf 53332287348809) (lf 113038991888536552793096246)) (node (node (lf 87421577519247) (lf 1144027563506122787) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 8264961095818015064110) (lf 34638576148527) (lf 34638576148527)) (lf 17114587351) (lf 139104664395965)))) (node (node (node (node (lf 286727) (lf 141304358887647) (lf 286727) (lf 286727)) (node (lf 18143888220177) (lf 9297870661063897497616) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691372703) (lf 9298023799943902789678) (lf 106115691372703) (lf 106115691372703)) (lf 17248821465)) (node (node (lf 42332338626565) (lf 3522827) (lf 42332338626565) (lf 42332338626565)) (node (lf 90068884532267569981440010) (lf 105558753935384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198279) (lf 927851480038883400) (lf 5302198279) (lf 5302198279)) (lf 15772246187)) (node (node (lf 97316511015053) (lf 3342661) (lf 97316511015053) (lf 97316511015053)) (node (lf 8855301943827497320592) (lf 9150548916650155622428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101173905) (lf 16443662547)) (node (node (lf 48930482233367) (lf 3342711) (lf 48930482233367) (lf 48930482233367)) (node (lf 68723839311925) (lf 9371729710346070769708) (lf 68723839311925) (lf 68723839311925)) (lf 136904298930377) (lf 70926621122649))) (node (node (node (lf 1089541) (lf 70927023841393) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 8855301925681393827856) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751483038) (lf 9372026949020989390894) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1892581)) (node (node (lf 95118293049477) (lf 3522833) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 1144027563506122776) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 9372026966613175435342) (lf 15638143177) (lf 15638143177)) (lf 62129856929871)) (node (node (lf 1237139) (lf 3342681) (lf 1237139) (lf 1237139)) (node (lf 1098981675520925860) (lf 7600842271570151194654) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 5704933445) (lf 112434528969722038816768052)) (node (node (lf 4093878285) (lf 117653515821080) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021037) (lf 8265006130714777223212) (lf 139100906021037) (lf 139100906021037)) (lf 1826971) (lf 136905641107641))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 10134610055) (lf 10134610055)) (node (lf 15369412773) (lf 9372026932528314974224) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728433) (lf 9298023806540972556346) (lf 141300197728433) (lf 141300197728433)) (lf 15638241477)) (node (node (lf 43433863553039) (lf 3178785) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 6715389547731715719196) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1310752) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735727)) (node (node (lf 10182836931263069306884) (lf 3309923) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610110881943) (lf 66528440377431)) (node (node (lf 18144022421519) (lf 1080966172666970147) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808193998979228) (lf 9298167914032467279916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980353181) (lf 2072701))) (node (node (node (lf 2885804043) (lf 9482770506747171700928) (lf 2885804043) (lf 2885804043)) (node (lf 1908901) (lf 1134993975837704216) (lf 1908901) (lf 1908901)) (node (lf 42336097181701) (lf 8855365002464456196160) (lf 42336097181701) (lf 42336097181701)) (lf 8121032777)) (node (node (lf 113810124955783) (lf 3309885) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651726) (lf 9297969746852769595420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 131405532717199) (lf 7584211049)) (node (node (lf 84023517546408279848181766) (lf 3457393) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107355) (lf 9371864810638310735902) (lf 12685107355) (lf 12685107355)) (lf 66526963769429) (lf 140204444672231)) (node (node (lf 122606218043535) (lf 1144050653250650147) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705583) (lf 7084387489496965791790) (lf 69823216705583) (lf 69823216705583)) (lf 17114587295) (lf 1153060609606779068)))) (node (node (node (node (lf 9518673074317735018500) (lf 140204578889919) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 35736342700049) (lf 9371720687753653223440) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117023) (lf 9371864819434403758126) (lf 140200686117023) (lf 140200686117023)) (lf 9445746397716005191840)) (node (node (lf 42334217805837) (lf 3260685) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 1135012667535654936) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1468229558850879494) (lf 8855365009061525962828) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 8389533773)) (node (node (lf 10805715087) (lf 3260743) (lf 10805715087) (lf 10805715087)) (node (lf 133053390700724) (lf 9371954881531346681884) (lf 133053390700724) (lf 133053390700724)) (lf 16174882961) (lf 2023667)) (node (node (lf 10671595675) (lf 3187075) (lf 10671595675) (lf 10671595675)) (node (lf 95509714830349899919687708) (lf 9371756731943835041836) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1117015867454570696) (lf 113643749955257345633878072))) (node (node (node (lf 9463472261) (lf 70927023808577) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 9371846788543219826704) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356260897) (lf 9150449850652492824628) (lf 35738356260897) (lf 35738356260897)) (lf 1925351)) (node (node (lf 6346382602072256233604) (lf 3277077) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1080981565829988376) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 1144050653250650196) (lf 13893214411) (lf 13893214411)) (lf 69826438324303)) (node (node (lf 1946361875) (lf 3318163) (lf 1946361875) (lf 1946361875)) (node (lf 12819308727) (lf 8855220868584682405918) (lf 12819308727) (lf 12819308727)) (lf 6241820741) (lf 136905641320629)) (node (node (lf 103914386186381) (lf 837756396002107422) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 9371810775139363586092) (lf 139101174472885) (lf 139101174472885)) (lf 2056395) (lf 9445854497302812360888))) (node (node (node (lf 1677860873) (lf 116061638510497148122693696) (lf 1677860873) (lf 1677860873)) (node (lf 15503581351) (lf 810733698323546136) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 9371909862027747311674) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1099005867796758692)) (node (node (lf 81605370651179753903570950) (lf 3293473) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904807) (lf 7895981168451274506268) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 1605700) (lf 121509793800333) (lf 121509793800333)) (lf 131407411798191)) (node (node (lf 10182981059645553131524) (lf 3244397) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12416639157) (lf 8855301933377975222302) (lf 12416639157) (lf 12416639157)) (lf 1108007568621101266) (lf 66528440148023)) (node (node (lf 86441664369572614550798350) (lf 1135014321366990912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738356244511) (lf 9372026947921477763116) (lf 35738356244511) (lf 35738356244511)) (lf 8523620447) (lf 8658067517))) (node (node (node (lf 9597722763) (lf 9482761497348356702400) (lf 9597722763) (lf 9597722763)) (node (lf 1515657) (lf 1080958476085461016) (lf 1515657) (lf 1515657)) (node (lf 11953868503918762827780) (lf 1144019866924777536) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16712081641)) (node (node (lf 7600842263877932630150) (lf 3244351) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 7379562406379015110684) (lf 3288719377) (lf 3288719377)) (lf 16174932173) (lf 16175194345)) (node (node (lf 100615985488007) (lf 3178869) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819325099) (lf 9371909846634584522782) (lf 12819325099) (lf 12819325099)) (lf 66526426865689) (lf 140204310323415)) (node (node (lf 8191075032088930599054) (lf 6420169578360718196752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216607263) (lf 7896044228741662457902) (lf 69823216607263) (lf 69823216607263)) (lf 12987084341976450695256) (lf 70927023792239)))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 8855220860888101011472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911243935) (lf 9150512897748741242926) (lf 105015911243935) (lf 105015911243935)) (lf 827427)) (node (node (lf 81000834017453136398098442) (lf 3211535) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944579064422538) (lf 1080973869248479256) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5973286981) (lf 9371954907919625748556) (lf 5973286981) (lf 5973286981)) (lf 8389238829)) (node (node (lf 10805715085) (lf 3391821) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (lf 1080977173958426768) (lf 66528306159669)) (node (node (lf 10671579275) (lf 3383707) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187765) (lf 7084387488397454164012) (lf 106115557187765) (lf 106115557187765)) (lf 104576584825608356753915930) (lf 136905775554745))) (node (node (node (lf 13221798021) (lf 70926889590897) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 9150512881256066826256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241696) (lf 9372026952319524274228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925315)) (node (node (lf 7527046286980775231620) (lf 3211543) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 1135039055815114776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893197963) (lf 9372063005305799114848) (lf 13893197963) (lf 13893197963)) (lf 110621361578709332567834670)) (node (node (lf 5704491027) (lf 3473761) (lf 5704491027) (lf 5704491027)) (node (lf 12819292327) (lf 7084360459103108497438) (lf 12819292327) (lf 12819292327)) (lf 5973401623) (lf 139104664461493)) (node (node (lf 121508719730829) (lf 918841536971112478) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9298086849239174463532) (lf 103915996946589) (lf 103915996946589)) (lf 6510321749) (lf 8523833403))) (node (node (node (lf 13490004103) (lf 141304359002353) (lf 13490004103) (lf 13490004103)) (node (lf 860209) (lf 1080949679992307736) (lf 860209) (lf 860209)) (node (lf 9445602264933327044768) (lf 900825484228100160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 974951)) (node (node (lf 81605370723245044522893318) (lf 3244331) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458746027) (lf 7084333436405832597532) (lf 131404458746027) (lf 131404458746027)) (node (lf 7449862223) (lf 2015350) (lf 7449862223) (lf 7449862223)) (lf 140203773255855)) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 7527172388865490616350) (lf 16711622837) (lf 16711622837)) (lf 1108007568553951382) (lf 69826975031351)) (node (node (lf 105014166282391) (lf 963883575726948387) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956087) (lf 7084360467899201519662) (lf 69823350956087) (lf 69823350956087)) (lf 15101321431) (lf 139105067245757))) (node (node (node (lf 10403045515) (lf 3227907) (lf 10403045515) (lf 10403045515)) (node (lf 32438747504683) (lf 95663149137944) (lf 32438747504683) (lf 32438747504683)) (node (lf 125907840344261) (lf 9150593972437638709312) (lf 125907840344261) (lf 125907840344261)) (lf 1925227)) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 9298023790048298139676) (lf 11879702673) (lf 11879702673)) (lf 13893181585) (lf 17248952497)) (node (node (lf 819742003734659206) (lf 3309941) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 138001528610987) (lf 9372026940224896368670) (lf 138001528610987) (lf 138001528610987)) (lf 66526426767385) (lf 9372063017957968232630)) (node (node (lf 8191210140077751713934) (lf 8855139796094808195088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856825886) (lf 9297996778346138517550) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 12987084341976316444704) (lf 69826975227967))))) (node (node (node (node (node (lf 286725) (lf 141304358953199) (lf 286725) (lf 286725)) (node (lf 53328528793625) (lf 7084261372214724771856) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405471) (lf 8265006131814288850990) (lf 106115691405471) (lf 106115691405471)) (lf 17248821469)) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622626) (lf 100061195714584) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1026932878448541828) (lf 9298276011418640646208) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943819)) (node (node (lf 10035244966473436872712) (lf 3227973) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12953460881) (lf 927827290783072284) (lf 12953460881) (lf 12953460881)) (lf 16174915785) (lf 13651140118578579005522)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723839311931) (lf 7527055302971760164908) (lf 68723839311931) (lf 68723839311931)) (lf 123709622509769) (lf 70926621139061))) (node (node (node (lf 1597579) (lf 9445881518900173848766) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972785569808) (lf 7600923328666862616592) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7084410014100092207262) (lf 9298167915131978907694) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 876579)) (node (node (lf 95117487743109) (lf 3375377) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009357) (lf 963883575726948376) (lf 4094009357) (lf 4094009357)) (node (lf 13490495625) (lf 9372081008709192351820) (lf 13490495625) (lf 13490495625)) (lf 13429788190295175299116)) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (node (lf 16443220149) (lf 9297933719155262193694) (lf 16443220149) (lf 16443220149)) (lf 16309215443) (lf 68727329169461)) (node (node (lf 2214830093) (lf 3309953) (lf 2214830093) (lf 2214830093)) (node (lf 103916399665309) (lf 7600923344060025405484) (lf 103916399665309) (lf 103916399665309)) (lf 1827027) (lf 136905775325369))) (node (node (node (lf 188423) (lf 70926889394241) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 9298167898639304491024) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744829) (lf 900819986669961270) (lf 141300197744829) (lf 141300197744829)) (lf 827461)) (node (node (lf 43431850270727) (lf 3424537) (lf 43431850270727) (lf 43431850270727)) (node (lf 61026049810447) (lf 9297870667660967264284) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249052438445024641036) (lf 1146892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 140203907735787)) (node (node (lf 5704687641) (lf 3195235) (lf 5704687641) (lf 5704687641)) (node (lf 16577388695) (lf 7527109338470707314718) (lf 16577388695) (lf 16577388695)) (lf 135804250415315) (lf 1135041812513980596)) (node (node (lf 990895282651873420) (lf 864785690750451747) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 9150548925446248644652) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15101304989) (lf 17114816747))) (node (node (node (lf 1006739467) (lf 141304224751857) (lf 1006739467) (lf 1006739467)) (node (lf 1450149) (lf 86867055984664) (lf 1450149) (lf 1450149)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (lf 16577781927)) (node (node (lf 96217938911371) (lf 3195197) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 9371729701549977747484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16040845519) (lf 9372026984762097385646)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819341499) (lf 8855355976573503766558) (lf 12819341499) (lf 12819341499)) (lf 53332287348761) (lf 113039213253971785714155574)) (node (node (lf 105014032031895) (lf 1008923970718318627) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 8855256906177794457646) (lf 34638576148511) (lf 34638576148511)) (lf 14967038111) (lf 1153060609606975708)))) (node (node (node (node (lf 155659) (lf 141304358887615) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 6420241635954756255760) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117047) (lf 9371810776238875213870) (lf 140200686117047) (lf 140200686117047)) (lf 15101272225)) (node (node (lf 24740957921293) (lf 3178765) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816082665643) (lf 963875879145439256) (lf 102816082665643) (lf 102816082665643)) (node (lf 6912925775) (lf 1135017065582329928) (lf 6912925775) (lf 6912925775)) (lf 7584178253)) (node (node (lf 9731956877) (lf 3162439) (lf 9731956877) (lf 9731956877)) (node (lf 12550856885) (lf 9298122869240100470812) (lf 12550856885) (lf 12550856885)) (lf 16174915729) (lf 2007283)) (node (node (lf 5972959257) (lf 3375481) (lf 5972959257) (lf 5972959257)) (node (lf 68723570745373) (lf 6715425585324827770924) (lf 68723570745373) (lf 68723570745373)) (lf 123159866687688) (lf 113643749955258445950943320))) (node (node (node (lf 106501) (lf 70927023841377) (lf 106501) (lf 106501)) (node (lf 123705863954577) (lf 9298023783451228373008) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371806279240076607646) (lf 9298276001523035996206) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1925349)) (node (node (lf 112710479093893) (lf 3178773) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 117653516222488) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 9372062995410194464846) (lf 14564270217) (lf 14564270217)) (lf 69826572574799)) (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 783713202218582046) (lf 1499191) (lf 1499191)) (lf 64327403610181) (lf 112434676543674628493180980)) (node (node (lf 6241624093) (lf 711654505380560924) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021021) (lf 8855301941074556616748) (lf 139100906021021) (lf 139100906021021)) (lf 1728715) (lf 141303956185305))) (node (node (node (lf 11208351879) (lf 70926084087873) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631049348) (lf 9372080975723843518480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 141300197728417) (lf 9371810782835944980538) (lf 141300197728417) (lf 141300197728417)) (lf 16443547845)) (node (node (lf 43433863536651) (lf 3211553) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403519221931) (lf 7084324429206577840156) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832738501) (lf 1392682) (lf 14832738501) (lf 14832738501)) (lf 132507191861423)) (node (node (lf 10182981046451145162756) (lf 3342691) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3825655833) (lf 7600923336363444011038) (lf 3825655833) (lf 3825655833)) (lf 135804250415255) (lf 66528440377399)) (node (node (lf 34636831121431) (lf 1144016568389681187) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (lf 1135030266232406172) (lf 8389615677))) (node (node (node (lf 2885902347) (lf 9482770506747171569856) (lf 2885902347) (lf 2885902347)) (node (lf 1515697) (lf 864785690750451736) (lf 1515697) (lf 1515697)) (node (lf 55531042086981) (lf 9298086860234290741312) (lf 55531042086981) (lf 55531042086981)) (lf 16175145191)) (node (node (lf 113811198828687) (lf 3326269) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 9371756723147742019612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1071978770998050958) (lf 8657969263)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16845873339) (lf 1134993975838146590) (lf 16845873339) (lf 16845873339)) (lf 53332287332377) (lf 140204444672215)) (node (node (lf 122608365592727) (lf 927820693310210064) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638307647519) (lf 7379535394676855488558) (lf 34638307647519) (lf 34638307647519)) (lf 9371954918370892693662) (lf 1139548161054572732)))) (node (node (node (node (lf 1106053) (lf 140204310388959) (lf 1106053) (lf 1106053)) (node (lf 53328528744465) (lf 6862972500923845558288) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309487) (lf 927837186387722286) (lf 105015911309487) (lf 105015911309487)) (lf 843877)) (node (node (lf 80999653353768227677749252) (lf 3293453) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064430763) (lf 1144019866924613656) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1468229559387750406) (lf 9150548943038434689100) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 8389533741)) (node (node (lf 11879456911) (lf 3293511) (lf 11879456911) (lf 11879456911)) (node (lf 133053122248850) (lf 9372026939125384740892) (lf 133053122248850) (lf 133053122248850)) (lf 16175079569) (lf 2056435)) (node (node (lf 10537361547) (lf 3219847) (lf 10537361547) (lf 10537361547)) (node (lf 95509714830349899919622172) (lf 7084369473998944649260) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136354476007624) (lf 141303956300021))) (node (node (node (lf 13221568645) (lf 70927023743073) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745649808) (lf 8855355968876922372112) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862583869) (lf 9298023803242437673012) (lf 70922862583869) (lf 70922862583869)) (lf 1990887)) (node (node (lf 7526974222789667537028) (lf 3293461) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580123812) (lf 1117010363385823256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15772262603) (lf 9150666047623862812768) (lf 15772262603) (lf 15772262603)) (lf 61030076637231)) (node (node (lf 3556974611) (lf 3375457) (lf 3556974611) (lf 3556974611)) (node (lf 12416639127) (lf 9150368773764572102686) (lf 12416639127) (lf 12416639127)) (lf 7852433477) (lf 139104933028069)) (node (node (lf 103914654638221) (lf 864777994168983582) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557073053) (lf 9371846803936382615596) (lf 106115557073053) (lf 106115557073053)) (lf 1663131) (lf 9445854497302812229816))) (node (node (node (lf 4899086345) (lf 116061638510494949099438144) (lf 4899086345) (lf 4899086345)) (node (lf 12282290311) (lf 864776894657298456) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 8855446063959214129210) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1892455)) (node (node (lf 81605370723237347941498886) (lf 3326241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 1769560) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203773452495)) (node (node (lf 10182981059645553180676) (lf 3260781) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12953526455) (lf 9150449838557864919070) (lf 12953526455) (lf 12953526455)) (lf 999917878962176150) (lf 69826975260759)) (node (node (lf 88521357615255) (lf 927851479636181027) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823350956091) (lf 9298276000423524368428) (lf 69823350956091) (lf 69823350956091)) (lf 6510338079) (lf 8389566525))) (node (node (node (lf 10403029131) (lf 3162371) (lf 10403029131) (lf 10403029131)) (node (lf 1908921) (lf 1144008871808172056) (lf 1908921) (lf 1908921)) (node (lf 11953940561512800755716) (lf 9150548936441364922432) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16175145161)) (node (node (lf 7600842271574581174410) (lf 3277119) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703057) (lf 8265006121918684200988) (lf 7583703057) (lf 7583703057)) (lf 13893214353) (lf 17248952559)) (node (node (lf 118208171532423) (lf 3195253) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819325083) (lf 8855446048566051340318) (lf 12819325083) (lf 12819325083)) (lf 66526963769417) (lf 140204310192311)) (node (node (lf 8191210140627843104918) (lf 6641530507245635469328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 8264979110216524578862) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 12986944728738600517664) (lf 70927023792191)))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 9150368766067990708240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866527) (lf 9371873826633658515502) (lf 140200551866527) (lf 140200551866527)) (lf 876647)) (node (node (lf 81000834017453136196747268) (lf 3244303) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1144024264971190296) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 9298239989218691383372) (lf 4899512329) (lf 4899512329)) (lf 13429788193594113032268)) (node (node (lf 11879456909) (lf 3359055) (lf 11879456909) (lf 11879456909)) (node (lf 7852236853) (lf 7084324430306089467934) (lf 7852236853) (lf 7852236853)) (lf 1080987069697327248) (lf 64329148440629)) (node (node (lf 12550660251) (lf 3178881) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187757) (lf 8855274919476792344620) (lf 106115557187757) (lf 106115557187757)) (lf 1827037) (lf 141303956300009))) (node (node (node (lf 882795696314450053) (lf 70926889590881) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1008911880453079184) (lf 1080943082922999824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96718788228421268288176160) (lf 9298276004821570879540) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1990851)) (node (node (lf 7527046286980976582788) (lf 3227927) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 846773498580074636) (lf 1144046255204073496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634004080183119200394) (lf 9298276037806919712880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 110620845065368920025317422)) (node (node (lf 5704687635) (lf 3490145) (lf 5704687635) (lf 5704687635)) (node (lf 12819292311) (lf 7527091324072197799966) (lf 12819292311) (lf 12819292311)) (lf 65426915254295) (lf 1135043461982863588)) (node (node (lf 846764701413228684) (lf 927828389891694622) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100905971885) (lf 9371873825534146887724) (lf 139100905971885) (lf 139100905971885)) (lf 6510321741) (lf 17114833147))) (node (node (node (lf 13490004101) (lf 141304359002337) (lf 13490004101) (lf 13490004101)) (node (lf 1368229) (lf 1144000075715018776) (lf 1368229) (lf 1368229)) (node (lf 9445602263833815416992) (lf 8855337980866691924032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040927463)) (node (node (lf 87420906365067) (lf 3260715) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449731087) (lf 2097280) (lf 7449731087) (lf 7449731087)) (lf 9372026984762366017742)) (node (node (lf 47830836387863) (lf 3211631) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 900806792530427934) (lf 16711688377) (lf 16711688377)) (lf 1777753) (lf 113039213253971786519593046)) (node (node (lf 122606352326807) (lf 1008919572671741987) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356146207) (lf 9297969756748374245422) (lf 35738356146207) (lf 35738356146207)) (lf 17114603743) (lf 141304224719069))) (node (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 25841543503883) (lf 1008901980485435416) (lf 25841543503883) (lf 25841543503883)) (node (lf 1026932878649893058) (lf 9298167925027583557696) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909419)) (node (node (lf 9346855575561) (lf 3522881) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686383) (lf 9371810766343270563868) (lf 16174686383) (lf 16174686383)) (lf 16175079631) (lf 1153054011731804336)) (node (node (lf 963857191810515078) (lf 3342709) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550758555) (lf 9372062969021915398174) (lf 12550758555) (lf 12550758555)) (lf 103971162662587912732344344) (lf 9150697582724241866934)) (node (node (lf 1318945) (lf 9297861653864642740240) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 9371783754641110941742) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101321433) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p529911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bc31687fd0fee1b7e66c86df19bd107620e8cd28307060c6654d0d89be3432202c40519a5385e19b834304f1385632c86c4902b337440a8cd29c2704a402180149c23090c318862d008a01b424a80150cba383e0948dab99ba332c1a3877e88ff11fc66a429b854a36bc6d541c98106066414d41bf839216940df443f8036009405a443d887a096c21f40e781d6039c015404d809a01d40154e0d867e0c4a3c0c6350c761de23bec77d0c6e1e0236fc6f70dbd382e32384c5054a1a8a704c4d90922124c32d80451c0733642758cc88c2318442ef8e02830317b42f281809c0f12d42f485ba9c0b168c2cf8e03904a198c4114ac386be219422b43e19c060f8457383df15910f861f083e31585380e57f8add07ea2b1214ec4610992139425f4293852619020cbc19703320a72700c341062937fe1368273056d37f609881990631106e20d8316983b06046654c1b947a330441d8cb6947b213441a8cba9477072c07b8cc9147a28740688a3a947b032c0648c1a943f072c07b8cc9183a28f40688a1e983b03240658c1c8303060401081849bf72ac44258ab2817b02f46634dcd8086373216dc2db199137e60e581eb03ba33246668067020203526fbc5930a0a16426fac4650a921c342954df38602117a207c415081e05f2203c40719a537c62ff854d0b1d37be09881330b751cfe39f874706ba1ee26f6c70f0c8137ae48289971249111e2238cd2901f203c66c4de992aa25e64c38978914b222c45246f38de63362450cd9d0e59220e44188a086e30dcc1b885ba899b13346634de7998e332403a80b4917f22fc10f887f11a1379636f8cd891c7222c471441b88360c626f1c8db132e257a6f0c5c90e7d1ede38687468f671ecc13b87b681e703cc6644ddf8e523676484896512f536466ce88ba8e2b1c546c84ddd9302376e4ca89029bb322846ebc96511ed375600380030d020a8c14549579106255a46fc88311bd374e322895112ea3414395436986d2333a2b8c5710e553746162828c9b9f1c243cb877a9b9b07340b245718ae21cba6e5c2c901b937261588cd09b8f265445d410b821633226e2c7d51b870a8c3534dc18dd213d43704585831a17cc2c24dbf8a5e19242394dbd8e061e243af4dbb8cfa1a040b68cce9a9b1c0c6a64dab853e0a94667807f1b5536e633f86ba9b6f13ac37b80f98cc61b9a07bc0f7003e03e26dac09d12b2225e49a88969b67073c0b34db18d46236646c899512a136b66d682a31b5f0b7c6674dad853e0a9c1518cc7199e01d46d5c6890531363e16082c30dc61a246674005800a000c00081671b1e0372495cd8f01a9221e443892a9187230c49a898a90e321c466f487390e6337a6c1cd83122536a64ca890e9b4f215446a8935134d369611288bb132a23326d1c3fb117e261c47a4da19a7a23023cdc79b19ad226e4ca889a9b3f01e40154d9d932a248a407c80f19a5366e48b862b110e25326ccc461099a01ec25f4d97930e244a451c8a3126a259a6cac6451b271a8c34f829f0f9a0f323c1c7151ade1e0a6c8c3410f05363e44f8d8d930e22fa462c88b1189362e3c18cdc9b13193432982789b0f22ec4ca89749b0b26146c1c98712c1349e03c82b11a4d36063e687d10792111c66f4d7f89821a7a6b0c6631ac135f61ba8d769af711842434d798faa21426bbc0790d120a726bac079053935ce38186451ae321ec4a3862a9adf195c24a4d6d823a134405b4d6b910e230a6b4c88f1acf265446c4d6591c2035c6b1c8871145358640c86e89abf062c0a94d5d8ffa0b243624cf9831604a467c4d5b831604a429e816a9ab300846abc32f1aab0ccc18b8d538e2a33726a8c33302dd353e46d8997113935363c487649a8f351c6654d4b8536333a6a4c99711b5055e08581e1047d05460ab800502a111262248ccc8f431e8466e4d47809a3322444c88b111135164878995111d350e09481549a831da469fc9891a7b259448a4d3b8532333a69cc73f19b501460288cca9a6f332c6698ccd03ba08fa69ac611199934ce46d8d31932e2442697c36b19a12e3e01186631a412e06191832904f12c6e5c08b8f16360f7c1ce8b969a5b10dc3e983929a570a746674d2980623424262890d013e2266445889882db01fc16d816c9a4f0da414a4d258c26113c1204d23854e027a690c7150c81347e298814e9a3b00b468dc53108f134661578d09198d345e004800f02dd05b61ba829c82d305a4005816c9a2b090c341862a9a2700ec0d38cc68ec71d8c31087669a23118424085c90fdd343e3e685330c8a1ca2686c0450929342e24d84a319ae1974022853b092d342601884c50c8e11da683c6170c3e1a9a682c61b0c4a1a9a681c14f0e460532680c33f025a061a67fc29f054a333c03f836b063618ec14d4cfd84861a0c162836505420a1a67bc71506360d1467b4cfb824e04b4665818f008e073c67cc53d02cd33de38a831b06320ce4192827899eb0a7c04382a509ae333c25b808506d60a6a679c2c105920a6403f8cc899e31a0c16286c499df0dc4041829a99db013408a81db01e533ae1b18347025a0c6a674ccd305820b14667807f053a03d407d8115033e07da673c2c506ca0a1a050c2a7035a027604e80030141036e07e810f023a332466682c903a2036606c800901b5339626084c519c7147c670c10f198d) (ReplayFast.packedGroup 6 0x3362300c60119bd17fe2ff8cd68ab305643a5855f0ab11fbe415871b070a1fc23f6c82b070a1fb226bc3850e361fba233c467010e135a119c2331999038e0718cc881c3038466441258182021c0ff81248243048466640df81be332208ecccd023a331a670cce11991046608c8cc682230444664442b8856334a217c42f19a50716043838503fe07121c1c385079e09ec1c141c7810e0e140e341c3870a07fc0e146d78dae3362365c6cb19b113b666c84ed19911b7636e8cd881df03bc66446cf8d9e336236dc6db19b113be35580c109dd03b60768cc881cb039466440e981d23322272c4e5199113a62748cc881eb03d4664442d885a334a370c6e119b11b963728cd88dd31ba466c46e78dce336207bc0f719910a5614a8cce852f0a5c66740db81b6331a3bec77d19b91dde3bb8cdc8ee31dc466e433b99ba0cec66544238846334a19cc33919b905d60ba8cca82f705ec66544038806334a19ac33519a50cfe669833f1995106620c8cd2868b0d1466e44218842334a20bc41719a5102e2058cd290db21b466f4157999a33246698157198d07866698ccd03c23322172ccd319b20b94664404f809e3322024c04919910d361e7874b02b20d3201fc467010e00fa229ccdf08a6333237ec6fd19bd112e668844b19990b4e66c82d31991044e666811319910b2e66982cb199d1be637c8cd88237333408d8cc68247048c6664117822e3322086ccc7021a3322226ccdf089a334208fc11f198d0b4666982d119910b3666782cd199121be4378cde8e831d0466d47478e8e336a3a4c74919b51d0e3a18cda87970f2c66843c9879233421e3c3c719a10a3e1478cce815302a466342ad99a20ab466742b399a20acc66342a9999e0aa466842ab999e0aac66342b599a20ad466342af999e0abc66342b7870a09ec15b4325864a3342193ccd1064e336a5c0cb8119b50ea61d48cd0877f0efc66843c1878233421d9c3b319a10cb61c2871b06590e9e1d38cd0877b0ef466843b1876233421d2c3a519a1042e666810b198d08a61148ccc836f334466381b7199918263048ccc8c27337c3098ccc8c1f33343078cd6822b333408a8cc899db33346658ced199116462c88cd69a4b334466f8d25199905f60be8cca82ff05fc6654185830a332a67bccdd19ee334232ac71b08ce1952258c55f08ce12c22c7c58f19ad34461c28cd50e3634422cbc59719ad164e2c98cd68907120c66a448189023352242c48519a919863308cdc8cc733643318cdc8ccf199c66e46658cca3362384ccdb0e12337240cccdd19a6206466c4b8f99b22e3c66e454f999633742a78cd68693332c669834919b91e6e66d879b19b90db61b68cd086430c846684337866e332a68ccd2f199d0d0666e834119a50d9e668836719a534066698d0119951b8e3718cd899c7338c6644ce599ca332226accd509aa331a267c4cf19a913362668cd48993132466a40a38146331a67accd108ce33d2059c0b3198d02c60588cc68997132c663447d88fa3352268ccd509a2331a15fc087070a0afa15ec08704f60e1415e42bb810e0e1413d82ba904f20ac355874b079e209a029c1590182014a677ccd119de333a1bacccf06ea334a0b6cccf19a605b4664436999a20da4669468b8d16333a16dccd305b6333a689cccf1b92331a16eccd319b20b746674ceb9a32333a344cccf0d12336203fccc900fe333a01bc03719a933a66898cd48c9f336c3278cd488c3118466a4b0382b233241e78ce8953f33746758cca894733542518cd68e1f1c3c00d836306ca0c641938cd0946b28d454f820d160513ae3fe8cf085bf006400b82df09d603d26edc357047d22ee023849d19f20dae23c8ddb11750ac600c82b106d60a52735c49d0a76391a14cc0190d120a62734c5230a3e126c26c8e3e9ccf04a40b28e39029d399600d8e63863a0c7c730c3191cbf1c3c66d4e5d8252062472b8e3902a5043e3fe810f19920b2432e84df0d8a228c06d4e5b8252073c0c481649cb309441744e57825206246e64e4189b219742a184988c1b1bac3068e410a32136406d4e558cb21ff435e4ce78486339a19ec33d066a09e2729c2430032005c145828700da21fe16080f181e2332243dc06d04860cbc21b82c3050a236c46e887b10fe23cc43e83f91c261fdc1a3cccb068e3372728c339068a09e2727c995115d39361aa832c85330b3c14c48b982a6222e44588b89c970c7418b4e49808e060a723c4791c7a382264dc423104616e40fc4187830e332a5e5c8371062326c34c8bca9c8b11e471e849090d721ac66f4e4399ae390637586ef0a46183466f4e3f88f2125471ecda9120516862cf85a109dd16562ca8cd686f30de46694e3b8252053c0b58e399b8e22ba71bc0430252062471ac1cd02cd38ce09480470a8636ce0c48db29b9f373c66e4e3188f611e4260849d0a3638be3068cd6879b0f346684dc58d023712716c129008e06240e78d5702c938ae21c81cf044138a633f86ef0d3d389e6668cc919a607e421c81d114c62cf40a08ac49c4b265443b4e238faa10ec57e477b8ef63372204c40919a5103e669840f19953886121806d019a0a2270fc1cb01e51de63bc8cdc97bf19fc37787d50d411dfe3bf8cdc95072a0c5ef814115c938761218681050d345632c8d149a1b196c6864e1b8486011403680149c33)) (q (ReplayFast.packedGroup 6 0x36dc664473f99a636ec664455f8e9620ac66d855f0e7d367e6f08cda8f6f1edc66d471599ba1c546694371999e0dc46684d9999aa36646634d7b9af633526b6cccd19aa35b46634d95999e367c6634d899b1233526c9ccc91b5a33626b0ccd319ba358466c4d8f9b1e33626beccd3199e33646be8cc69aef333c66c8d77198d35d66678d75198d349e6688ccf198e349c6694d819b263342434cd9519a1208e6698d8119a11e0e3c18cdc845b08b4666422f845e33320eecccd19a6077466541eb9996334c0f58cc882e305c466541db999a332c0ed8cc88c2b20ac0ff855f0c2907de415874b079e208a0acc1ff02b20f3c0fb41fd82b20f3c06081fc83eb07fc0ac80c103e907ee0ff8159079e03040fd46078c0e337a305ccdf0c163332302c60519ad08de11b8ccc90bf217c66f482190561aac1e7874b104120a635583cf0e9620a2412c82b0d560f3c412481f90561aac3a5881e883f107c66941e59996079466441e799a6079c66541e999a607a466441d7999a075c66541d9999a0764664480399ba200c66f480599be201466c481399b2204c66e4085810a333a041c083199d01de03b8cc681030204664407d80fa332203dc07b198d0dbe1b78cd087030e04667437f86fe333a1bbc37719a50df6667837d19a50dee669837b199d0dce6688373199d1b363668cd88db31b6466c40eb81d63322212c42519a5154666e8551199505e60bc8cca8eeb1dd466e454799ae151c66e476f8ede33722aec74b02b215722c4c58919ad161e2c38cd68a93335c2a48cca82ef05dc66545558abe1d2c2aa455782b2157c2ab455b8abe05643a5855a885310a466947bb8abe1c6c41587ba8f6b20ac3a5871b0f691ee6415874b0abe1ee2431c86319bd21764348cde8ee71dcc66e476d8eda33723d9c55f0e361d2c41587b28ed71dac66e458d8b1a335a2c5c58b19ad1c2e3858cda8e1b1c3466d47398e72336a39ac73519b51ec666f87b119ad1e9e66b87a719b91e8e66e87a319bd0c8e1918cda8f3b33743ce8cda8f5b336c3d68cd68657336c1958cd086530ca466d40398072331a01ec03d19a90ba61e7827b0d560ba2173c3cf018209ec17342ef8d5603041e782ee85d71aac13d80c105d50bb635583cf04f6030417641b1999a06c466341b399a206cc66643ab875633420ddccd1037633320dccccd0372331a0deccd1037a331a0daccd1036a331a42dc85b19bd1fae42e8cde8fb733443ed8cde8fcb20ac38d83850fd51f7666887dd19b51f6666f87d919b51cce3998cda875f0ebc66847e199a2337c3f08cda8e8b336c3f28cd087870f0c66843ad875a334205fc0bf198d02ee05d8cc6816b02d466340b98172331a0b9c173199504be0978cca825704ac665412d825a332a1e2c3c519a107e63a28cda83e707fc06083cf03f107060ff815901820f3c0f94087810e07fc0e041bf810e0e140ff81be86870d0c66542d9999e0b6466c42d7999e0b5c664434b99ba0d2c66542e399b20b8c66447a599ae1e9466e47a999be1ea466d479999b61e6466e4035806a331a025c04b199512ae66b84ab19a912be2578cd6895b12b466b44a999ae12a466a44a7894e3352685cd0b19a91c4e3898cdc8e231c4466e46c98d92336237fc82b0d561bfa37ac6f519b11cde39b8cda8e7b1cf466d473b8e76336a325c64b19b519463288cda8ca7194c66a464d8c9a335205bc0b7198d121e2438cd4815702ac66344d389a6331a052c0a5198d02be0578cc6815b02b466340a7814e331a03ccccf00f2331a01dccd50076331a03accc900ea331a32fc65f19b10b3e66c82cf199d34d666c8daf1991203e4078cde89c7138c66c46c78d8e3362178c3cf018209ec35582f099e733cc66742d5999e0b5466942e199a60b846644cff99a233fc66444a5894a335215cc08704f60ae23f3c82b0e361f9a3f4c82b070a1c6c3f446d58daa3362369c6d319b11b463688cd88d0f1a1c66c46858d0a3362148c291199d1a363468cce88bf20ac1c281ff08bd10362068cd2876f0edc66843b9877233421cfc39f19a1117641581ff079e11721dac3b519a10e761ce8cd0882b1054669445790560f3c1c28456845708ac666423184623332221ccd10886334a432c86519bd0e8e1d18cd088ab07fc1e7838508a9116641581ff079e0e1422c445b90560f3c1c281ff08b50eee1dd8cd0846b08d4666444599a233342228cd287430e8466844118822334a228ccdf08a23332209c41319a508ee11d8ccc847f08fc666423d847a3332120c241199908e611c8ccc90eb21d466f480799be33644038cdc8fc7337c3f18cd08de71bcc66f486190c2337a697ccdf1a6a335a433c86719bd113e66f8ccd089e334237dc6fb19bd1e5e66f8cdd0f2e336a3d5ccdf19ae1eac66d47df99be1f7c66d479f99be1e7c66e47af99be1ebc66b480b99a6337c4058cdc8f43337c3d08cd68893337c2248cd2888f337c2238cd08def337c37b8cd8963738bc66f4427884e334a40ecb1b19a103ee07d8cc88a9733742a58cd69013337c4048cdc901b337c4068cd8902f336440b8cdc8a9b335c2a68cca83df334c0f78cca83bf33340ef8cca83db332c0f68cc88aa7332c2a98cdc9037336440e8cd29023334c40d8cdc83e3334c0f88cc88fe3334c4088cde8c07180c66641e3999a078c66444e789ce) (q (ReplayFast.packedGroup 6 0x11c649a895885eb2b3c6688a6e81d714342878baf022a14245d38bad14de03e42bc84df01d621240298bb084b72e8c5d384891755095e37586f70cfe1a8c4a88253932a251432d862a82b71c2c2dd40f997462eb427885090a0e2e9c5088baf042e015412081a3028a174c5d184a301f225bc49e8cd681f30bdc45580f880a72ea40298bad0b7a051c5c88143159e2e8c2c7805902b61eac2fe8537127624f44c9896f123622ac250825d0cd62ebc37b850f09ea28445d384df020d056e5d685cb02b62ebc41b8843176a2ecc39c83c10f7e1f920adcbad0b7a143c27a8a11047e2e9c2f381950ba617dc49d893d132625bc48d88ab02b614dc39a873b0f361ce45d9882f176a05dc41381e1030b10940668b8482ef272436486c70c81056e27a8ba70a1e28442e584d10942071c12e83c1020e2ecc06684df105e2e143668bb480a72ea40a38b9102862b3c0298589045a2eac58f815f02fe0c440c24145975215bc2b985750a66051c5d68ba317622e4439c850501c103ae26c8bad0ba629bc07584a3028a142408e84c5174905165d685d30bf624f44b788ab09b229bc07584a309361bdc5d78a1104820bdc02a81a301f3041c08480c51a5103ae37b8baf175a271c5d185210a3219ac02c857901fa045408e84c10bf6019c49d893d132625bc463891b12da1284378803104b6026c0c888931c26261c43e40cf9a8e013c1a64053828a014c0ba8b97069e05dc5d58471019e03e45d680eb03220154508822919a503ae2e888c91202250c66b4053828a11c406780f9175a0bd45d18053022a03b40758a11174e2e1402a8dff0ba6229c456899d1202247c4a185f70b3616fc2708ba50d66141c5d7405388e20bd45d184af028a033c020801f002e271c029825704a62e5c5c2816102b6334c1148a11019a030c5d3849309e224445d280b9132e0234293c87900290bd623880f90936163c66e80590936051423880cf01f22eb401080171752334c66685bd032a08a42e58a111a6217dc49e896f115625b46ff82f50f421dbc3cd8bb5105e2ecc0a387ef07822e4217ac5e703fa284424d8bad0aba16c42d7852719be2ed417a8b85083a3806210831a85eb0bd40668ba709ea13bc5d7866b106e1bc26ffc0eb020e0bd45c24cdf99be20a40fe81f71c06376e37b85209a63179c01085d50ba62ed45d3876f01da15740fe852719bf108c20f831a99bb126c23880f90b2d123e247801499b71e4c49d8cd99326264266bc5f7173b16f45d4475d8e722e42373c7ab0baf14dc5d44145819e03e458f823f00b604540a2815d172e095c029414581f2033c11d81a3047e047408a8471028a175a372c5af09dd175e033858f0acf126c69484a2828b033c07c823f022a04740338bad163e175c2388041138e14e42a7817b0cba2e5c1a78ba90b7a17dc49d8993118e064409c814500b2005424b848f9a6221e2238c0f9175a08ce2b78ba8819f03e45d68207163e033c0c6856702ee2eaa067c0f9175a081c58f820f159e065410b8a11019e172c04380aa84031b9c31a86e4819f03e45d682171422005c0678ba709fa3332070cbaf174a1a545d940cf81f22eb41038b1f041e2b3c0ca82171422038426c80cf0402146426f86f68403038428a84df04022ed443987a10b162eac2a1875d02ea2e5a100c80d03e6203a067cba501f22eb41038b1f041e2b3c0ca821714220384020801f002e271c5d48ccd0a2a128c26f8baf08de11c441b8849176a2ec42f6858b03ea07cc5d581751032109420f848f172e2e145ce82950eb6033c141862b129a24d44428139002903e600b80f90a26143466640f9846628441068acf04062c7c0ca85e104022eac00f801719ae02e40808d4701da03ac2a1816102b22e9c5c28b970912108c5d18bb50a221ae407c4cd78a0a13cc5d18489174d08061198189002e08042c38ccd046605dc58f82030a1a2842666cba3175227245d28469090108062ee8233002e27240c68d4702ee2c7c0e882030402284456785c70c2a1404289850d174e2e8c26f849d101e120c316862f0dbd08ce1198ccd1a8e062c30742338466334e5678cd182862ea2666ca11003e005c3078ccd174e032c58f822d159e02d40488ba50a0a2e8c667c573175133363078017139213cc27c8ba3093a1202665c57914dd33262798bac998f0dd414b4c9b804a0c6a415c46917511b2637b86c9105e2ed20ccc199075e17340e1474b926a242a38dc7090ef11c3e3878cda85bf336466782df19911aae6ed8ccc8563334466782b1198d0a66667829919b1043e0878cc6879f394466e427b8d560f3c13d8e588c1b337c66b860d198d0cf619e8cd2870b0e1438d8e4c83ff385c66540c1905607fc3a580c11935168635580c10b4137e66698e0d199507260e48cce832f065c667441b8836334a6fbccdd1c02334a0c0c181199533560ff80c1079e389a3c0c78119b90a76664829d19a937d666d8cd71bea332a6f8ccd71be2332a6f9cdf719ad37b641583cf1c0918461e78ccd0c22335a6f0cccb1bf2334a6e7c82b03fe0e146f94dc9870a09ec6ff42938526333a073c0e7199101366658cc9009a331a21fc43f198d37067188cde8537336414d8cc895870e141e78ac29b7737b466d4d219a4233726dbccdb1b9e337a07cccdd01f233626d7cdc119b136b666f8cdd19b2) (ReplayFast.packedGroup 6 0x2945d18a6f0af2015c5d38bb50bb6122c5d485bd0bea24e44cc891d0b2e1eac3d08703138e2ecc43887250dd61bdc35c86b509be136c3fe8b850c560b6c4a28949132a261c4a888dd0d460a242348069098d17ee2fc815d14de02942598bad00ae219c29085190b9203ac103820f163e2b3c0ca83c1038a02aa2fcc0a504b505765da84b3175a20cc5d8882f176629bc5d485d509662eb45da8837175e05744198bb114de2ea433a87b506ba16fe0a38b9082bb2ed42598bad10662ec40528ba314de15e43b9854f172e057458f85bf175229bc05284b300ae146c0c4814304522b3a2dfcbb509662eb44198bb1106e2ebc0528ba314de15e4029c50f1422085c029459b822a03da119c79710dd04162d3855a817f26544a2862a814b015c5d38bb5014a1abc5d7859b09662eb42838ba50b7e145450885db14de085c2fc823f127a25bc45580bf0ffa08cc5d8857b06a6128c66984c509be0974082423394de08cc3d0459b80ae2e9c5da80a50d5e2ebc28a8a1109662eb43fc859b047e02fe26f81e0814b12cc5d68bb5014a20dc4178833175e2ecc5d885070a2a2e9450880bf0b3629bc11985cd09462ea426281b70fde17560a3875c814b126c25980a50b5f03e453744e18c421ca2052c0570dee12cc28f80a5023a2e945d684c50baa128a052c4e1014a2b3a270c4b3175a083c53740a589662eb40528b1f040e29ba052c0570dee12cc28f806104020bf443982f51392038c09280a509c21b9c25144e18cf212c424344b380ae2e9c5da85db0bf6184c30085af0a0a14442898ba501c22ebc50880bf0966217435782f71762080433486f112d6267448f899b09c2032c58f819503e610843a988008b5f17ec2d78b1a8bf717ec5d7850b0a222e945d1868f0d36096c2c48bb1175217f43c3873388d2193a34dc60f04b6153c0c48a6e817f284405f8ba48d1f17ec5d785110b5d17ee5da8831176217ec282825b0b5e162212dc05704b517ee5da882d176620c45d885fb0e722ea45c8814714dd17ee02b86eb174e2ed435782f5105a2ecc2e28831176217f42c687b30cc637942bbc7c10fcd0bd6316862f1bc9015e02b8baf0aee2ea417a8bb5106e2eb4279850109f22e945088ba30bfa3334234864f00761bbc2998e030202183a17ac69b0aee015c5d785e90f7e0bd42fd8bad10921a3c5d883590ee2207c0fb87b51c061b7421186790ce62e1458f85fd019213dc508469b8aee015c5d78bb301c2210c66442f58d360bd22fdc5c50bf51a6e3df85e9175215dc4e485cd0bf62eb434787e5075e0f041898def062a006c25a86310a6e121a347c57700ae2ebc4248bb10f7e17a45d489c90e6e1ccc335881f0ede1e6c2b08baa8cd71b5c36886408bfb2e945d489c9174611a423f45fb975215dc4e484f309f22e945d1846908fe1f9c32740bf959e024405dc0bb003202fa2ebc94f0c5515de53785771762175c58d859714de15dc5d885d716362eb402b8baf09e213f42518ba514220bdc10b80550b3224f44b788ab098a04222ebc57b0afa2eb427c8ba28aef015c2bb85d5175a13cc42e80e08bab08cc53745778f5615dc5d185d7094517464c988c68aef2c6c5d68a6f00ae2ebc02c857709ee12d45088217047e17ac2e885998bfa16642fd45d185ee19ac49e896f115625b408384ef0de115de5d7866b0f421eac3818b1b175a1e144e38ba501c216fc3e6885b176a17542fa893b1326246c250846908d619743948975132a2514347862a80af13644e3850309ea13ec27f8a11174a2e8c5d6857700ae1bdc43088670cfe2ed45d9869b14de085c2bc823f0f561e8438186590ffa18ac0ee8947132e0d3e2a189111a61015e2bb84f5174a13fc5d685bf0a06284427d8ba300ae336c6658cd70bd22eb45088a6f042e08fc66e8b9719be1dbc5d585d1069e17dc464c8c91202250a66fc827103e107c0f084250f8e2e14163829699bb108c4138770869f05841a7819099af13ec27f857719b6140c27a8bad142229bc10b8bb50ff208fc0f086750dfe0bfc66b4cdb89fe13ec27a85031c061b3c3658cd7975a2ed44178bb314222e140648b1f17462e945d48ccd14de11a401d8217028e09045c881950b9a071c1e0482b8a72163a2cdc21714dd15de27f8bad176215dc2cd86f68aef13ec5d18bb109fe2eb42bb882b0b29334e66d85f490572ec44158cd70bc614e426c865b19a634c266bc4ff175a13ec5d185770a06153c66f87871b721d4e3a98b9699a7196c41584ff0dd613644878913132a261c4a8896119a61fcc35d86c30cfa1a0c1608d3b010a13bc03f4cd397622eb43758bb5106621bc33f86450f9a1a82415c4fb17462ec433684ff175a15dc27a8ba50b7e140c50880570dd6136466985e319ae19fc66e8db90baa17d449d8993123620ac2504db98cb219fc29c84ff09ea2e9428186eb09b2271c5da86bb0fd625845d989870d36244c4a4862b0e9e2e5c66f8d31808e126266fcbad142205e45378217047d337629c854f0f1e011c32d89910932264c489893b130e17d44b085d50d75335e29c8833107e2ed45d987bf103e153c023865b0932244c4c389611b71334e27f8bad09f62e8c5d885770b2933464488997119d1c36386815a999f00ec026470b802e007c05a46c98c6e34e22d7cba3199e29ba2cdc8330d962ed22bac02502fd)))) (q (q (ReplayFast.packedGroup 6 0x125424880470a7236aa745c7d50dde19fc3fa86bb1986257440f8827132a1f1c0b6895105461a82485c8b3130e23a2238c6471a121314153890b08e21a9a43fc87f0d893a260ec823c9d0f06d405b4c99979232640498a44993f327c525809317a5393e727890e81571bbc33f865b0a6200cc32384791c8a38fc48185390a7a01044ca895d0d761afc3fc82c103d60d2405580f09d0b191c68484c5121611c434f448f808e123c0ae4e8384ea09dc2584e8184e209cc2584e7f83b608f273ece770b761194097852a9cf711942954e798fe61b1273bcd4703ca04ac0bf483f9976330441f8cc29ceb07ac0784e738fda306c1da8c85190220cc63d4e7192562542737c1db02fd39b616086be9cb3344c68c8d4b0c760c626aecd5d1ca304b419f8e4d86ea0c6a718c64f1b7538be0e5842a9c4f0dd414a4d15806611da66bc7fd0cb2345466b8cf09c4b261c4c287609a0307ac6804e178a66062c2c14e13863a1d224c0c9951301340e09481a70312340a6ebcdd712c522ae72f88aa90bf07340c6885e9c1b06b40a64e058f5634e26ffc6eb139123c64ca88f09b9b1fd435d4db98f9220a26bec445085934de01280f099bf11244394cdb889208fa66bc96119a7261c4a44ccd92f22582665c70d00ee00aa664c067013122464cb889082b704ac097815b0d0a16ea5dacd6712e92ec672f8337067e0d0c09686690d1224e42b68651059e07fa334ce5f04861a04334836306ca2eb61938318975707f4098819f06352ea60cf81f2974b077460e4ba3835208725cecd191a952e5e167856c97230d8c18d4acf839a03520adc12b025e056c3204a6f85ba35f239ac24300da1cd24e4c4491a5e21d24e3c31d063e0d9c189499b8e3214aa4ccc3790e2e0c6a4c8c2c1058601e469d496f9a320a5a4b6c12d030525ae3f0844f10e9236614488d90d41253e5ef8d12928b346414a493d863a1d1a49cc6890c8124ae4ca895c924301d408581b1016d247e6898d3a923b344c6a5491b8e121e5c484c8070ef1241e14f80b891ff0ad415983ce91930be417748c78f1a1ca245bc1d102020362455c5bb1bde14aa450c04303a60592440c3cf0622093a433c06d10cd21a6032807910cf0b0c06e4863913a035a430c4490481217e02180671256373242ec0750171216e0db843e900300ec6ca47938d0219a23c8c3590f751d4e3e88e288d8719243a946c18d82187c361475d80f21a246bb8d4b05f20abc1e74753806614dc23c47358066384a399c12700660052392c2cd04f11bc603f802a8adb01e469d82ab0ad91b9e0f0823e8d6b07ac0c3469b9aa6392a347caaf02c6299a336c90111fd19a603682c30519180629b80330c92228423c45fd930e241a2fdc4d5017917e629b80330c92054c23c85d984b622d20cec00102a503a62f580e9033a07ca2eac44503c208ea2e0c31d10d116fe6a780dc8b5f1a0c163828c8af7005471289028af3359c481457385aa09e22b6c2af04f115161608363053e0a1c14745258e121e5c3bf450d926a22da263c881002912ce40187111b15128603e85ba84b72594484420f9aa6362a0c2c7a102ef202c3be415d8a7a011c24941458cf21eea07cc7850b2d03860c4860e80a701640528ba900a605145d680e10bca03e45d8856d109220fc2a78baf176629bc28a87bf142207dc10b8d3681f303840a28bad00a62ea42c5856f14dd03860a28bad00a6126c5d480a500ae2e9c5d58561094605745d88a6f01f214dc0a38b910e761cd439c8bb301c205dc28a84df1422085c0ed823e82bb2ea40a28bad175615843c28590828b014c5d480a500ae2e9c2ef85050a22144c5d780e114221efc0a285870946183c2c68bab14de2ec42ec852504060d4c3348b1f02ba1514490899d131e14dc3c8415d80b202940fb875508462e5a0a2c0530a220514537405394de2e8c5d480590ae6096c2a781851766014c5d88597107a1e1c5d7850b02b9014e5d4825b174615cc02c8589175a210c5d78675041e014c0ae420f80b21c9c3da835d1721061612d8ba3175215cc2a7865d0a7237c402c80a50fe6015c3e687bf03ee06145d88589041e1c0c3af8981132a267c42886eb0a32095e2e487e6841f2ea45d1857304b601642a78df1014a1efc0fb81850baa2ec20c2c25b17462ea42b9854f00b2029402b8ba70f0a1e1c2cb860f02ba14345088203163e06140f5415d97462ea45d287330bf9040e4648190815700940c34059814a016442f885b175a2ec4055857b14dd02ae052805910b62ec43f58baf0cd229bc1a980ab1276264c4c887951752217c02b81030a3214dc2514103814a016442d8a6f10be03e4075c49b0b2d02ae02b8ba7014a016442f8bad0ba62e742fa405994de03ac58d8bad00ae2e9c2e98bb30b8217d449e896f115624ec4c98991123602ac43a86f71762271c1a98103093619b402c87950f261284381864509be095c26084c519c2146a081cbad00ae2e9c5d180f9094614545d284c509be284410b8055020503ae0558bb114de15f42bd8ba3175a141428880e081570294430886301c216bc052886101c213044318bad0f0a1fcc02b8ba70936148407e848909162eac3b78ccb0f561c0c53780eb0ebe083c4c48acf12ca02ac44a809c814b02945d18a6f09662eb42bc8ba90b2e05742fd85be82bb12cc5d685f902ba) (q (ReplayFast.packedGroup 6 0x227c4888997128e236c43c890f132a254448184fb09fa13c427c80450cb6136433f86471a1200cc2958e3f08ee14c429685350986394c3cd8dcd05921b143f987fb0ffe01ac06e81d3068e153c3be406b802201ac315859d0e0e24c44c989729b9b01e433f8e5f0b420d041ba831506360c9c00d8131016e064c0e18bdf1b99394e33f8e5f0cb6136468087ab1aba011409485431c6e37346a8c1d31aa1373632d84d906ea112443987f30bd21b1427782c1097635d2680c67f0dde37323b3c2430b5d156e09681ff124114ae121868300da0b1c39a85af0e661b141b1831b068e1ff419f43d98f161fd43b34193853e0a8c03c80b8815713c405541578892055a055c0ab0326196c26c849b07b214e42f18491121e24544ca896511ca230429587970ab634041a3812d0f6d3476121828a8f6f397c18b83270c9e118424387b71a71340632784611cbe011c2ab8d5b02660cbc0fc84871a720c9c3dbc03b0f9a0a9c0d689208ab7136424d85390c8e14c40198e448a57136424d865b07b214e4248891512ca2624489898712c224444cb88db121e265448188e50bc602ac0c98e5f0aaa156c27c84fd09f611940998d470a56193c25284a7090e006401d803d0f6e1f343f082a7035a24840bc81ff067e03c427582cc92430c5c18d831d06c60e623dbc1330b6214e433f8e5f1a721edc3c2831d064e0a9c0d6892106360cbc19f87fd0ecd24861b18391086221c4414841f1ca63942295c6471a12347402643d98156064c1ec8797124234043f087d90fbe193c2308e5f09b2126c243802d003600ec29581ad09d213942dd8e9113d20572680c64f1cbe34e2490c3d90156064c72f84d9093613a42728d010fbe1f646f78921133711944cd49219bde16ec748853100662482680c19301560f6432d87970c8e397c26c849b1a7218b429880330a4a391429e834687b302ac0c98dab08c2193c1ec87df0fb21f84243846109b2126c32d81930a761244489898712c219fc72f8017005a006c00c803b0a5606b44f48d010ffa1b1427e84e909ca0b0474785ba87b3064c26c849b0cb614ec2488dab0c9e118448a89651312244c4c38961121e2654472853b0cfe397c32d84870e8e34e400b802d003600ec18e83270f0a0a9c0d689e91a021ff43b186c507b20f941c84dab8c8e1bb24f5c7971a71272608580b6925f351c19f81eb02f924864e4815c8157064c32d84d90936248427c84f109fa24bc29c8491121e24444898995132e261c472887912c219fc37786bb0d7e02ac3fc84610c9e0d0424382c11cbe005c016801b00320c5c18d80f1063a0c9c1ba81eb0faa3a324f4c91512ca23044878995115e011c0c581291ab6263c0a649c9922a2594460890f132a22bc023818b0252356c0a9898f865e392a49bc12d02f924be0c9892109f613c449786ef0c9e11842438017003624dc1a38182926f14f40c58ab4925f064c49084fd09b2126c055448f8252123a3a6c3470e9924860c9865b09b2126c3c587f50a7612444898915130e25944b089890ebe18943c7c6ef0d751d360968d4703051bb629880331cd5064e72f874d0f56064c2fac32708071f843a141938e9a1eac72f865b09b2126c201867f1b5614e42f185870a9e151c2488047121e24444898915132a265c4c389651206251c4b088c109e213f427d84e5094612b425786471a1227243ef87d91bde16ec0c9803308f211dc296853509863a4c49087fb0ffe16744978931133a264c49b898f12e617d4383862b13d227ac376878e92431b1467882c106fe248418d8dd1865e396a4e4ce5f1a721d0c435862d0c5e0c8c3f9880b0eee1b1467882c10ada013c12c441b86820612201c67f0e9a1eac72f865b09b2126c27c84fd09f613a427284a3095a12bc3238dab0a7212444878911122624544ca8997130e2594472890310f225844608d0913921f343ef87d91bde00cc72284771ba207e418c83170ca20d8c20d88730862100c3fe86bb1cea1a640a58396883720a420d4dd18cfe397c32d831d065239d43f987fd10e6374421884490d7e06a434c839a9ceb14e433f865b0d761b1434c8dd1105221cc218839307360d8c1f583e5034606a40a1831b02d205e411c4dd1858201d46e88e8d1a8e39d2746c04702523a326e8c375052a0c6c155833c93933424323867f0f56397c69c874310d621d4317831d0fe610c401986bb0d8a11dc16086950d320e4c1cd8363035235d427589c89b5713e43a687ab0b21248603a892103b2005c078496d834602da3a6ce5f0cb6136424d874d064e19fc377896d0d761fd43fc83671bed25b632d896112be261c4cb891311b612542488041001200340238539025a340418c83631ba234623a6c74d09452226444801492a7265c4a9495d868e25b24a4c12d1a8e05fa3a6c65b09b2126c6d587cd0cfe1bbc323847100ea1d343cd84f90b2214e4248890f122626544c3895112c22f7c35d86bf053e0a8c3fc82c11c4d1d3632d87f50d7625844ae8987132a244c4a4899f092a1244020800d008e14e4680862b086e1d344284e9386820ddc18d4e91868e351c0f281869d1f07940784e8d84860054140827f07320e4c0d181a91d1710c41204cd399a618aa6d5c4fb0c8e1f54377867f1cbe196c26c849b09f213a465c8e8b0f3634e465f862d10661aec4b089871226) (ReplayFast.packedGroup 6 0x17d4331813f1cbe126c32380330a62391c29c853d025a0d1c3bf8d8b062e1b4439d8b8f030517d62fa894b8c9e00ec2688d7a92830c9c3f08746926b193c6bd48fb889e0f243aec36306ce1e4c68c473583a6244a2facdab027f128c26c849b027e3574035879b05161d7401985f509fa12bc27884ad0e6923e647d88f891df23ec47748d791f6235a00ac9350029235649a88d4922f24d448b462b92ca18aa263c965098d24fe4b2896290fb261c43e4927930e249a459c987116524ce4c389848a4f265c2934905932e25da480c9971209239e4cb88e69163265c4584877932a21da039c90100e5232e48088ca915b2404456488d928224fa383c99d12e21c1a315c94b0c5522164a6862a8b3b24cc2ce4073911a01ca00ac885002921f643e801490ef21dc00a460d85922c0a0adc6ef0c1900a6014815a999718fc665485f8202217a45dc033117533fe752887492e725cc3cd4931926207aa1ecc65907b133e60178d0290d321a403a4cf5854e33fa679c2a719e903062f680c090471f5c4114ceb8cb234020c9c2a70325339e03b8e868ea719143a9479384861e4a2fdc03b0bf533760968df8976300ec6b64ba7900e36b251ec68319cd264e2f68cdc89d71964275496d8fe6386248dc6811c1524564258a3c9227011c67c490f8592363a143c243050d0a36121828c8513090c144428584860a12145cd5305151d9e0368766920f04c474948db88c238c243dc663123520062308800853b0b14679408181020a72240c461090111fe230847e890b1184242448388c2120a43cc057174d12fe23184be8ebb198c0228807123636dc29c854f065e124c0e98129123223140b747359cbe1e6c14583270e661cd468c875d06291cd6022873511b623744cb8987122221f424985391c211cd6161868100da090c3348289003600944834733864e397c0fc45f5895e12b427d84fd09e213e4019864700d6397c09f879b0516198c6ae804509b2126c3ea84370bea1a2439987350a72153c2498e4703a604a46dd890f122a1cf44ca896511ca23040b3816f028e050c1978d550736006c0c947358d12198c3bc877f0dba0d1419c856c8e6701e434486631cbe24e45c78029003a02e415782ab079e1dec18b86dd04b22e022fac04504860a8c1b2879310f6236c74d877e8517198c1a08e9e827f397c6ae804500d6136424d865d092a243c4888915132a265c4b288e5120621e446d88c109f213c427e84fb09ce138c25684af0946191c01984771cd204fc3d585f50f560114489862d0c5e18cc328828b14de01e439a8993063a0c8c39e87331d6a21d434e856d1aee10c412c8363002e25b41c849939cbe1d0c18b87df0fb237ba39ac045065e2ec42a181d3025205ba399c0790ca218bc18e83230e7a3ad443a8d3b1aee10c414f836307250a2e72f824300da1a0439a82a30e662ec45c8828a92271eac72f8eb11a7207e43e687df0fb20ca470d8eb312723ad423289931aed04fe27884f909fa357424d84d9008a197424a891512ca2304251803309f6191c73484af095a01ac2738913130e23d4488899711b621e4487899511ca33ac316862f0c66194409f83271d6e3ae668c891d80f2247275bce5f048601b439a873317620c5a09fce5f0faa386c53780790fee10dc75b82c105b20b3c09f801b1702156e18c831706c60cbc1fc413f832602dc0d1839b0ab6051c09f833311413ade3708d770f9207da75ac2d9059e09e26ddca6f086e397c75287430646115c1308b9699d713c427c84fd1aba126c022865d094600cc27d86471cd212bc256806b09c6139c72f8eb119d60c9c0fc87470b161f743a28def063239ec1b685ba99d71364022865d092a24544b288c11222265c46d8879121e265448188e51cbe1f5470d8a6f00f210dc3448eb31b7600a400e8193016e02e40d18ceb055624841cd855b065e051c09f8ea89d671a2433286db0ad93ac672f83230f5a07e270dc0331cbe0114121806d0e6a0a8c70d8733027a19a419f89209d5f0cfc60e4ead836e08e2755c6eb10d53aa62a1816a9d4f344c03c8d4b01760ebc1d387429d4b320c63f8849190d3a8e14f81a301753a862a7877e9d3f20643bd4e9d8bc617a43bc4e9b932e14e448884929d330b746934e978cf21ee274ac7f31072306a748c43b07353a3e08080969d1b01e46a54e759b261f5435444a18c8200ac34284a09cd71f0c3f64e538c9e1c24706c79b1a7137362e487ec999f11846674d5d80d6380a6adc7f70ec1336e3a38d39063a1eac3ea84370735264e1bf85ba92e71e143d587f70ec5251e096892e926304a40e581e10312059a3fdc6890ff522564b288948ff734d4695452b9a6a247a261c66504b102ae0238d5a80d7136424d865b0156343402284f909e213f44878911122624544ca8997130e259445788e510f2236c44f89611182397c03584a30a5616bc033867f0ff604b41a384c306360c5c7288d1906c60c7416482a7035a1ffe06e86c507c60e423fdc02f1cbe011467c818b0252074c70d83751bee0c7470683268a57397c686891512ca2304489898712c224444cb88db0cb6136433f8d010a5614ec0228d5b19f238dc19981cb19b516be327848788c200ec243452b9aba130e0968e5f048601b433485af067e2e42035ce5f093602ac686891512ca2304489898712c2))) (q (ReplayFast.packedGroup 6 0x1bf4290474b8e9611ea7b7cd1906313db616382889ed71bac16088d89e0f1bac7834f698f0a1d027b3c09b1ecb35a41444f63867e0c6a7b0c44904793d7e3c4870306320c6c18e832f0e5a3c646a64f5d9136223a7adc8e313193d660e6810101a53d5e19783129eab13042404f538c8a1f4437786a09ea312746844f4f8a7635327a6c3631a323d2e0348681054a34727a4c2c11a553d1e3228ee5111e254474dc2a50d0201a43228031098a246c04d86a70dd603f43e88e9a9e8b073c21c83fe9e87073c21c83fa9e831e343984f3f8f422c6c2ca4f3d9a6a1ba279dc60f0a413ce63d08f379a5e165a79ac1cb03a6045411f4f33839e10dc3e98ac515fa05642dc87e49e63130404f4f2f832a0712796c7a11a5e1652795c0fd01a53ca60e980d29e4f163c3b985969e4b16ac2d683829e4701a4340809f1ad23472790c98d11f20fea78fcf190e513c761ba8f1b8d120b746954f19920a260a78bc64908f636743974f158fea1d7a789c4df12c6244424c4f1191de25fa787c89912fd3c366a386f0850b019c1b282a10586025c6b482849e170e5c44b88ec9e13238c2eb4f0789821472782c0fd012d3c0e24e84791bd737ac2c14f018d1205b277fc80f0dee080277ec6510c963ad277dcce1016d1d2e3a589589df30d1c6c54ef78f1a39ba77ac4c10a353bce08e80ba9de31f5c394448f92ea25ec6d4825b091e125a777c0fd01ad3bb649f89a483f707ec2d681c09dd701ec25f4e5980f23962774c7af0cf53b9e290851b0dd6130434f895112aa02fc2fe800708f53b961218681017d370e3408dc29dc723bc4ad4ee192aa1a8a76fc25b12f617f44aa87d71a0a1cba76ec81702b13b6e71e84969db30ccc0e7816e9daf16e40fe4ddb8c26376a76ac7c30b8a1f92769c18d15313b4617282009d9f07cc6a34ecd8fca2d62765ccd31d9323741444ec78c5e1ba2762c07501e53b0e7148ec18982064a75fcd3f092d3a962cb858f0f0a14e43958ea509313af6428893313453aee58d85189d6f0b9407b4e8d8d123a32759c4971d4b245c4be47ef9636165a3f4c7ef0b461fa274fc6f71d372c6c2904e93899a366431784829d0f0bf41774e6f900e1b7a724c5ab0b62155a707c2cf1a75263e3818765131e1caa6b6c6e905fe3792484c3cf062d04fe26c849b00d604fc30080451c061804023812d001a010432480310a6e11e44818da90cb6124429c890912cb0d1c72449098c921c0c70746018c9200c429b8479120636a424a84930cae188432d865d0a72354c484860100d21a240338d6c8c03192429b8479120636a424a865d1aa6188c3108657121a22244b2812702521e141a3869b0c0135b603280691ad938d632e84909c63153c1a38c1c9c370d8c18c49e980ce04044f444198632106418b4acf80ce04045674e1986320d8c1464a09820207cc0e88a089c2339ec2dd4e0f9a1219fc3a58884828b0b6c695413f80d6192424d84d9027e14bc01986ed1c8e11e429c853d120636a40968145068e383a3c1c18d1c6905166a986631c060114035852f1d06192424d84d91c8e11e429c853d12060d1c6d487830efe05144034d558fae1cba09fc06b0c92126c26c8d55006614dc23c890304b636a44bd813f0a9e354c09683471c96383c3318e0b0efe1f443c287309c1f196c68684951a8e39226b7c67f0d8904fe24d806b0c9200cc29b8479121a222c4818da91aaa136402381291c7e124c6b786210c46196c29c88891aa624246fc8e03027e01b46894e0b900e1e843bc4df98252068c0db8dbb8312053a484c649006614dc23c825b12f60c7c300872f0f0a1f4c4844dad9232229406e458b8cc62064145858b0e2936ae06b8d4f9a9e0a226c7c8ef12193576331871110261de26aac06b0c92126c26c865d0e0600cc29b84791c7e39143a580410016003402280470a72221403a812d0cfa35546ae86811adb34d468c8d2a9abb1924019853708f22434445831f02aa06a47374d5580d61924381865d093600cc29b84790e96136471f800d0cfe22126a8c2430d0235c2681c381063534063fe8994960718ec18d49e983a203524cec0450a8635424cbc91712b12656199876892c7090c3418d70891f000423c413f89fa13c405d406b893613640358d5d1cbe011409f806712c6198c4ca84610c9e236c33589390cfa090c152802f132e123c09683470636362c1b185391a3a34cc2494997894626564b1813f1cbe3574035849b09b200c44ca8531132e0c9c68486471206391c6b3853d0eba04b418c49979aba04fc033849b035a0a9c69449958062198c03380451cbe126c3cd8965130b240c68449659b52125424986230a72383c43b4963827e35740228e5f00d6126c26c865d092a244448c8d49118a258c27e84f109f613e44b284610c9e129c252866b130a0c9c3ae8319062a04b44c3c32f01552616017864f08c224444738d491122019c72f82a7035a025c080897713d225c44c38871089219a449c86651309261e0d68e5f0f9a1f7c39d843110e6090439c8dfd038d261672f874710e2114c5c049718faa25c449049778c9e006c6bd49718e7610dc19f496589b2126c6ae80450cba125448889011a1204fa4b1c4d909363574022865d092a2444480813f129b3424251473b872e0e6c1b185f5863a0c622d7c6290ed104fe27885af00d6) (q (ReplayFast.packedGroup 6 0x412407e80f703961214321862f0c9e051412180690a1e222438185d69ccf072c0238129029e399c457832f1b8e24c448985390a860612824c02f203e3e740a25023a0323dfc07e82c11eca025a06fc0df2046045475b5047803233b2811c65b01be07848238d471fe233b408a802501ee408c1a4817ca08f037c0f08445208e06dc0858236a08f011c09480df03c200bc822d02f0b35410e03f8f1aa083193c2424f7f802e006407d40df81be3dfc7ca5035825a333a45dc53111753dfe81a8f7f01be01d467080f5004240e281fc367063540f6159885ca06b3dfc0c480df05ca0b443778ce1206a108420e8425207a14e429e877d0f361e9437f90150a6e2ac281ec65b008e04a47fa8681048624c446088bd11624054323862b0e0240ee0198df7063a0c9c29b8152a02b00ec80a503986ce404a81bc7f30d7940d606f8f7f19c20d9c03a80f30042404e1a09012a0671e6c3bd5031829a40a618e81f8a02b134428e84830c9a1bfa7bfc04701be3fd4340824300ea19742a18f7f1262230449f901519c203d401090290c8e18ac3808703064e0d9c18c502980ea03d400b895709a2217428e8483053e1bac321864f0fa21a8280ac2c105ca1fd47e94ff585b6349a7bfc5430cba037c03a82430d02338407b80f305ca00843fa8ff51cc30d9c4d5c3271cc1037e01781a71356037c6a383491f4e07ac80a8681054a01a47bf80fd01ee406407982c105ca009414486b511ba23846b3854f0bfa225c4a88f51013e3d4c32784c109053dfe7d3806903d60d246a38097111e22446b388cf05123474160836301f6109c01284310d6a089c2f9854e81bf26ac0d3802f0252011c0c4902f1efe072c06f850f00fe05146b08369052a03d431a862f0c7619f4377829f002e121432384c50d4625444aa8dc7116624c44898165029e14e41978537201b1e6c3bf450f808e04a401782430d020a940349003002a22d446088e1029a059468e831d065e0d8c80640df83d200bc0948047205e06240d380fd01be407c78d814506d20a5433f86ef0c5e0a7c6da847f0a1e133c0438a5c9eff00bc8178f7f205140be16082e505b619fc121902d854a01a4815c01511c20a22814c02f203e01fc0a282db1ac20da414a80fb0c5e19f4377829f002e12146dac647098a36d435149ab834e00bc32e902313563e9c0f582430d020a9403480f701fa025c44788971ace34741b18f630e02397c3228884a04f190c24249ab8cba408c0d3802f0252011c0c48543135603dc49888c1117a400c458807f028a0da40a680f50c760c74812c0210631408e16082e505b61fd43779021854a01a47fb49ab8a86011c094865d034e00bc07e901f00fe051416d8369052a18bc14f89ab1262230444a809d0982131423f49ab805e069c094804701fa407c03f8f1b0fea0b6c1b48295028a19f431d8543031203ec0108319064e0ef44d58ff4a03f090c152901d80d221dc4478096a0370d242a78ba4a033005c00c80f2a02f0d9c6a98f62a02b063c2a78c1ca027354c18d50118682403e1b3900d9aa60c52805c7090e8d40261b3833f084d401e29c817ea00b397c18a5003848600bc0348ffca0031e1c381875e9fff0c9c72f8746927b24f40a64ffd8252011c2634ffb86ce3fe61938314910f36f4299898b110e16027fbc6830d7a378c1444ff58f0e1c0c322875f1fe718ac4c44f63825a3d8a7f8c075021603ca7f7c01b09093fb63238dd51b893ade0f08eb69fd7010c7c44dd58c8e25444aa8d670bfa375423b4fe99f0605ba7f3c5c50fd9116622c826f08b53b0e3ea8ec317bd3f9632d8da91256126435d86bf0a721fcc16087811ae93f8e6e486fe9fc318d4330856d059609e279ec6891e793f7e24c8fdd9a7e1d7a6a0cd4109313f6e15387d517be25644ad889711de02741cb80fd0876078407b4fd98cfe0a9c4478951013a2f7c35180fd16363e4a3f7c7ab0fdd3f5e2ef86149d1f019c0d58e8e9e2b1e2c78a48a380da0b1c35f88a301b9051603f836902893f5620a82009fa71bbc35e4fd18f9a38a43f04fcf8086222235acd4706921ad27e6c2a51f363b227e5c5fd08f53f2644a80989f8f255c4c44f7b80ce04047bd4e0f8d120aa47074f1b86d23c6a6b0c68905ba35827e2c5951f8714e424c4fc18a7216527dfc429085a0cbc0e5816e9f7b0da4223842a9f7718bc6a54fb986b6115a7dbc2dd1dfd3ed6331890e9f670da416e82969f6303f408e81cd01b13ebe670885c9f5b03747d5cdd907f93ea62a3854b0b753e9e6a3807f05b63e960f580fa9f47011c29e84969eeb19247ba4fa185820b241b482969f3f1a0c35f8d5112bd3e763178484831b04747c4818d039a227c6c681669f3700c443e4f999b1a05ba7cbc2e501f53b1e3168ec69f2b338403a8d4703d603ca7c9c6eb0a413e1e2238f869f231bac3504f8f8a72060a463c645118d379e6708de69f1b206422386f716363e2e3d088729f1303f408e81cd01a53e1e3d0886e9d3723744708d670bfa225c4a88e9a9f0b0c1415b48c78fa2231a7c1c5390b253e063e8872e9d373d4474d4f7f81fa03da7bec60f0a313dee0e880d29ef3130407e80ba90c701144b182c709be218a7bbc5471cf53cee37580fd02023cea6adc7871ab53c863c387f708723c843b04f758a5e127423c4f738c2614827b8c1230c26) (ReplayFast.packedGroup 6 0x19fc3e889ed0ea63d4c049821d11a2235445989a713d527b64aa8953116626844f5ccf910a122261b6831a8e3f090c0348cf10b8322244b4423383e2011c094865b01be19fc7fc82330b82190c317871f022a184c28d852109821344375902113d6230449f895720e61af24f5c07f022a19fc84182c11a321af46a5895f053e254c351471f8b82193c318864304663fe406f81f10cfe011c32d8db3118224fc38f803b19c2134442e851d1a261bac16286bc8e3f011c6d988bd116223040c48129005e069c71c900319f20534299831d0e3e2c6c3d08d711a3216544f68777062917067fc81f10b821f8438489ea8d5f06cc74445c181be196c11981f11cce3fe42e081150c261484375902100fe146c260844f0cfe191435788c1127e255c35e86a305822d1614f89448d5f011c09480df21020cbc6a98d191fde0c6a2e0c02f008e04a40e781891b66069c45e850f116212140a6801b063a354c7b742339ff2037c0f882330c8618bc32780810d5e0454309851b0a42130426884cf0dd61702357c67f008e196c6d988c11a7a34c43579063008e36cc45e88b11182255c0c48129005e069c71c9003029a01fc39386a11a321ae614f8d4a84671fcc7fc80df03e2399c80581150c26113c28d85210982133c26486eb0b821f8411945c1889e184c01787f30cfe04a432286b9118222f44ab88b10d3e1f3443787a1031614cc0a781530346170235cc44f0c261fcc33f80470252196c4a08f690f421f343ed869f12a236a469886b920e2420419783e907ba0fcc3be8d19210a2d12840cf3502dd41c61218069054a2362805ce67005e19fc02381290cb606246d988c1117a34f44ab88b11a621abc0d38e39029a0c7423f84c120161914393869ea0171f848054ff981be07c402381290cb61fe43778ff90c5e193c32687d120e223044d28db3022a41d4307851b0a42134437f9021059a420a83ac0ab12261e341ed8850a0e31bbc3fc867f127e255c35e90711ea53fe606f81f10dde1fe433f80470252196c83a8115210223047fc860f0a36148426084d1099e1324810908305820bfc35e86ff12be19d44a987531ca612142ca87dd203242160ec8fa8a10701fc07b80f5039600840b7832f1aa6346418d5081822a1bbc06f87f90cfe196c49f86bd05820b1403f907f81ea005c24250778b760dc43458d2a9ff3037c0f8865b008e41d408a86ef0ff219fc0558913065e072c1f78d5320321af4241895f098213446a489530ea63d347fc50758dde1fe433f84391b66230445e8dc7127e255c45888cd133e1af4162807f20ee17c42f9907520fb1e6c2cb50758dde1f443a98851098233e483a5077887206240e78e2b044a068c0d38ce901fa134405b4e39805e069c6dd8e391b653da63f989410f4234bc4374db3825236ca4a0c0ab07e6244a0f8c0470252196c06f8543066607c4327870320ee34044c58d6b1db202ac307907c83e3037c2a180470252196c7b481f1163641f46b5898b1a021c043818940a0fb0ccc76c816f022a41ee22781cb047d07c606f85430cfe011c094865b0dde41dc2428017003241e408a8e5f03e141e619980f301ea072c160816f1caa24fc46050778dde19fc19987fd0fa240043c389891316260449f8d6b133e1af40b783df10a13da619985430ffa196c0558d6b131634041ec8f4f0ec61c0419387e11ed140861629020a0eb00ec24150738d4641c614f829ca0df0ccc4c4898b127e35ac72a81690582072c07d4ccf858a1a0c72a417380ea333c0b980f2a0db0c9c7b75069854a3d9a443c789110d41961979045825a0c9c18b41f18ffa073c0c4833302d235ac4c58d010ec61c0c3c2832703f1037e06f844703e241140f081b70216411a822c1f11f2a037c82280df03e2419467081890c8e00cc7fa86810486196c83481cb030a22ec460825b0c56370438085370fc21eac835c3270e8541a632d80df03e241946708ff500ea03cc0108e6120cf191c01985371b82240c7728703207141960f89063807641862688480830b011c094891302ce059429c8543065e061282fc6451f3e1c04828505d901e3b1c2424e67807612120f8c0df088e07c473381e120ba0b6c2cd505d83c241740d18115208f184c11e4f659eca027a733c1f1005e037c22381a70c8e131482e807f028a3e9c16d8369052a18bc31d867d0252062414f905f20c2072c73388bb208d418602380f7084e10b407e832f101602742a1888f1b8e05aa82fc6470f9a1f8435385370e9541762628647005e01a41528681013e34a44498897093a17f44ac8b1b08f6246c35385370dd61f343d588749b7704a46dd505b853e027a82ac6370c5a14c4823c5371c0907c60f8905520ae411c242505583e23e9c34082a500d207ac01781a72046415282ccd69012d41560d381f11f4e0a9403481eb005e037c2239055013e130424190578c62414282ac681054a01a44478d670512414e1609008a0a30d9c7b141f181be07c4822c2e51dfd07c6094802f03e207840239044a09f090c03482a510ee223c04d504d8f62165a825c1a3047541266b3828c9ecf01a47b341f1825200bc0d38189008e196c33f902f2092005c00d80191efe03d40f881e901fa407c0a28369052a18bc31d868d0d160a7c23f84c1099e02742dd888f1cf6371c29c8930a093011c094802f205e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab2849c033093a14c41b580aa8a5701d433e86810a5542460e5823ca117422c1fe508f8396073c6a380f29cff184c73f508d8a9e3cfa845cdd70d7917660d380330a62063c7a885d9029d421e33f86ef0ff21a8c73886bc9c1b1c240199087116a096c7a88e0c891b19fc32d84c50c8e1f343f08fd10dde1fe421c895112a63a144958dc71342127435d88550f36122424685f11b6642262a78594a10f1c240d3893d031e38327a0c6891a7534be32e83330baf3e8c1f6cda10155039e2eb80e7036e01d45d840e781ce3dcc12180df005e01a41f6864f1a5e12cc094804705361a0443e88dd1a3a1c3c2424d2f87da0c9c72f80e71ee6175c06f8d2f1a8e04b40ed9065200e0c647a688dd12663d04796860f1efb25cc2cb4f4187da0c9c72f80df01ce3dcc697812d062e175c0ed864f0fc212143a487a9210d3cb63fb878b0ec534be32790030666150c697898912e607e2697d0030666230405543ed81ce3dcc2eb80df07da0a6c6978d47025a076c1a3817c9d2719143e88f409a5f19143408069005e090c0948047200621dc43e88c112a2237468e828907d60f94489816f0a723cb43e886a10d4e1bac2608f7c87db039c7b980690486175c06f865d0e0634bc6a3812d03b6401c14d86810c8a35cc7498cd31306237414483ed07ca1da2843c037007a3dfc842c2d303fd420e4c089229a5f1c0c094804720060ccc2a188c11312356c6a6816f089e34bc79a50819a8e076c7f84ad58d0234722ebc5d70c9e399c2eb80e71ee6037c56a850f09652b560738f730536069c01785d7064e397c32780df15aa04b418c83631e464056260847e95ab400c4608e328baf039c7b986810486037c3228ad500ea00ec81a81cf0bae198c7338ce109a218bc42e80b719ce146c73783c3076e10e43e88b590bc205627a7c8131bdd3b2e01d84d50901175e32e87031c6623142eb4ad581ce3dcc06f81a705362b543318d531d96143c09683470a9e0c6c18b8e0b074a0e9c1d487d115ad143e0d381cf0312143a765c1a7005e063c2998f4f0ff605446dd81271d953d3e6a988af116a371c6b3900319f63d341a3831a95ab01a414d86450d02090c32e87031aa2175c7498983134222644718ad51e9e0f941444f739a3207c2749c2430d0201a42eb88e31a392b56381865d053600bc322836303e2090c34080690bae027c04b88e3098203f4144851d1d3e0fb41e986eb0fa21e1c42847fb834e00bc0c78533029d07c603f87fa821f01fc69a80fa81cf07c408780e709652b4e3fc86ef20412b463cd859281cf039c0f88d4703b63fc4087865b01be19fc3228ced022a0194012807f04860b14152828911ba359c66989510e023d4c1a38613089e0c6c18b83a70479039e08781f101ce12ce3848347208905ce110821d0be203f428d40e7821e07c46a3846115a201d401d8e9319c213447338ce701ea03cc28d851d016e18b40f680e70b8e0bfc0b9812f02e2405425985ba95a3069c7b9854f068e354c096831b062e33d41d383a515a62b542448ad09ee7069c0c78533068e354c0968f73063622bc839cd671e9941b61a383169fdf089c11080fd039640627b9c1511d970d1c34d4ebd8a9e2572087c1f11a8e196c06f87fd021e076c7f88ced022a01fc81088878dd61bbc7b943d98cfe351c0ed8ff10cb619143818ced00ca01fc12182c5054a3b2a087c0df0cfe0f64443803b021e1344733885d0a36147432682b30dfe2c6a443c0df005e069c443864f090a11fc00d84c1134e3fe2443c8870a72069c1ec80df0ffa07c432d8ebd1fde41b458d851b0a32044408b86fb00fe351c230812d1a323c3401e81ff0636061c31d80e31a5541b6381867f0ffa1bbc21c87870fa22144096899f134a26044ab87611ea60cbc67a4ebd89823af458d858ea01707b42dd4ebd8ffa1bbc21c87870fa21d4c42889531341221e0d380df0ffa196c4438fef1d7a3f1e327847e9d7b01fc1ec80df03e2196c230812d1a323c3401b803d1d7a2c6c28d8519022e1bec0ff831306360c8431d827905ae34aa75ec7fd0dde10e43c387d11d7a4002443c1a7005e037c26089a7110e193c242801b1ff1221e06f802f034e13044d383d90ffa07c432d84610c8a1c0c4438fc7025a3c327e3c02f09822c6c33f801b1f8e262444a862b0022163c04c809f01fa33d40bc90189f8f2c6c06f87fd01f21d7a443d0011f8e1d4a1ecc67f01be1ff432d818f0a760f6408784d11cce146c32785f1110d0f6629d83d901bd3fe672f906c9fdf00bc33f82c500d20a9481082890dd6238428e8f6f912e3c121ecc65b0ffa19fc0c7802f034e3dbc1ec8d698fc2193c7ff49a78cfe0b1403482a51ec9215e6b4809e87b319fc3fe86ef08721e2c2f98857133e269c495898111aa39541ec83ef04413dbe32287031b7a14cc4c4898b0c561434009814e93db1eac2ca4675913225a2119c1ff063507c60f882330a7214f479f82330a7a27b430781150a421bac28d84c9099e13440f885390cb6037c3fc90211ede0bfc37f86750b293dbe03f80f501ee00840f181d920ee1c4c73d49ed846614f429c81f113da3cfa744c7a10b2927b606f81cf03e208cc29e85390ff210e44f680750076338480a84d1056602e24f6c6ef034e27ac32787090f36394c0fc859508fe0ed41e0850b15f127ae0d386ef0312) (ReplayFast.packedGroup 6 0x37c7b983d913d612cc2878ce101ce191c0e788bb1d3e1e6c03a8243008e0c9c6a9803315361fcc3a18ddd065e0a0472d4ddd862e0c5400d83af075a02d26b6cd7f0b2a254429c8b459b8e36ca54dc3d913d612cc073864701be073c45d879b08063dcc2878ce10cc60c9c6a9877b03f218bc328864b1ada0f3c01a804900c5100e1ec89eb09660c9c6a980e701be196c33f8403022a2a6c5a28dd10fc21e5c227861312d621bc37590369ba319fc3fc8fd295370b04162807f15352d16323896112be365c4a9848d13db1e6c3078d7f0f9a1d0a246c49d1f45100e1ec89eb09660c9c07386471aa6037c0e788bb0f36100c33f865b07b227ac2598047064e354c07380df0ff21bbc21c848d00ea33844f682c1058a2a6e84f80f493db073c84586bd06c6258418a8d8d1ba112363fc84b30c8e073c45d879b0cb60c9c24690970c5e1d224f5c3d91aa6039c4f58d47025a0d1c18d831706c634641b7836d074e0e944f690a300ea338405d80f30996134c0f68a9a93db0f646a989eb068e04b418d8d1901ce420474d89ec93d7039c32389eb1ee61a045a281151bb638e43e889010bfa24944aa8d7f0c1e12743c6853d1c2d35fe290851b0dd635fa5a2c9eb1ee61a0412180470252039c29b864707b2354c01980df039e062428788bb00ea338474f87d1168a240c4868dc71ace222c72d81531bf20cbc18e8e4b1ab20c5421f854501e92d1606f80e70c8e073c45d8f7307b2143c6708e9f087206243408663008e354c019847908f6130428e86eb0df22d143a38e5b0a721224197877f0f4e11745454b45918222f44ab88b10d4237e46ee49eb81ce191c1ec80df0cb619fc4f581151c72240c48085fd1256371c4d08955168a113c30985210a361bac26086a30d3e0a7c3e68f690d7a0b04162807f12892d163fc86ef0fa241d45a287529c7314dc0198f7508f62d163078ef493d7039c32383d901be073c45d8e390a723cfc71c80df039e19fc32d80e70a6e1fe437787d1087227ac03a8ce11e8e240c2fe892b12aa1af47a982c1058a2d127a3c6ef01be1fe433f865b01ce191c019847908f6122426086bb0a3624ac2f8899f10a938e633f804701ce14dc323803301be36cc71c88c1117a338412d8957116211ec6e08f531bf23ab62608ddd853e02ea54dc5bb0aa2266a4f6cd53025a0d1c8408f4d063525ce094804710ed25964cd85ba8e8f011c6d9444d8066192429b8e3f1c8a01040238539025a25921ecc74707b2113408a8dda889b0f647b9874701ce113472f832720de351c0968319062e0d8c851807519c23a7c079849d0a76063c0bc8a9a889b0f647b980e721363ab21ecc74707b214e429d8b1b13da039c3a383d90a762c6c2a1812d213214e433f86470cba00cc29b87031d5a3d1c03f8d191206243412d80bf113225ec008844d063a0c6472c863b098a069c82d8d4a889b1cb4200c7850b290f6606f87470ffa19fc32e84010c26045429086eb07b2397c19387e120f242844b089330ec61e143a143d98802037c073865d0a6e1c0c1ec8f471bba3402200c0df01ce1d1c3fe900b1cbe0c9c3f090a120de351c0968ff9062e0c64162834306c60dbc851807519c2423c07a80f308020ba40f6817911ea113437e8829157224cc436818f12e541be06f8e5f21421d1c3f0832701ce191c84987ab0e85402e06f80e70ffa19fc323865d006614dc381909b1a5e04b4756807f1a323d1c481890d130202fc445876900260cbc189831b063a18ec0aa8d4b034e344a7a3c74701ce191c0198dc108f613146704ead8e06039c29b87470c8e19740198f471dca33844818dc09a5f38cc4618d008e8f197407380df0fee427472f83271a5e41bc7b98ead0a8642646a3812d087237d418b831906c60dbc1b6900b0e8e18cc328864b0222428c03a804d01ea00d484250a38066131415281a71e450446088811703fd3ab68378f7301be039c32e87f7213a397c8508d2f064e428c08a860f0a42146c37584c11d5a04b40ed8319047e0e8411c4ead8d02191c0198129008e42944a8869f12361f347568743039625cc461816ea14b090c6e3887702de01a40e58eaca14741bc7b980df01ce19743fb909d1cbe42846978327006610e4851812d1bea0c641b1836f06da402c3a189731312263446f88f91e9a0fec03a8ce1211d402e6a38745075a0e8c1d78053053601d467080bb01e6132c80550a384861fdc7198281918236347fe88f51e860a047a2506f81ce197406f87f7213a1bbc8378543213204b421c8dd6a0df039c377867f01be19743fb909d1cbe428469783270c8e41bc08a860f20f2146c4b0895f098224cc4a989731fa21d0a850c33320c941e666786bd00fe3fe4160802101e941be377867f064e397c3fb86470872375c0108127004a04b402381891c660ccc83c906f118233844b989570e8613147e84dd7864e397c7fc82c5199e375c2ad509f80423fe2697c0e70cba037c3fb909d1cbe191c019849d0a6214ec697847920ca240c4c08f2ca13b191c01985370e061f443c3872912ea25ec49589811dca096c8008f7308f21224675509b8a6e00cc24e87890a763dd40c78deaa133150c6a3812d03b6401a648c537093a3242413c8270b56208284bc6ef0c8e1314810807f1a32352c695829f0582421a84acd8d11ea3d12756c60f0216)) (q (ReplayFast.packedGroup 6 0x2047bf809d0bb2221c7ed807f0cfe397c66d892b1b8e3aa41608e551c193aa6040864f20fd383604088870cb619fc16086bd1ba225043cb8f369adb011c1998ea899b7193c09482a7005e23944a890250d4a062c3e68cda8bb3037c0408f7f008e0274094867f005e10d40c481cf205e191c2ec8fd91b8e1d1c71981650a721c243cd832f0efe18b48058e0d04421f342f88d6ca05f3dfc0e7818901be10d4040809d025219fc153802f0c9e402c11085f10a421bac72f90251b8e1d1c48985390b2a38cc3cd5025915e254449e87cd0d493f6e0179037134d027609482a7005e03f408a84350312073c10e88cd11a2234c6e388b3112a053404e831d098213144bb8e2c9eff0204817807f05b63dfc07a9023098a40bc16d8f7f01ee0784094808100fe03d406f90230bb2191c0c481cb0042011c1538fd91b8e06140b387d508763f6c2a189eb06c61c242fa4f7f810240dc08a818901fa40bc16d807f025219fc017808101be02847bf888f11261bbc6e388b3030a05340e58e5f06ea0c7481280faa05f02048179037898213147e3502f81be0a9c0178f46a0530c0c15f5023802e41027bfc12901be0a9c01780811b6a028432784851126225c7bf88b312b2078435281891cbe1f3449e501d97020c5a6d1c333086a073c6d18e32a02b1ff421a845b104e2bfa7bac06905423dd468e500b839e062409488cd11a2371c4598e3312260534384879b20513fbe0d681a921013f4e1ab835b062d3d1e1218f469a2300bc121806912e6223c6884f7586c6397c7b14f6984864072702c5311c093d5616b8b8090af33f403482a110ad3d1e034809f12e6223a71cc8e507312bb629d876282e704b418b408181be0c7c0b98645010204545768d931d6e346c6ed8e391b1e34b2576c17301be0c7c04080330a6e216484081150fae19fc322865b1c72240c2fe8da912aa12343078d7e90b3191426282a71dbe11ea040c0df0fae05cc18f811513da3d1c75b8d1b1bb610dc69688e713420204268851d0a361bac2f8860f0f1a2162040c0df02e604547a38eb71a3627b418f8ddb1a5a23a445988e51ace00bc0d68aed15aa04a469a81f10d120b7c0aa80f707020dfc040853303c61204242860f0b1e133c76381f71f513d1e0b981151e8e01d401d8e6709a2193428e851b01720c1437f86129e8f037c3eb867f0c8a27b40b98115110e1a844ad88ef12a224ac18f81ad07320e6c7a38ef507ae196c35e4f4781be256444b8173022a078480c8f551d41100629c84009deb0e641e9839a9d430a9c0d6802f0142027c07e800f001240bc07b4e9b911625fa485c90b02a93a466a381db021d370601788e911d622cc44a8155001e025a688d015013d07260e481c681c708ec071824088070d6c196417381be0c7c0d48173080610d468880330c9214dc3eb8dc113d6346c6974dc181be1f5c68885370066100c21a81731a8e06a418f829f054e01d467080f303ca370426080bb0a36387e2e381c29b83192478b847b0e021c0c4868a9f11de0e52697c649072a23a42fe89791eea1cbc39887010e061e1433183471d41346e1b1836503e1344606f8403086a05cc0d4831f0fae19144f6839b13d623946b3903515db27b42308d4715aa01fc69a868901ea34ec0968117057e00f40154ad586ca01a456a49ed854e00ec67084d1032527ae33f81a9073623ac476895711aa2f7c35386a109821bac28e851901fa17c458d818f044d100e0b980df03520c7c20180330c9214dc4f588b504b611ec2628f9493d70554093892e880705cc0f58fa71a8e037c0d4831f08060b9407d80f700ca01d407e802f0542025c44a88eb13d63bfa201c17303d63e9c06f81a9063e1a0c7ca802f037e0a8414087d7025a0cfc4cc8d1115ae2bb412282bc850301a4811417381be06a418f812903120a0401986490a6e053445a88b104b6233c23d84c1080610d40e781728807100c06f831f025206240d482810066053445988e905ca3c0477f82a313d71f5c7484403850214dc019864901be0c7c09481890352053445a825b1162233c4ab803308f6130406f81a9098a33846e0851b1d8610ec2f88fee8503011c0c4812901be06a418f87d70c8a0a046c989eb086a0e6c47488b3080527ae06f8d93025206a439f82e51e0227ac35086a70dd6130428e80fd19c200bc80f49eb831204a40d4895512b622cc477814d073600b421d905c8503037c18f86450fae062409481a90cfe0a0421a81cf08060f6645a88b112ae233c110821d0be203f46bf428181be0a04016802f00ea338473384d1017214743178653060a0adc0b6428181be0c7c14083411aa6196c0238189025206a40a688af116a22c46e38957119e0f640e581850ea610ec260817287b322cc47488af01be1f5c1ec862910ee01944f5803b19c2399c26880f70172194c16882b705b527ae81782a701f6008449042818cb6011c0c4812901be06a418f87030a8634bc33f8281117a24c41ec8403829a00b4017906087b319144578ee505b605b47bf8f9c850322c46b980070299039e1218683017d037e06f80e700660f646a9864713d60c9c25984031ee6090c3408281022a346c48185fd12e6255403289ed1bbb424c45d8d591c3d346e14089eb01ce191c1ec8a9b0f36183c2cb44c385c6013c2614a9b8066127468d42818806) (q (ReplayFast.packedGroup 6 0x338430880f501e6423c32382c103da07941bd84c10a3a146c37582ff1c3e02ec05b8039056e0a440ec84bf1636181438687f9202a2a7c845437b8046027403a8d4719c203cc0f281ed01ea0b0404086110c8e42040ea908f0cb619fc06f837b0f7a076458d87ab0a36148426984cb0dd61aac35189511256395484446ab83860a7c21f8df50b761a2c20bc3811a95076621a8531031e2a6c481890d11e2222c0a88e5f025a3dfc18e87fd20d9075604e8f950047196c04e808119c2184432381d50046130428d860f00df123471e8a9a8047027467081d5110e01d403780810c22191c33f80df082e072c45d860f0a36134c26585db0d5603d4011829f0d4625444c08f368047008c00b81d903c6338403a8d3b016a18bc345822b11563ea43f78eb10ffa0ccc40f8437019e3112355c0df00de020404e86110c8e33840ea88870bb6105c0e588bb0c1e146c290865b05820bfc16b87bd0df61aac057c039006a02bc13c845104811ef63ea8dd11ce238a2355c5350beb1eac2cb45db8cfe0a8c6d88a3c882f0754040809d0c22191c670806f0cb6037c7f8901901ee012402782c1082e0b3429a86130a421bec2ed851b055e02cc13c84510479176e06f865b00de027467080810c22191c80c80f7058214d40ea86130a421bec7f8804f0092008472f8b81062e1aac13c8651049d14d6761841d9ce2374220bc2c10cb6037c15182e9210e3dc20eac09d00de338404086110c8e037c21a8189039e22ec0ea84c10a36390c2f88b1b04421f543fc8da683ab01bc0e7818901be10d404e807519c2020430886470066196c33f8417083a03d400b802103aa14d4468895504421a8c2f88f928a6b06240948d8d116638b418e814c883b037c040809d00ea196c0378ce10c22191c20b81cf117600cc33f82c106f60b3420e81d5210e2c6c29086eb0d4625444aa892b1b8e17f435f8747091211da20ece5f039e10d400d8535064638b46ab841c8a6b062421a8455151202bc52b437b858210d4151837b210e098412f8263056e3f4a20bc1cf086a03dc07982c10042013c1bd82cd082e397c1918e2d1ab2107618c8d8d06c623d41fb4417839e062421a845514c50dee16082a305d2421c17d82f900b1075614f8193016a172c038c195038501be04e807501be01bc2608ce10a3a146c03881e10c26406407b80b905b60b447f1407180de130404e8ce10a3601d406f807105b603d407b801703d2387c05b40718312020404e86110c8e00cc03784c119c2146c06f837b025201d403881cb03d222ec20e8e1f163636ec0a680b7087611a4732840715e901c6670851b0a3a0204308807501be406407b80b905a2372437f8b1b0a621274769406f8252027403a808101be338430880330c8e0dec03782db01ea03dc01081cb03c2062420e814d1cbe0dd42fa406f81be02741bd80810c22191c0198ce10252196c33f8243008e105c0f088871fe203dc3518021058225444aa892b1b8e359c4b98ee50bfa1af435f828700de01c4380847b08ee176c3de848906c614d4296859d0636232c19781d502dd105e1bd8ce1025201d40c4841701ea03dc01081cb083a10660a68e5f063a106220ec8af116a371c4ab8bdf0309105e67084170036406420e84210b67397c18d441785a20dec6708075082e03cc0f4841d0842344415b82452009105e16880210b660adc1228e5f0632105c18b45b3831234442d685b31cbe241c2a1855d14e534466708de71a2221721bdcce100ea0a7c15182db01ea0a5407b801706f607846f381931a23172c0e14cdb85b6389a467c0810c23193c733410f8102193c733809d8102037c04e8cdb0c2240dc6a38d1b054e00bc791807f1a6a1a24748810f01ea34ec21a81bf039603f408b8ea1205202843238269048a224c44884550bfa233c574847b028e0872308c0df054e020430884c50c9e34446da461181be027466d8d1b054e00bc0408f4700fe34d40f886891a7636d43238ea901ee072c45d8e9f0faa10dc1cb88eb12ae39d41c086eb0402148437187f30c22368c3314ea9805e03f408a9029086a06240e78249201608726dac07f013a34d43448d3b0102037c754864f2052091c2424cdb813a037c153802f01020b9466d8fa703d61a040348f7501ee3dbc4704cdb81be0274153802f01023c047a384c50c9e344204ec081206e027249ec2a72052294204eccdb013a351c32d80df054e00bc040885700fe33b421a893d0c8e36d407a908f05820b348438f7d11e2397c0968f7f0ffa0d1c18b831b06460a3c7e9c45500b13dfe1ff83fd065e2e427bec93d0c8e00bc06f89031fb214c423d4db58c8e19fc153802f01fa02846da88930dde17f423d85310fdd24f666d80df013a00bc42b807f19da10d46a3865b054e02042308ea101ea0b04166893d1256374472f812d1e1a00f415f80591fa6115249ec64f086a0a9c017888f115e239404f800f1cbe04b44b8873b0f9a24f40c787ee9d43193c2308435054e03f408b80a1112a23ac72f812d1e1a25c439d803d0f9a40a402c845506be34e266dc09d0cfe037c153802f01023e9c0f58f750502238444b8ea1098213143278482813b020481b809c8bb3371c489409d81be02047bf809d0cb619fc15385d9110e336c32386a312a236a44c0848d0c1e3cde83e8e0d8666150c7be4cdb81be) (ReplayFast.packedGroup 6 0x87429b8a7293c7008c0e6818901be191c32d806f09be235433f81d50066010c09489d91a3e03f457a8da91b8e25cc24c81850a861f5437783751fca278c3f4879a95eb06240d486470cb601bc0198129115e25440a7814d06ea14dc57a4d1f839a06240d4804301aa227c44d8d8d119a061421d821c99e7146c26086470066240c4a8847b1afe14dc3ea87ee8eb7371c05f8e370eb6395a57ace651d861fba544c6351ae929ce21d87ee93cb130405d49d98cfe090c16382a32055235606f864703aa008c46a806500da0da46938d131a9618ec48389d90046137c32d80df03aa2354032806d1a260da46a5863b0bb604a40c481cd13ca22bc81d85431a62368471b49e58cb619fc4958dc7030a276e37786be920f196c03748d5804607542ed80df0c8e19fc46a862304860da403c8d271a26352c31d806f120e276622281b7023a183c21f8e010479241e26f8623008606240e680dd137e227c6b18411084a36344b389d113ca061441c86be91ab008c0ea85db01be00cc021812910fa149c44f80230086196c26f80dd039a23b2446c6471535075606f80330046019c0ea81ad0c8e1314153809f1126225c45985fd12b20dec23d8bdf0a6e1fba25ccd53120d10b61508f6883ab008c03380df0066010c09488d50cfe131453989dd06d211144ed860f0cb612e425b89d91512146c0ea8f9b01fa0b0421644b98cb6008c46a80df098a2774021806714e60da422289db0c1e191c33f803302520a7c57a8da910ee223424c89d113be354c29c8df708360efc42389e2896f12e40dd84b695eb2544447802300ce026c79d86a2911b183c222892b10ee33ac4464acf99e6027a4edc647006604a4298847b1206276c43b48fd864e0f2225cc3cb0b9212de23384b70972352a1e3c327078d037e83180df0cfe008c0218129005e019c15381ad11aa29cc56788fd15ea130423f8a890c86193c18f87d70cb60534350818912a2183c4b986291d492bd606f88d514e600bc0d682a70046019c33f8043013e223c44b8da912b22bd4242801b0cb612642a1837520252b3e0d682a70046019c0178043025222bc45a889b112a255c567809f012e130407e851b0c260e3c5ef4af58c86193c3eb86a691fb06b401781290316053c0a687bd0036233e1ba8e6281bf2bd41b480df1cce01e46898fba81bf2bd41b4867f0046010c094802f00ce2354467865b11fa2a2468f84450c1e146c0ea80fd058210b406f801b004a120c3178d2a885b227c4b080d50d76072c3f9842c9a3f008c0218acf113e037c00d848091fb233c46a802300ce00bc57a84c1099e277447e864f090a344600d8e6099531e6c2ca48fd8c1e111432d8023008604a447e8d111222257c3458499195214e42a18e88995319fc3e886ef0fce32a4637883b0d75344632d83690046010c09488fd122212642a188ed058234ac0129038991b005444248ed913a257c33f88ed004523f6307844512a6149c3a9888d93a2277c21ec43d0b32223447e49dd80ce00bc02181a70202323456748cf91aa008c033802f15ea0da402181290cb614f469888cf1222246469e84450a4e23144ee80ab12261aac19781cb026610ac2ac88110aad233e02188cf159d32367ae809895eb29cc8314a898dd61bbc75d4a7380460b1c03682430cfe010c094802f054a40aa476c0d711961afa46ac4df0045233e44f8d8d1c6d232e07e888691730cbc72648ab80ce0b1c34182a105110756011851b0a3203f437581d4903f14c464647bd8a664102386c03b09011aae0c58129116a23040b5832f06260c6c18e80811cbd1aa603c8d130169176e16082c71a4d0e3e30e887683ab035c0ea8d630c46259c35f4291802a23820eac0d710fa227a06fcd971a62150c81c409d80321212040c1290a66357a011c0df0102008c0d681a900ea4204085809d1b263adc68d86111bb600cc32387d5086e043c307851b0a42130437586a912aa256c2fe88ef08f6052c1c9410f806604a40c585311536377448680af863a22e204ec0df004606b40d490810252042c040867f0cb6027408780330c8e221c023806f0c1e146c26080af0d4625444aa892b1b8e26042fe847b028638343cd85950a72059c0b583ef07e61af2057c0df013a008c0d681a90216221c08786472102196c03a806f0c1e146c26085db0a4219fc0d1829f071e02d46bf801712a203d449582c1059a0b5c6e886fb015d043e06f8023035a233a04ec65b0cfe037c01181ad0352042c03a81a303c23fc407b901900420b6c16880b7016a090c15184c109a20adc4438647048a1a8c4a88d671dca151438083188047020406f809d00ea008c6c981d51a8e0a4468d810f0c8e338407a841911ba359c2fe88e515363a7c72f812d12e10a466a382e51f49075606f80231b26027404081d51a36338414886111bb6191c3ea8437072e23a447588b312ae0dec307851b0a4213043758e7488330b0470e8d3486f700cc094818b1a3d0a4606f8081013a008c6c981d519c2346c0c48435039e184432388bb1d3e1f541cb88e511da371c46a87471c6638ac29c879b0be216520ecc6631c15075609480df0046027403a808105ca075475b80f501ee062401081cb204600cc3238eff0faa10ec780868107b210620eac09d19c1008e04e80750102037c33f865b0046351c84081d5086a)))) (q (q (ReplayFast.packedGroup 6 0x38ce77289029c531974023854306663afc3b44e2796ae2d443908b588d9318b43644e1d864e384e72f874294eb2af4551869d14e9382e18c83131aa60cbc3c4853b0cba353484185829c03384c0a84deb83ae06cc11b44758a6200cc6f58474850300bc0d6836500d20a8468e828111c235ec44b8f309bbb00f41274559867e24da082c1050ab1359603686831aca0a326eac6451de137263ed8dc386e61f2a6dac6a11d821a7a6d8c245057d369e6ea8dc29b47076c4a44d3f8cba011c19984971a7e1d8a6cdc24313ad357e16e8d5e9b3317343f34d5f86ea10a26acc7030ffa1d7a679c6570cb224e2539c7891cbd17660ae803b08c200aa0aec03b025a35ec327862f0c5a1c3424d8177024e29cc29e881f0316176467988c11b8e34f44918d0d02ba3e8c2c184d90cba3bda2ecc12d004200ec0128a730316207c29e8d7b0c9e18bc316870d093605dc67080b7034635647d18e090c42196c32e8e6f01e6231c0e585d912e935660128911123222c4462815119f60c7c4764c17853e305a4e4c1b71391353e0d181a91391347e331877e880709142014cf383a6010c0c58166982f06346894ba387560ef418a4b07858624d240dc4351745063634082c300da353c433417782ee063440d88190cc61c5249ac06d051119e633186790cee1e046f2481b825a011c0bb803b0a861974386849b092e244449a80250c8a1c0c6a88f1c8bbb1c0c3e887871e3e4002243c6871b3106360bb812d0a52063440c881b0ab90636539803b090205dc294812d0ab2155c2f18d610bce2c1c03686810486177429c80250076063437584870c86193c76385150dee1f4416080b9053e23620c6cd6100da011c09382010582063428f4b2f85463472583c02500423e5a0bbc03b02ee24d2544cce101e505de5448a730cfe04b43228b0701be14f424d865b008e125c48c8da9118a248c0558e17065e1e143c4878d02ed2c1e0128127007613640c5881f0e1a126c27e815d0a7a02dc4888da9034622c44918151029e160c38e80070936196c6cd8fa2951314a429c8a73025a00ec0c5881f0e1a126c32d8fa30ab2155c6d488111246354c1a085830f0a1dec3168d7a94e700ec251848093d7111c3f0886e93af1a046b949b185821b12476c1b7176122ae32e80be903f14cc49a478f9b2e258426ac67f0f1d133626a84cd0b7519d632d8d0d1b061b12207c4df1a1a360c36042f185e20984176421d84f207fc190831681bf008c06f865b008a137c207821d103e19fc3238863025a19d43ab80791ca20dd431d87011cbe398c6a585370fae0a7c77388ab0c1d1d5e33f84df008a196c12182c705461d6c46e8d671a92365c669895112be12645ef86c50a721d5c20d4675825a191c33f80fd023a06a447680791ca20dd431d87011cbe398c6a585370fae02a439789b10ce923b603682c71aca1d6a46ace3d1a19207e10e840f0046137c32d80df0bb6207c828812d06ce398431d891d20be1bbc8334863806612742988e3e903f008c10e840f01be03f4323865b20a20d9c31d8701123a01b443146018c7618d41a4854f2019087620780df043a077446a8601103e183c28d82390b96071c2db8466903f103c01184df103d180646a80df043a07740118067081e00cc26f8045088a23b468689d71222149c09386011cc123b624e860f047d235606f8023165e2352467ce5f1ca1087601184df081e04040d3803301be233c0df821d1ca2397c29b8b06919f008c0808a88903f127440f48ab963610ec4f5440f881e418a33ac62b12f5103e539802309be037c0178067035a0a9c5978c1702020774207901b0c1e146c11f84c10892027c33a8cea881f037c01182a7165e305c08081dd025a0cfc45582c1058e39441ba863b1a56109c217801f081d22ae01182a701be2cbc60b8101110e19fc03384df008a196c47686bf116235244b088ab1b2e12644678494982f06b40118067005e137c022865b01be27ec04b81bf111e07746d48c16965f0a9c0d68067005e137c022865b01fa025c4478da911362cba467c1ad005e15a42b1814f02a2049c4674c17867e12645d2c53918392cbe24c8de10a723aba539c0df19e6305c01180df14e60404443844503ba414c33f802309be011432d80df0d7e25846cb84990a720cfc5d24a73804600bc60b84df0cb6037c597844503ba29cc11b4cf3a0ae399a60bd06311ab03f401184df0cb6037c0178b2f088a077480b88d50c1e08ec539c1a314e52356011806709be011432d80df0a76235424c4b2f80462a2601784df0cb6037c0d38a73951229ca57ac7f30d752a26163836900ce19fc828812d067e3984189863b0e0219147d0829f077a025c4d880bf111d29ce033867f09be011432d80d7113a358c4488967012e026434c86be93c7227c6cb849891ab2464452905301ad1d6e33f806d058e0a8c14443d9965e032c60b421d80ce0a8482c88aa83ab184c11f418580ce19fc16382a50511037e011804301be075433f864711aa196c26f806f030a0474307888719e636a449584990d7e1aec29c854305820b1c3f9837515121c520c2c0df0c8e196c037802311aa19fc01981cd13c60044036818515ea03f410e4185804607340c481a90252371c05f875b030a1c043ea843b07b205341ba831d1bed08760c481a9006604a445788cd029e) (q (ReplayFast.packedGroup 6 0x116423185b903e6070c52144639a261f543f684631c4602b60568d9483cf04b4766850b0b7601dc0f383770a2e02b40d045b38996138c3438eea8a2f04b403b8377005618fc7b1450b825a11962a4899a88c7118c23289b3138606542dd40a3841e2f04019812d0c660a7c3078b1b0872074428b84c109e6142c05880a30c8e00ac31c863f1e76243c7bf88f511ee23cc2fe88df11ce11ec29b86691a2606a44b845178c1e074458d8439041e2f04019812d0c660a7c30285ff008a145c01c8035014e02b44dc8a3503e629b45218c171d4a0acc26c86470d02090c28e8ab90dd61bd446c81ff0fa216ca55cc75d074a0e7c46e8b3d158a04ee09d887c948710e45214a358c6602b400c860f03a22c6c21c820f025a28d40d0836d148706a422c8ac4946b16e41078bc1025a17fc58d819f146a16242a781790fee07dc18d8e5f0a6e1e1c65a4a35937218cc05680a70032083c30780451636074421c812d03060cbc1a380c10fee28d479b88f7110627042448b111572083452149c190ce03743448f48937300d401c820f025a18cc3078b1b0b0e12b427c8511030605fc0ff834701820be41004517841e04b42ff860f0a2e161c289817f03e6065403b80b68a2f183c0e88b1b0872083c5e0812d0c6618142ff851703e626e46ca802b00f627043e8853716de2d4422c83b8938304b46654517825a01dc01586390c7a18fc28b89b9937a270423489b88a2f01dc0968195033e02dc18d85170a020d1c0608de49783128c83146338c6601e403b807b0032009430285ff0c1e083c0228b1b0be2332c3e88bc11efb128c8304ccb9bea332c77885bb1d9a10e40e8866905861fdc6a488f31efd18ce302860f041e2c6c319812d1cbe3df45378e611ec60a8c0d487d51cd60ddc0e18ad69efb083c3198ef11cbe04b430285ff0c1e2c6c7be831b175205f27bec7f703a210e4096832f066e3cdc47b88df0cd21a2469d8ff91d1a3bdc3ea8e6b070207dc6454ef19cbe153c3cd8ef09ef3128c308463396361f4430285ff0c1e083c02285f10c6622fc5e0c0330a6e19145e08ea504861a047ba9051123e10e432282430d023dd482881d100da3dbc3ae836f06da237447087e703e617f46b18b5908f6034c1d08f789eeb1c046a987871ee322ac4ba87289edf090c096905106360d1c32e878713ae1fdc4d088529ebb1c046a9872f1e8f22ac4ba4bc18a6e10ec0d487e9063e34bc1b18e8d05462f02319c12d0c5e18c4319802b007200ec32a853704e6099413b8f4708761fa422f8c729e8f3ae482882e70872247c22e8c049e771fcc3fb854f1df13c7e3818d5a9de30d1c68f4ed9868e3b62766c33f133139963248728998f0a8478e48bf8946399a107c20f117e163478f8ef120c5268e16e8689198d22fe4d1820f841e17c42a188bf0c1d268e094820f008a3b340e98333134600cc7328f3b1b1a3fa279dc20f0666074c58d87f7008a23d479b84371d4a090c03684c711823fa279bc3ff07f60b0416183631aed3c7e107833303a62c6c3fb80450c1e18140fd8e5b14da4252732cecd0252083c24d8e650c1d268e251833316361fdc2f886111d761c0c3c387d11346214c21c860e934704a44cf89a31b8e25e44508729028e1caa778c20f008a29bc01985430252090c0368ef09d9b04a40228a6f048601b476685930a72418c0198ef1898e230471b860e9d9b01b41218129041e011424d84a30066376629389111b4b19742a1849694c300cc00a420f841e3b0246bc06500da3c6a107c60f03f62c6c21c88d7041e1c243cd81cd0c0a198c2f8818914da36944608dc71b1a237c46688f51c5606a46ec83ff0fe61dec19c8a609bb30c9c384832f0eba0c526d2ce371cae14e41978d1e94db10e4160891f058611640d48689158a065c0e148d7841e1c243cd860f039a198c58d85f102023c7c3bc8d1f10320cbc21c81891b4a395a393cf7b1bb23d12112c129005e06240d3822511a2235c45989a919f236ec0a6872710a5083e307820f103207ec40981cd0c0a2c6c3e887e7031229b210fc43908b23b32107cb1b041e1f44778420f8c1e198c2f88f1f020207340c481a7043e23346e38e57065e083a78fc60f0be214e445fc101039a06240d388bf1c6d3bc6307860516363bc42c481cd0cc6354c145877b087207ec19c8f1f1e6e1fa448f818914c3298477b8a629e6f10e44e18e270c8211741848ef71d6d3c7e21c86890d0a0b0c3f38b391dee389a778c60f039a18143318b1b1de21e9c78f86890d0a1f9c38a843903f60b0c5ac8ef716713c7e77887a70c1e198c58d8f371e3e1ba279bcef10f4e183c3318b1b09fe1b8478fcec1039a10e40fd8ef71e0306245314ef785f61172778c6631aa61de2773c4f90a22379276ccd531a3d1c6e3cd871a9da71a0446c4ec19032198c14585890e293afe121806d10ed37d60978df49d6f18b475b4ebb8c8a191c3084eb78c5e1b82757c06d14dd33260d3802f1991124e29c849109261974023854e81cf1924381865901cd39d63f08e1c900b0c7c1ca47db8d0a20143ed87171ce93aa677186a087e31aec1f886be9d4b1a2475c4ea192561aea744c65d1ae5247e16082c30d1201e448f4a6b806611ea533c62d0c621de2390c1590312299c536872114d539d61b787ca9ce304a4732c65d008e150c24b8da11db1) (ReplayFast.packedGroup 6 0x7143f9820f0c1e028c3be858d004613fc27982e101de1c54316847f031214dc53e86b115610b863f981c50efa163401184e50c0a17fc1708349085d0dde0108d36869312e41bc8def06910b863f981c50efa163401184f30f4e083c30782e105a20a0c0c485370d1e2a1a1a4c99912c90a0e240847f006e3622107c1c5137104be3df882482571ad41a4812b025e1df440a85ba838b028c58d86590fea071401184d905061e1c381846f1a8e04b4107900106ee1d82107c20f131111be02385431fbd0a0e0e2802309b2028c58d87f50cb20a0c3c78a3485070a0c47b88b5038a008c2798fc71cbe140427280a316361fd432c86050bfe183c6a3812d1bea24bc413843908de15d407881cb03ca3dfc2dd82c50d160e04695457580ea2b4c03f446f8872397c1608f7f0ab60c7419183271dee06a46348c63146211a410181508507071401184d901462c6c3fa8659041f24fc26a41c589f2144428284a30b1a161c0518b1b0fea183c0e2820f128e04b441384390dde321422c8dd6841f011c2a18a3512222464462820f0cb204a40c48aaf02d62a9c5508ab5135a1d3c23786ad1ae1083e0c48ab6838b028c58d87f50cb21e1c38181c50a863f7451a41c58b1a161c0518b1b0fea351c4a3812d104e10e40c18caf1912330419b8ef70d6630c2051cb1b0146083c0e2865d0c1e181470180230b0e163428984a30a0a144452089850f0e1c0c32489a30a86351c4a3812d087215d40c1832f1ab63c844c4898d06c623e40f883ff04860a0c31549859482008c24d89851cbe36a44788a351a8e251c09684390aea060c19783fb06c6346c5d64a6d9a6a01fc07a4a418fe61fdc7684a358a86011c32e8da50a2e34c24ffc49b004527ce1218069138700bc0948526838b028c0e289b98a9e1d324d9c54f1b45071605181c50b0e18fa4cdc38106fe3ea219ac1e11af9071619a820f01462c6c760899b1a36183c21b87d3039e06ac22c89b30b8e071410fc5b9032a087a4d9c7d315fa3b54579499b81463dcc1078ec1163617c480188d30c1e069c0c48e2a921700bc094831f035a242c69643358f361c2433187790bbe206468f832f0c1e028c0238335041e2c6c70180230a26128c018899b02b2067c0f8824300d23ff44608e5a933706244d945759a8e072c2ba908e866b083c0518b1b0c1e17fc3028e030046126c2c3858d0a2614142888639066a1e1c4cd89a2866b098c13b827504de397c5c08eb10e8626e417a87bf03ee0cd24dcce5f02e60c547388e6b06cd268e55b8a41192e024c1018215041a2f1c5b98c77161a3cbc1db499b8a86351c4dc420f9346083c25142b588ba2a42107c9a30b1a161c6f980a319c2181409f849b0c1e01d415a820f0c72266c07a82e51ce226e609683370305266e0208d471b4a150c738891905ca231449880f6856b01d416980f701ea005c05b885d032a070c159420f9346144425684af0b66028c67086050bfe04fc2c685870c1e2c6c15a8d47128e04b473b899b030616ec1a381ff0e2e083c328832903f10ad603a8189136626e415a8439087637ec172853701ea008473049b988ba0b947ea42b5951e2a345488a930a8614dc41e8d5d1aa6347c54a8345079e1fb45c080390ca20ad412749b381ee0b9477b8439039e298a4d1c0a30c7f380c011463984d209dc13a826f1aa60f3c68f46339222240436145498d1234d42b6420f81462c6c32e87f70e06083c02385431c520ccc6a085178936119626c8022841f1c0c58d87f7014619746a3812d041e356c8008377865e3e3a107c0a3206a19243818b1b0f0e260c48285370fa21ca20f3c63f005504e629b8f7c8147183c58d81e7087204e42d980a3004218142ff820f0be20ddc14f842d04861a04151822708c60db41b785bb0a9239ea231c319064e1f447b7442d9d1a3a941bf8e6b035211640e18e2286ef074421c842d1d4a06a422c87d508c60ddc1608a6d175235da231cd531cbe1c5c3fb81f70fca322a1bbc97111ca23c41bb442d84860b0c3408b07044e352447983779efe1fdc3318f3a83cf04e40518021041e2c6c5378243067e079c3188e5f117e1f444e385370c921a047ae41e7841e3d8c1bb81e6844f18c472f88bf0fa2191429b8f7483cf083c05180211d9a04e42d986050bfe11942dd41398146007c3078045163617c401781a708c63c7430781a7163617c402280a3003e00bc23181e7087604040338517044e10b41508137027237043ea839a8a2f00bc4698895198e025a231c10100ce118c46688d3113622547bd809705820b0c14f8f40814718142ff860f008a2c6c2f880a300ce00bc08081a70a2e074423188cd11a6226c44a8f7b012e0b04161829f0d1234ec14b80831a32021c0f98a428a2f183c05181a7020200bc033820f163617c40f3851711a6225404b829f0542268a0f3cb1b041e183c2ff860503ce069c08086331e36020c04280870b7637d42a487d10fce2c3c4ff85130a022c042448b088c67183c0d38101005e019c022901f054a049c04b8e611d82223c38186450cba3b922acc6891f65145e0d3843b0446072c2ac41e78b72021c0f344638872074411141e78b72069c080812d0e2e3b3421c81d103e6290c56289f306de0c1c18c831b06aa1172051c6050bfe183c1078b1b0c6604b42d981e703a2028c0368d130352))) (q (ReplayFast.packedGroup 6 0x10440e2807d0bfe183c50e8c2d0fea2a041068ae1032a07d42a7877d0f3618043f483ba8407028c09584ff038a01f43078b1b041e0b04209840b04aa19fc32287d10dde080c16a824300da41c446c829f01760eec1d98cc318761fd431542038fa21fa45bd8a4b04062af216ac12b041e0b5420580a316361bbc22f825505f61014209844305d5117e051812b038a01f43078589183a07345a18a6902c22dc2175cb1b0fa2181405182eb123a18d431d868b0ef61f9c3fa878719890bae0518b1b0dde04ac27f81c500fa183c1b884a305050956051812b09fe143c10782fb080a102c20981c500fa183c58d86ef06e2095417587f516fa073446742eb85f604ac2058413014613fc3078b1b0e121e6c3bd862d0c6a3a9c0fc835b08bd09560518b1b0dde0b0409581c500fa183c17582550aee07345be87f50e1240ca2bbc0a3025613fc287864716361bbc03e84df0cb63e7c288c7011ec5083e051812b038a01f43078b1b041e0b1c3778a1d166a080c540437d80da0b1c26f804501b9083e051812b038a01f43028b1b041e0da437787d51cd61444615420f841e028c09584ff0a1e071403e860f16360b841be86ef06e2176c3ea851086fb028c09581c500fa183c58d837d1aea04043778a1c86fb028c09581c500fa17fc58d868d0dde2cd42778a3a85c3028c09584ff0a1e071403e86050c1e2c6c17087c106fa1bbc3f68c13098a349a170c0a3025613fc28781c50c1e2c6c6ba829705c20ee21bec7c10dde1fb42ed8371898a040451b420f814604ac0e2807d0c0a183c58d8371058e1ac41be8577041d0df61b4837d0fc9083e14b83b90fca373c3df820e8d631f443778511949603245bd4371814604ac27f81c500fa18143078b1b06e21444300c7d10dde30aa288c5b90fca0eec1dc80bb0202069c4fa43719636028c09581c509fe1f443778a1d18560dc43f483b889ff141427980de86e301f43078605020202ec0e183ba841f0d5c21741c58a2213fc06f412b80fa17fc30780a316360b240e8820f038a20942dc87bf03e60dc409587d11671161e26f8b2c86e307cc0e884390fa22d6219dc4df183d083e03e860f03a22c6c21c80a3059217fc1078587038a209c41287090a9e16d42dc87bf03e61b243bf84df09de0cec5968ef7169d071603e85ff0c1e2c6c05181c503e606543fc843906e201f42ff860f1636028c0e281f3032a1fe4164812b18422b9c2c6c1431509161e58d80a30ff2183c21c807d059217fc3cd87ad104e07140f9819506e2117477b8307150a2b9c1068a2286e32a5c63a814315fd083e03e860f03a2028c16485ff163607ec0e28827104a1c243df879b087234e43a1864b0dde083c5aa8b2b05fe1bfa107c35b08ba3bdc0c48309150107160e887f908720b245ad8b3b02573bdc17d826305dd01f61078b1b014604ac112807d038a1e6c384821f0d1e17fc307858d0b0e0dc441281891636028c3fc8e43157d1636107812b044a01f428781c50f361c2434785ff0c1e028c58d85f106e2209453381f9064e062401981a9201638aa1b8c1cf0ff210e42dc81590dde2df45aa87bf08b241aa104c371123904ae0e2807d0f36089430285ff0412153c35a86010256009427284be8413183c58d820901460624377860f03521a3c0e2860514ba12e40e142098b1a089403e821f0d1e071430781890f361c240518b1b0dde08240d180bb13e2084454883b107721d0a104c0a316361bbc0c4879b0e121ac452e8abb13e220d44208209157e2af453483c1075e108c18a46b183122a4452e83bb076e29d22c6c22500fa143c347860f01462c6c0c486ef098a2a8a287c4a31f8d0b8637782a7098a0b845dc826f04d20afa170c43b0dde0a9c2628c651b9e2ee2070c2a717bd01f60e280e100fa0d0210fc5130a02008a03ec20f044a183c0518b1b039e10e43fc821f00f9089628284f30045087e2f880fd044a338203ecb1b0bfe028c307820f05c205642dc8825033e01f40ca87f90872038434781c5043e13e4077850f1c863212287c35708ba0c0414a850f0175087e58d85ff0146183c10782e102b216e4412807d032a1fe421c80e1038a196c01185870b1a128c3c086ad06ae116410f845d01ea0c0484b870a8d5b2a5c518820d15fd1a3e28884ff00450b86070820f038a17fc30780a316360b84011850109fe1fe421c81cf0d1e2d545ad8771104a2d5c3df883d16b11a3e0e78459043e0ddc6a985750fa21bbc5bd4575876a0e8c18c42e19636028c3fc860f0872083c0e780e10bfe163428984f901ee087c713812f16b5087e1ab8ef681c3083c0e285ff0c1e028c58d82e1039e038401185870b1a1df441285b90f7e1c82070c0e109f2140427984ff1636028c170860f041e073c0e286050bfe354c10f857502b2390c53445758262222210fc1cf0fa611640d48f33043e070a070c0e1041d0d263e4882485c3083c307818906920b8410781c5025214dc019862b0bf2126c2ba462b863a0c7c80745758046136410781290146196c58d857502a50d2617080a30cb62c6c251802309b20d242bac8af125613521a4c4a3004613cc10781290aea183a170c20f0146196c3078b1b05c214e42c385890046136427f84f31a622444458812903120d2429b8575890211fc674802d003618c4725814c86932acc4188ab085c3) (q (ReplayFast.packedGroup 6 0x293c500829d0d1636622dec0a5012628c2179c6ef0ff2038c0a3830b060a0c2405d84b518d2303c16482f31042318c2348c74896b10e421b81b685e713ec25184c500ea217400b80f4828f01f461682c9022e148c53a851e81c71fe437782f301c60b0416482c5022e08940a384f10a0e32b45268cbb0ba612d455f8cb1042e01542de81070bee22b44a144b5822e01fc27880f51a8e1bbc2838a3b0936196c19dcfa312322314489414781c60b2408b82c1058a196c11284c10ff21bbc33f802309b213d435d8cbb1926257c4a9833b028e15ac658433b80fe20fc60d87cd190a1a9434f83010c8e0a544f683a2828f130403f865b0cfe1fe437784d90d76257c4a987531256267c4b08d97044a13d465d8a4d096a13a43c2879b146a351c6fa80f103b6079421c821310a22c5c3ea85cb20ed038e3fc86ef01c630b428384f50676008a071c7f90dde0bf417d82ff149a321421c80e3044a13cc656814701962df20a3c22d162e2afc0a18cb081c71fe417d86ef05fe321421b843905f22f540a38a97054a0bc40db80e2952f0bfc54b82cc828f1fe437782ff05f6321465d88471986306c26084d90d82257c4a987530e7230f46588147157d2a5e37784df195904be2ef812e95270d9421b82c50ff2303c5f68f2506912a46139826f0f1a1eec63e48319d2a20c4640883718f920c6419883118f52a3e5478c0710923022547c84d1096308a543c12308960c3253ec17f04de098453e41ab8a460c1c09181ab03a207cc5624a7d8a860d3419981d3168129d609f84a294d312d427748d591aa11da307ca6905fa0bec17f860f146129a66148a2306160c1c616884f181d17ae2f685eb04012976161810c94971a24130826f04e209cc5cb4a4980863ca2523c1ad15ad28fe139827104de0a8c51f4a419386227251fc2a70d1215b251bc7bf0fda167c0fb4a339aa628ae12a831a81d303a42f58ba91a5527f6094899c93e308fc054823a93df0a7c153896e93b714cc7e349b9853e0a944a249a3858e35924ccc31f010126166a98347025a1d7418d44bd897612f46954965836e08f249ac07d0b2d233e6f4873091131eac70e4821807621723f2c2c90bb51f4e0db82408f5b19fc03682c705121d6c14f81b701691d0e03e87ab0e851e3e32287d71b691aa60db86a88e9f01fc66d4743888e21d2390c29f054e0a941b4870d80fe0a52363c03b02ba00aa2b2c07d0b2108be2e3861482c308bc63786b109be205c0b081d117522d620b0c22f008a1f2433986b10eda15943b88c4318f21fcc1b1816101fa047428a8067121e1acc0e5816318391ace7d580d28acb31bc63c848918c108be358877118861f2433985e9104a1b7460683ef16b2067c0f98161045e31fc27e856482c328bc358877118861f240b086c707de032c60686b318dd1b1e3e486b102c228bc3b5876d0ce631e43f983630f0a27545ac85ed104a1b1c6378489019a318460683fd0da61b3447a88f10c8217f44cf864310a617c428f84c11a2a11f2363cc790d8e04fc63984f90946158463f46c798f231842b28c7f00fa15a454a456598c231e42f885650b1d05863b88c430ce631e43638b5903b6058454a46c7988631e40e583ef02c630346a38187004a03cc359c5e9104a1b72358c7c903ee177c2f68c7f0d6608fc3e4867303ee17a42f685df18fe1acc5ac8c6f104231e43588c830d9a303406890988d672d641038a948d631f240fb85df18fe17b42d6859f023a08ec0e38843074e2a5461b814718e519ce2f281f70edd19463288a2b145a210c51746518ca2213c4238a4a8ca329144228a468c1f29244278a4c8c0b351c762404d83a2073c02645ff816a142405e45bf8cba14ec7a88e3d0931162631b86e08af3048425780628a271f5c21b84570fd2144a2bbc4ad0cf5144e3c689d5190e24e433987ba8a0300c442c445f8f1a1eec643830117ad110e16082dd0d0224d2209c49b09823fb426844118df21b3436382590c82194413c440d9aa60c62205c7cd0fa2184c43844078f0a1e343098cde880b19cc53343718a0e02da175c4611b123482170c4c10a3d0b5668485791e9909561b1837506ce1a0459742058a7e0ccc7964203808e36920fac033098d071632c87fd059235ba030c06d0d063db202ec05d00c203d2095c07f03c20b6c07840a3808e270a043c12914c101f60518b1b0c1e01f409581c5040607d4043849b09f2343448c8d97114a2584102421586d22472102c4df008a081410a843b0dde31b2102c067020203544f78205144d085632d84df0bb619fc4ed4087814604ac10181f509fe071403e860f16361bbc04381010e1a085462f825518c90856051812b09fe2c6c377860f00fa021c080870d038a085416a82e108d22ac2170c0a3025613fc0e28aa285ab028c09581c516361bbc3078087042a2a72043c0a316361bbc095820309fe0714302860f146628dc51f84691f8e12043e8803b19d2292c4fe87e70b72021a12ac46918e1083e2df87668407144c28080de83eb028c09584ff038a01f43078b1b0dde07d410185db02020dc42518fc7034e1f444fe83bb1495080e051807d03ea0b1c58d86ef0256080c203840d082a10440e2860f0faa083c3f482e0841f330c52587f5020201e46ba82950c6a18ec6e7835f0ef507d60518b1b0dde04ac101840d082a) (ReplayFast.packedGroup 6 0x1a040458305053e038c3df83bf03ee198c70186e301ee008c317863b0d0e147c2e484670fce128c0fc834d0ce607940148e10878f022c17c83050606038c13382bd0d120f1c3df87e90fda37b42e486e300d6148a1e3c0e304ce0af434487d5011604bc17c8301060a0c0c139826f19fe19441e384e70dae380c2718161189a0f9462187710f6a07dc03588db0b46119c29143c78d121b8c6378663019a1ac40f8408b825e0be418083050606038c2ef808b05520aac34487d5045e303451783c70dc631bc33180cd03ee1f240f843c79c0613cc064810118ce2d64048822d15f9022e09782f90602038c045813505661f541178c0d0586380a117c7bf1fcd04d617c8301060a0c0c0718267057a380c1618c09143213cc25b408b8d02090c09782f906020c0c14f87f3045e01b458382c311ba35246018a1911e6032c06383fd16560d941598101045a2b7453c808b026a21f2117c5df00fa0be418180f7078e01d407a8017044a02dc117822c878f099c15e812f05f20c041828303044a0f1c6048a19096f300434a8091181a0f0c56e43c780461a042ef807d025e0be4180830506060a7c071827304de3a041c581f70f721e2c29d85b10aaa31da1c5c07d0cc61b8c317834d1a8e03d400c8d7a869b01a4121804706160f9468e802f02520a42185c069048602ac05188bc825f0be4181829f01c610e421b82a905661a04034812f05860f4c1ef8d1d11ba3634185807d1c0603dc48981da861710dc09783d308720c04182830306160f0c120430b86160eac120430b8616315c4228c588617211c4278c5a85e717b42f480f6828f10dc21c87bf078607dc2f6823c825f10dc21c83010606051c3df83c3025e0bcc0fb412f886e051c1d6812f1096213c17c830b184a2fdc3b883d117c90c2e21b814707860eb43df812f10960aa4340829f056601a414488dd1b1a0be4181807d0b8a1f9c18583d5122612ca185c07d0f7e2fec50b8adb0ce602445f98bf517e2158c2828bee828f04bc4258845109e10dc21c82f904e609bc6138c2f00fa1ee43b88be907b60f4459c8bfd045a0e94541412f886e0aa4340829f056601a41448d6712a20be41828303143a04bc1858c2b028e211c0fb85df18450c2e14f87cd07861a940488ae0828f10dc1548681053e0acc03482891ace254448d830505f230ac3e88e531502062c259412f886e0be418280e304de09843e487c50f7e204c5fc8c2b07a21f445f3832706320d3409640e38cfe1bbc071812f053e0c0c18282f9028e10dc1c582a9056620941628ad300d21f1c3df86570512180446d8d6712a2246a0a3c12f05f20c0418280e30dde302416282a90faa320c3df87ed0b3e2092097c0e30dde04bc0a383c70bda17a418582c9022e03da185c30b060e0c2451d8b34861730245958c03061603dc0658a18878f051c09780e3104e1bbc1a488250b721f1c3df829d052e16f425b85610fa2174c18483c68ba712cc0ac81cf166915862b08c0c8b7b1bbc54987d50ac30c2461544b788960f2c5c283d9854a06da0a3c12f01c610c421c84370246174c1c58349104a051c3e387bf03460a7414b802f054a2b4c4d385f717150e2e21c8431104e16ac2f685df0bd2179411e80f70592082c42688470716281459c8b37166236643cd856107b10e2e16483db143e1dc426f8be2841703dc50d8b3301963062097c0e305fa0bec1058439086e16f410584370872038c17e82fb05fe04bc41387f90dde068c017838b069220942da87c70f8a1efc38682cd1a96009c4568993108e280425b8c5119320f541168b66932710e462d83d507a22dec624822d132632e44268cbe94031bbc3e888410c9e19043b684ef09be32aa4f6c439173e2f4c1ea8847164a08b45e448ad8982131464f87d10d3a21043278bd10eda1902386c6ef054a2b4c4d38bd30bef195c26287d111b50e2e17f82fd0582177c2f4851f0a42130424d89a7081e0b32105c0e305fa0bec17f812f0dde2ebc51682a5059a082c41285ed0bd22d540658c6c84171bbc5d782a7054a1f1c3e487bf1a96320c01287d11ff104be37785d3145a0e2c2fb81b7025e320c3e8820b06920f1a105c5ed0bbe2d541058c7a825f04bc3df8c7b104a082c2f68b548bef1f5464187bf0b9a1fb21c5c5d3175e2be438585f70692051c1c58c4a8bef17b42ef85e916aa08f40e88ec48ba710e421b84b50b7b051c179c5ed0bbe08f20a3c349104a1efc1e540e38ff21bbc071814705fa0bec17c82ff194229345ea8c85012612d405d414781c61fe437781470bee16f417980bb096a174c1648c2d0612303a2e9c821093a3a04649830918c516f63fc86ef060a0c046168c85058a10dc15442f385e61bbc3fc85f70c1e0b24162807f052a16f450a869d012a0a9c2e945bd8ff21bbc049809117aa2b64184868f0b7a2f3c21b8847075e2f6a307cb8d0126288a2fbc11706160b2461645d3949e288c50082c9075e1c32179c0e30ff21bbc60a8ca105920b14184830506161a3c03f8c69177628e464e8295086e211c0478ca7075e2c120a3c0e30ff21bbc03e814706120c1418582f30ba62eec64e8c1518d228e404782a707a6211c5828c53075e329a2e9c2f30dde1fe4071814706160c1403e867f098a128c7e3851b09b2174c7a989510cb63a822e9c7d10ff2024c15280950c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c109822f0faa0a9c5c5411b823602ea12bc20b011600a407182610ba61a2414b85f708fa28fc22583af04ae1a7434b86f91825095e12b8c0c8bef1a2414b8a4b0b961be454387d5054e39ac5c545d38416022c01480e30d020f6423e84c10b96157c3ea85bd971615863df87ec8abf068c0db8069005e3d921ecc261147e0f6223ec20b0116015c0148257170a0c1c18482350a3d095e071843704271be4543420b8116015c071827304e209bc1338eb505fa0bfc16986d30d0201b410584370426009412b81a3096a06ec152802f051223744708d97112e027c26084c50a3e147425f8d0b0bbe3d3a12bc213024e09c413380e304e609bc75a82d300da1a0412182fd005210fc152828911ba04b4021802f10f9084e105843704e2099c071827304de3ad434082d305f60bf401482130f2619a45838363054a12d405d83cb0f7e095a109c20b01c609c4133827304de3ad446e85fd04260a9425a805705fa00a405d82ff05c10ece76b81f685c313042688647006611dc23d849b0a6201f4290421391c2225c105827104ce038c139826f1d6a0b4c03682ff05f60bf4045805704260ecc2ef823d034612d401782e1013d0ece014847d11c2225c46e8d8d086e01b402b81f7076608dc0d184b5074e00bc04f8d530982131418b851d09460cbc055834687670ecc11b8437078236642af43b3886e0eca23ec4370f921efc1d9c3cb13da21145d083d5164d084e105843705fe0bec04580290bda084c0fb87c90f7e0f2c11689ed109e21145e642138bda082c21b827104ce038c139826f1d6a0b4c036868105f60bf401488130396359c4a888e11ac6354c10981fd068e12cc18d8317008a19143e883a9074e1a9c56b84c10176024406942138b4a067c0ca83cb078a1f9c193420b84e2099c071827304de3ad4169806d0d020bec17e80290fe6082c43c805314220a240658d49163e23cc2f681fd07fe066c1998d531efd082e07182fb05fa09c4133827304de3ad4045802905460a940db80bb09a2090403e85050a62127462e408b8052038c139827104de099c21c808b1d6a0bf417d82ff05a6082c10682a303a210e402b802903560f1c28f852109a2084c5a98a07042e298a109c02901c617b40fd81f30b72067c0ca81f707961f9c7408ef0841b074402981fb163d082e15281011421022e21c802901c609840458b85147e1be4186811f022e0a940e8868919de2cac2f581f2811710e402b80290fe6038c18383090116082c6f686e30c7619f434482a500d2283c144810111ba352407b80230bfa363447981cb093634242518cfb1efd082e0458309060e015c01480e3078e147c290820b09c6119c25185f31712286c080829a84170f1c2d485ed08ce082c2f984a281170c2422c830700ae00a43f980e303560f1c28f85210982134424d847d041a1c2c21f808b0bda179440b8a7d05e5083632380e314961a04121845907420ecc0198477044e240c18c831511e204b41978f4481170c1c1848459005206ac1e3808b087e1584106884304251586014830708b206ac3df83a3076a1f9c0fb855f8e120c62109ca2104262b92106c3c714362b7c1068a7e88fb0c241838057005211640d583c70a3e13447408520878f3f5c03e41ab89a606f405d408b943a308c10b8a8080af00a407186cb0dba022c02b830d0356292c1e3844b086217a426c87f31c0601b40e8804510ce3eb4441836311ee11f438b81f71aa511f621883ff065e3dfc18a83b3087d0f1e07181ab1496022c36e802904c21f5451f836517162e0c3df87ed0b4a0e0a0d5c02901c61b743658057061a10c404586d10bd2380c1e3844b0faa0a9c5c587bf045e1fa43f6806b0b4a17242e681aa878f07440808a05141e0a9407440578116038c36886dd00521fcc07e811f00ae0a6c1528067052e0d8c0918045087207443594057860e015c21c81228117038c04583c714ba292a1e3c08b060e00a41e382a50586015c21c8112878f00a40458307078e038c36886dd12dd0f1e21b82a700ad022e07186d10dae17a436e86cb005209bc133830d1c060b0c52582971a76019c3e48083011611f454387d5054e0f1c26288db0fd20c7c1968b9288fb07440808a0903e604bc34c8a028117038c5258067061a130404583c7150e0e8c0e8810103e6280c34b8a0c878f0d8c0718a4b08621f54153802f035a3c2c04f408b825e2a1c6e6808a825f074408081f31415022e3ea82a717a500a60718303060a022c097802914960acc16183651c060f1a209c7bf1b990f1e28f84130a4104be045812f05f20c04182830301c609cc13782671812272c6038a8f1086302c60687bf078e11f428f85c90fda0efc1e18bdd15ba052c602447d89ce19ac0fb876a878f1cdc32a87bb0fce128c2e485228053038c1e382a90586380c014830305f20f1c15482c305e61a040458305053e038c011849b0a3e1304271847d1bda133c37186471a1218bc2fe89550d4e1f447ff44e38b6a1a1c0fb86630dc511f6182808b06060c04097851f078e0aa4161802300520be4071827304de119c23e84a309c61b8c31b86630f72157c3e88cfe89c70f1c15482c300460c0c182808b0a3e119c25182f901ee0bcc340829f01c618ec34281f7069b0d346a381e501ea16ec01284b78aa239ea014c30305f20f1c15482c305e6) (ReplayFast.packedGroup 6 0xb0c1528dab031a04040e5844b0abe08f208bc4c11496134408b8867039607442258964822f00cc323806d0486227c44e85fd10fa352423d81270a6e19a2063c0e30052015c04880450116130437c8261086e1f5406382cf14961a2451f80670dc218dc331802f035a027c44788951b5223ac720812d0e75031e3ea843709821a041518365160e359c4728951072e371432381ad09a1024607186f9005209cc138826f04ce080475a82fb05f2024421b82a301490246045809104e2099c071827304de1be401482011d6a1a0417c82fb011a015c08b864709a20a940528b070872031c46e41178116024428280e30df200a410082f905f609c4133827304de3ad40468057022e029415284d105c200cc481890d04b6359c4bd879306c604dc33481350a6e06dc11e83c50396033408d413780da090c0938fcf025904d6071802900ae0744045808d0df209c4133827304de080475a82fb05f2045c05282a505c2240c6b380910a0a19a408d85f31521046e07180290116023437c827104ce09cc13782011d6a0bec17c8117014a0a9417085fd12aa1a0426089031ace015c33487d10d3e1e4c1b188f109a200cc03682430582089c4b98463106e3dfa08bc02901c61be404580910a0a245421c827104ce09cc13782011d6a1a0417c82fb011a015c06388dd0f262c1c1b182a509a20b8425a825b087e0f2c1e2897b0cd21f3418e85370e61031e282868104020b0426085fd05c20a942af82408123038c014805704e2099c139826f0df2080475a806d0d02090c17c82fb0582022c04684c10a42024426882a5005e02945838f67087210dc46e88e11ace157c44b8951013e031c35188450d4d031e0528645064e0f343e686a510722efc5ca80c70275024604585c300fa09c413380e304e609bc75a868105f20bec260802900ae191c019853108f6240c2fe825b1ace25544bd8793160e37141b182a5019a0f1425a8091036d033618e8e93064d0246066807c811b1be417e84f70401022e071802900ae1be4045830705fa0c0c08f812304023adc21c81d1041a13f41528689053203a424184c50415022e07186f9005209cc137808b011a148c09f806b09461e343dd8091022e3a5460d884f1979045e08b811b026a32241808bd8826b2f2c180883082370a7c34c8bcb1949045e65b8c810be6112a048c26f04e61eec3c687d1086e1fa422f8ca30d3232fa046c0e30116139c014805700fa023421b87d50122074430a84590b4a17140f98b58812310dc27c807d01c600a402b804509b21be4304811700ce0a9c08d80a505f604d434082c31b562e1c0488235159504d675b868905321b8424185bf0cc5046e03e802901c609cc137830105f204d434486e10cc61fdc3dc878b1911045e3ea843701c6292c34082c305460d945838d6711ca0e5c0d1811b06020be45f68e6b181902360458117011a06dc089408d81c600a402b823105861a04121844b09f201f402284d90df2019c1528b071b56063446e81d30bfa25e47a882570abe023443e82b3014a084c1f183db0daa1b6c5ea8a77176e2e6c46d88450d2604dc1a387030ae10ace01482f9026a0eac1f183d517fd095e0e582a50052095c17c813507c20f8c0488c1484af02941f18bbb01222b62118c2a9059e084a105cb6d16ce20e45a6411780fa038c04584e70052015c37c81d10c2a16942e385c503e6044c0808a09025e1a545064113856602ea045c0e30052015c37c827304e209bc133820105e6147475a82fb05f201f404580bb096a171c05282a3036e03360e88615031e1784531408b81c600a402b827104ce09cc13786f904023ad4340849b05f20bec15280a5160e10dc46e85fd1b1a365c6848d0b0cc6379431d873509660d1c3dd877a80af1be41698e03040100a6071805701160b0410580cd0052167c2d18ded03ee044c03e86f9121e1b8c14d8023022e19f43448e810715044e0148ded019a022c02b80e30df20bcc487811680530334105808b0582015c01480e302261a2469d807f0462095c21c82f3060e27bc106425781c6015c066823102460bca118c08b058200a407181130d120a5c3e48d3b00fe015c2ef81f70df23ed2089c0cd01160b0402b802901c60b0c12b811301ee1be4179823106190bce37c851e84af022c16180cd00ae038c1e386f9022e147a066c0cd0416022c160805701c61be417982c3054a01a4011834d0936095c26781a71a510d362d484e285e7038c06684390416022c16080290d120a5c69d807f1a3227bc22c820c84af082c23380e30df2095c04582c100ae1a0416182a50046045c25180f705e607dc33186e30c760d3212bc0cd0416022c16080570052038c2d585a30b6216d434287c910260f1c233829705860a9401184a30be6155429d8bc4819b082c04582c10052038c09180cd0d0a1f243df829704260a943ea836517410336105808b0582015c0148257075e0c3422587d5054e2ef450980cd01ee08ac52343af81c61be212bc08b058200a407185c90fda084a105c08b0582015c01480e314960b0c03a810d01ee03d417980171a8e1c2c05c84b5032a172c0ac81b707b208ac3ea85611765022e02b802901c6022c1058257075e104c13084d304261f5451f85bc8827038c01480570116082c12b83af04261f54153841317150ebe08d86f90246)) (q (ReplayFast.packedGroup 6 0x1eb451a41338f260a1c14f8de6822f024421b8117096a10c475281330f9a051c1b188fc828f02442188439086e12d408b82cf1d4a04cc4208147015a26244c588df1ad61e4c03a8e03015633b20a3c11d028301f41204133812210c421c8437096a045c0b08147023a16cc099836f064e1fdc0b8860303ee2b046208141163105c60488439023a12d47454147812210dc25a8439023a16cc08b8133059e10c41d680bb048201f4112878b015a3d6c3ae4133886e0c9c72f843908621fdc1e28319079204b409881330fba1d142dd86030a8608f40a385e718a9058634085b3023a0d8c3878e5f064e0f1418c83c9053e009409881330fba1d1447680b70b76191c01984c10c061a9c11e895b026e078a08bc091086e1f443228ea50d02090c38187871ee2030629b85331781024614e80910f0e1c0c3e886450182045c16082c3123e35dc03c868906c634ec14f831f02731cac7888d2c822f024432287f7022e0cbc199812d02c2072c0b88c1d0cba14e40be85dd002e04e20b8c29d0122030408b816107ce19143e887030f0e00a43d985330e5225d46b387931d4a1fa418f8c871f7230fa0b0c7f7053a02443c38703022e0cbc199816107fa0d8c14e809101821fdc3c387030c8a1f44199812d065e0c4c18e872b120a268411a897f11de25d432e8ee51d4a3a3414f839b034606a408e84030481058609686450fa223d447b897911be1cac18e8313063e1d7208bc29d01221c0c3fb816103a60ffc47a8933022d058604886450fa21c0c3c387f70276260c4c6890511f21ca4395831d025a156c29985370c6222fa09dc703022f19746ad40c185920b4a048c29d0fee0c0c72f80c101220b2437782fd05f2074c495812d133e35e46eb40c19cbe1fdc014832f06660b3c0b9812d07161f5422b831b061a322451b8c8681230244181829d0fee00a40568989131a260446f88f9133e3cdc0e581d103a60474096838b0cd23a943ea845710a617c411f40ad8fee2bb2048c07d053a00a405680c1039607440e9811d07160242060c0ad1cbe04ec7bc8303053a1fdc01482fd1e6e011447a88f712661d8c06084570a860e2a060c8df1d4a090c03680c10cd102b672f813b1ef20a743fb83af05fa3cdc02288f711be02b43ae8ea5064e0c64121806d018300cc09384c6815b0a7409d8e5f075e0bf43fb8f3711ee237c03e83030faa0d340568a3716b6322439c8c3901821fb473585ab0b72398c0fe812c818301f42cf85a50b9a07cc08e8240815b0c0c14e87f713aa322c5ac8c870182045c0b88161023a09040ba8669015a3a321a6c7d50fee311451b8c42827701f4181829d0fee00a41978333059e04b46fa838b1cbe1f5422b831b062e0ebc1b1831d05fa16cc1a681a9072a23946b3866907020c3409d8c88861b1ce40b08c8a86070a743fb80290f0a1e2c72f80450cba0c0c1978333059e1d540b9812d0716115c18e831b075e0bf42d983630faa37d403e834d03520e544728da906190d363ea811d048208fc0ca81b903be39ac2dd87c919150c0e3c58e5f00fa0a74014830307160d340e581d1075e0474048434d9cbe0a743fb82fd069a3cda1d7c07d0396074408e823e8717397c191833702e50d363c58785053a23d46cb804500fa0d341aac5390b210d3632e807d061b03ac24b4303853a01143fb81d30a860bf479b81291f3223d217ec7f705920be44b488f907fe3dfc199812c85e7126c2ca429d853a01d467087f706061e1c38187d10c8a197417e872905e614dc81a42d38fa21e1c3fb86ef05a60be217ec975120a3b944d082fd1a6a1bbc4284303853a0bcc72f83630fee00a4096831b06320cdc1938d1b0faa115c41386ef1916321439c868f0dfe322433b878b0b2d0bce1b182f300ea0ccc51a80470a8604a448c8d97118a25840b781cb07d62a2417c8e0285e71fdc0108d470cba28d42a18d3d1312400472f831b06320d54067429d80ea33843fb829d11ea23dc4798d8d1b2e237c49f82f305820be42d98e03083234d414f8d9304861a0414681ab1d120c0c51a8d46860701d454481cb1cbe428418185431a2d0c0e1938e5f03da04b40b9831902f20dbc73e42f98cb23742179c8f7127e23d46cb865d05f10a7667087f7061a0b0432e829d1a8e0ccc51a83fb1b2e072c4b082f301ed0a763fb8ce100ea0c3416082fd12a60c0c07a80f1053a380c0e582c507f6344c1998bdf0c8e40d2186c7f707f20ff419783330396351c49b4303853e01d467087f705820bf44a9829d002e351c385885d06663d0c26881b70c8e3b0c6c9429d8fee338403a82c105fa239c07a80f11c06072c14e82c507f618ec14a832f066605cc0ed8d19063a06a43ea839485fb1974488895f05f328d46a380f505e7136426a8e0285a73bb442842cf8666397c83242b383962e9212bcd5302e508d603e85f10fa21e3442942318a7a2dd2048c0910471084e4eb8982841b0c94127420b8a9e060a0c0c0231a6a01fc02e413b830207da09ac539018d04be2a780c68237005c0c141178bda0eca071c57f1b22059a063cd531df1024622b81b6811b354c1a3812d0635022e34082c320d100a601480e30df2015c04584c1011a024426c84e709e60114063811702360aa4167868919de08c40748297061a04bc0e881a70202280c1d183a10d2e2b1a08dc0670d02) (q (ReplayFast.packedGroup 6 0x136134804d004e380c104831f018208847498681058601b41b2904912e908260138e0305fa074c13487d5086e082402680910cc600a43088647093a0be217ec2690faa10dc104804d0122009c701804509b2198c01482fd04421844323849d11760be601985311c8e14e40638ed9011a0d1c3f98ac3061a095a110c221023a09a402680270122198c014831f01823a4c6a9897b0a26096c13b888d09a2064a110c269086e082402680271c0607442f9818f0352088446885fd11662234268803b0c22207c18f8150856f171430a42698412418c15b86450fa2013413480271c06074421c82090122127429788bb18ba323c6a9812d0ae90ade0138e03012209a40e8804d0412184432388bb096509a60268091004e380c02284d904d213042688647056e12cc0e988ba856f127432387d10a5e1e346df890304b636a44bd84e1092909a60db811d004e380c048804509b202ec60b81cb03a609a411b42b1868e095a134c39f0119082602680271c06011426c806b027e13f427884f9094a082413481b70176305c0e5823884d313f4278813f0076013403584f9094a082467384fb004e380c02284e709b207442f981f3182e2ddc5b28699164508263e88029086e1fa40c985f308b631fa0c9c03b032610dc3c68029063e08245d880bb00f20adc134824508ae1eec61a42098fa2068c1cd80c111d225e4749404d94ea01f40138e03012200a4026811d0a0610e40e882090faa0be422d854f03f62d4c5ac8b5510921fa43cd8b568413009c752804d01fa13640138e03023a074448f80d9113a352444f8d8d012201143c98363011a0c0c29c8db2809b009c0488e03008a13641588623060614e42a781d302520134036886705fa354c44f889d1b1a21f46a4816f00661d7419784d102ba0c6a026c0271c060244181854f03a6151c02284e709b216cc344804d182e06ac104404d804e1a2403c809106060ac475d807d0b661f5402688c112ae0dac14f8e8d1a760e041bf86cf1f52134c291436b8c3e341c1a6c6a109820cee375852285630ac4181c07d0b1d0bf6151818c85f3009c3ea8437012200a416984570b261e6c3f480c118e50b4e3d38638856302440138e03008a136429c854f0932074c48c88a5118a219c752804d8122009c70185390a9e354c0e9807d008a139c2d98663005236cc094816f065e2eac11f823908ae06e40d887a71f5200b6409877a804f196c01682c91ba225846cb8091004e011426f8d0d0932126c29c8611093a2b42016c65b004e1fe4026802d09b201ac26a861112c2191c2fe8a9a805b0134158802d1a8e01d4670865b01ea0b046e889610bfa0b8444685d8809b0ac40168d4700ea338432d8027012201f43cd854f0b2601ac28f80f505c20b040268902853b1e6c14e42b1805a196c048802700521a3c37f87990cee18440b0864712c217f454d9088805b196c0488027005200b434786ff0f3219dc30881610046258426c8d971a6212347e0429d8cc2192c2bb402d80ea338432d80270dde1fe404881f70046126c11a895512c2374416082c5147603d400b80210676009c7bc8647005908d62fe8d9705c23e8c103c07d0a3d07de26c806b09aa18444b0864700de365c03e879b03c73f046984175831600cc094853106d6059a016cec31ff1009e32d81e312ce358c103802709be036a013c1f7004e078c4af89530ea613044738961116605d421b86450fa2024429a80bb005a068c18f80c102aa0e546a98129153d081e0fb802703c6257c4a984370ff21f443a984c112d223e447381750c8a024467085350176354c00d80390346156c18f838517220e520fbc0270cfe078c4af89531ea60a8c03c87530982239c0ba84370fa20b04164829519c20d8c05d81a31009078e0ba8027086e19143e886ef0ff2196c6e8816109aa0b0416482c509361364670807501ea0a5400b870b06c63b0c42e81a312aa256c4ab84c109a217f447789a508e60e54391885082eb196c01384370dde1fe43e88645053e2f7c4ab89a510a21e344a889550bfa24ac0b0817189361b0c25140278cfe196c013829f1a263d4c162841c809b24ac6e840278cb605c4013804d1ba20b0416482c500ea2512026c95f12a61d4c26084df1f5d009e32d81710ff213544b3895f1ac6254c06d87530982217405c80bb008a00940138869009a06da0b8c65b02e20b14121802d007614dc08b84c1003619143e886ef0cfe1fe40488dd112c2257c4b4892b1166334c6a4895311f2267c6a98f53053e051c42888551efe1c740ba8ce10176068c0db820702a105d60e9898482e305d4481892b02e2196c6e8417580761b0c24d865b1a2600b401d8537022e130400d8091005205844b088b31aa63464158808d063609446fc80bb05de33820b8c2c1056105863fc8dd109aa0b242324147887212d477941178c8a1d2c3a940918fee02442188439086e12d408e81170cb2209c33f86ef028e05c401d81610c8e14dc3c387030fa21ca44ba80e7017e34644e741718cfe047435482c5199e378c09941618cfe006c01d86471ff20b14667895f1a92254c1438327053e27946c04147822e1964048843707a60f4417c896112663c7c0a3801b0e1e3fe20a3c1170cb202441e883d305f225844998f1f12be35246cb83630872047421b86a91cbe0c9c18c8025025a) (ReplayFast.packedGroup 6 0xa448f806d03a6051c0c580cd1b0e22820a3c0450252046401981f510fa25cc460889f120605bc06e84890d85046603e84d1094622fc28d81191b1105060488d5300e20074026802702820a7c0ac84d102ba029c0a38045123e01b43c988dd11c235244bc8d6311e6052418b831b063a0c9c1ce83a701823a4c1d78f2b017505660a0829f0122354c038801d009a009c33180290c8e00cc0c98021024e006c012812d0262065c6f38ce100462a240db80b90396056428388170bce22ec6c582f50cf212bc44041938c8e050414f80911aa601c400e804d004e00a40c980230372240c12d8dc712f609a429880cd062e0cbc849834684d301c467081ab009a008c03a80911aa6009c2d98029095a12bc67b836d06de3ea41698207062e130c1928278840f01c40148091095e12b467b8347079e0c3c01c8e2d036e17fa0dcc49b19c200cc6a986c308f211dc193853109820c5c25684af10ba06c601c83ce832700cc3238793032e237409485fd12f212cc1a3888d01821a6c2a787310f0a3b620a0c071003a1a0402680270122050432381b90362081c48f87931ace35244a888f30d4e064c2608146840f0244013804d003a01c40a081b10372191c340802919c201d4011849b0336106407a805d002e351c08784ad19ee379c25a81b703320e845d941b18372354c0d880b0837300cc3408021024e00940cb8ce1004603d424d819b083106c601986470d020cbc1a38129032e338403a80230936066c20c805d212612b447f419b8066191c46e8d670bfa254423c84770d4214c426086eb040d065e121804500da0a443c941418122354c038801d009a009c268815d014e247c3c988dd1a9236344798193086210e425a8147023a02c41978347025222840c581408327354c0a48317063602c41ce83a917650526197834703a60fda058c317074a0c6a053c03b09a2354c67080750046217405b84a7094a23fc5d14071803a01340138091086e1f541b282a31aa601c403b820919c201d4011841901ea03dc00b80211a8e072c05384d10946353c489873b11ce22f2053c023093601d467082a30faa1a043238fed1176130403e8d4f0a3e1cec3758ea880ef0a8c1b2868111ba359c2fe88e512a20e4c1cb81490296068c0d4811d00ee191c23c86a10d4e126c783407789a205745d88e6300ee0e0a038c2a30d02198c34288131bca1ba437582c1050e359c472895107261a8418f864711b50076038807d004e1a2402680910cc600a40c98197002e006c00e8039006a06c4384879b1272192c0cd80a70162147c1e789090ef60c8c208419b804e1a240c9819703620244331801d0e1224e432580350072006c3ea843700e200a40cd873d1211066e34480791a7600d4331801d0e1224e477e8e8d0f3601f40cd81810d9a0d6c67f41b1807600e400e87d5086e0244013866300521fa40608d210caa09dc22b8c728337198c3848181061e1dea0cbc1930faa10dc038807d009a009c0cb8645063e03040cd81a3036206e414f80b30736146c47482218936128c2fe86c2837301e474680b906c61304268839500663f2c47441b1832e03040c987e90faa10dc014811d08b631ca0cdc193032e1fa43ea843700f200a40cd829f033e02dc08e845b03522bf20cfc0c1063e191426084d11dbe29aa0cbc0911aa601c403e80270d1201e402685b30cc600a4778879b033e0abc0cb81b1023a02dc26981b90dc614846f2829d05b212bc40b881317020f3c6f78316837301f42838596836301c401380911de21e6c0cf8197032610dc03e8079009a00a40e7845b0352290c57b8afb03f62124670802306e22be20cbc2af053e02440268071008e354c0c987d5086e01f401386890b66198c01481a3015202cc28d851f095a12bc1e7802d0efe1dec29c86cd1aee065c1b18fa9072e06e45a288e4833f0244038879b004e3bc40c987d5086e01f434480790b66198c0148e8d1a760dfc1c08d350336067c0dc8e6b1f520b4c38d84570d9a33fa0cfc1d3086e00a422d81fb1e01066e03c8027017a02d4269842d0239064e0138ea483031e6c7094071804e3a94013868900f201340488663005201c467082df1a6a07c479e8023030203d407b8d3b0dc6067c40b8507171e013c6a382af0dea02dc3218549021e05640c983cf04561e74191836080e31f540138091005201c40cd860904d214c40d8845706b60d7c1ab802d0fda384c3c68cb2836309a421b8221036109a603880270d120244268815d10022e3c268811d0c9a064c32741b180e2066c3018609023a1f5421b804d012214c46398a2918d639ac065808d03fa2d420cdc071023a06c40cd8240844314c43ea85b90b4a1fb4639419b80f201c40d88bb1023a009c02680910052115c1ad835f06ae09d413b82390442066c0cf8312844309a401685b3044216ec26984b10a3509a640b85e70ef908862d3871303fa154468f41b180e2009c2d98091005206e40d8822108ae0d6c1af8357005a09a42dd87131a3e14a418b42698cc6205c6a9877a805b198c388802c84431f5421b822118fe2a542b78c72844301c40d881b9004e024473587ed1d1a16ac04681fd13e101c63ea8437005207442f9845b0352088463f8af716a617340384221835200a422d82211486388c2f082b68443387c2e385ad0c29082634082a3160d)))) (q (q (ReplayFast.packedGroup 6 0x41c2031c7f90592137c03186eb0d82257c6a4808d06c61d9c1c0406389be16ac2da84ef0ff21bbc656834901190136013804d0b6a168c2d5801d005213142338063059213bc26f86ef1822325417782650dfd018e331881300c6127409740639026198c00e80451a12240c6d48135092d013600e80270cae196c40980c70cb6204c342861f0cae1c4429c854f093a3d4448185fd1b5225547048de50dd6246c74287cd0faa370a013c5ab003a009c0fe81d3011e195c02680a50fe61fe4342806305820b0c6d784c5021e01c2031c0270b5607f4047804d014a1fe431181d3003a019c02280630d0a1fcc30f86570b6a168c6f284c508ce1bac5b0848b16ba3a14773882f16c902960e985b50b46007432d88130149018e26c8062814b13142338b6c811f009c0e985ab03fa007403380450b6a023c00e804d004e074c2d581fd00ce011440980a502b213640b285390932244448c88c5070204a4051816f138a0fa44da4165804e16ac0fe81d3009a0294038c66310261c446c5801d00ce074c0ac813f0d0a16d42d184c508ce26f45ae8b6d0c821274202871b0fa219545b582490fd201c20acc813003a00c42da85a3098a119c4dd8b6116da043c5b18489028f34244b98902821f392403e8b65105e20cc5b58b690f861dcc5a383e9167d029640986850cc6011400e8029021e0b9c12f82a5014905064f18866814b16d42d182b9098a119c590404d804e074c2d581fd003a019c02287110052118402682430586029433186851026043c173864104ca097c13182510c86193c01682b90d020a943e887bb1652236403e88371645043e00e86e909b20a940c640a5858616d42d584ef05da161a026c02703a616ac0fe801d00ce01142da804d011f13bc26f82c9137e018e52080dc809b01341b9868b08c2009c0e985ab03fa1c44331881312721934327810f052e352c05282c105b2007c012801916520504031831b1026074c0a0807d16f2023c3b9884d16fd018e25188130cc60114388801d005235746c58359065e0bac393812100c505062d885ab0aae08c2087c6630e22118449c864f0c9a1a2c026837310261f2c01381d30b5607f42d883bf07860ee408781410aae14f43c6879116e50506251807d1e4d043e40986630b56009c0fe87111b16392403e8cd5047502961b9868b0e22352c012831b00e31c440e9837310261a2c3e582971a96009403882c1011e0f5c41a883b16962d241ac87bb00f9023e388868b06e6204c3e5857503a6011400e89b700ce0c6405183c1113a2b1404780d280e32c741eb857501490136230802703a616ac0fe8711003a00a402687f90cc624e4329864f054e1f5415f87e9164d0136013801d03a616ac0fe8067008a168c0d681c7135e2b240518813113a137c6e540278e22009c26c8e0300e2196c3fc801d0052024437f84d50d1619bc338895f0c82254c026846080e3009c701865b008e1fe426c801d00e2024433f84d50d1601fc4b0895f1b2e254c24c804d0a7a394c7a9829f082d033667e8de319e101c670187f909b200743df80710b6a168c26284670dde3282038c7c10f861f3432d80470ff2024433f86ef09aa01fc4b0895f1a96365c4a9829f09323d4c352853d0982143a013c023093616c42d185ab003a00a401384a3094e155c29e80cd00e2062c0d681c714b501c60488070819b1c443318685102635743748d8b06b20b8c1754091803a196c56940718b6a16c42d185ab00fe0dcc83b81f10582196c6e88d831f450176011849b1a1217f44aa804d0cc60172013c0230936007468485fd12aa009c026805d8d0a204c79e8de50dd6246a026c647098a19fc37780e112361a8c1b9868b00fe1ae2013c647003a18d432b86630ff2038484b401d80e200741218091004e0d8c0a087d1096604a4026804500da1e4c0e988dd11c2363453089131ef10136038802706c605043e88327012212cc3e68d53009a338403a8023014e126c3238033023211e4486888b1bf2033416080f500ba043c010870b095a23fc18b40cd8122013403880a70046126c3238033004e0d8c0a087cd0fa20c9c08c84791206359c6e3807519c212cc0948d53003a1a04066828d050e006c80c8009053e0c5c6ab81cb040e062c0b241198a620602066c0330c8e1a0423c8903121a359c4458df90265009e0488d5300e20074340804d004e02340a38021004a064c323803302b206e46708023151203d424d81cb05c611e408c890304b6062c29e8dc712f605a4066832f062906e60c98045026d05660a381930122354c03880c10a620c9c0ac8314832713440ae411980e202446a98159062a0c9c0608645064a0c84026808d008e051c00e8681004e00a408c8137004612b42578278826f00cc0948243123e01b409b8a6103ea21f448688e1116a227c23d8b071bf23fac7564159812201340468047028e04a4038801d0d02090c0138029065e0d1419c81190066056448f806d14c207d443e88e11182227c5838e5b1fd60a7c42d4159828e0c440488339068a04c4012801b00420234038804d004e00a46708023151212b425788ff04f202e46f3824f0a0e06dc76e82f4828f024404681291aa601c4026802906320c6c18e8327065e0d140a38023014e126c2fc818b095a12bc67b414780e20c9c060832102520074121804d004e) (q (ReplayFast.packedGroup 6 0x740f89037023507c64a8892b056d046e0b286ef0cfe1a8c35287d50235060626084c50a1d059602680271cbe0074014829f054e0c9c7fc8315004a04b419789b91a960b04128862f05de196c6e889611b1a365c0558a350f361cca0b0c65b0bad04f612f84a30bfa1314770411b804e397c0268327062a3fe4096801b0ff2186c3238181204e00a424d84a5094e38a41e7405b8c2e0074472811b11d10136377867f0ff2009c00e83631a3210dc0d682a70faa0e5c47288eb11de36a449589571352038435288550c2e191c26081611ba2143c24d806b059217cc1314027803a1914013862100b60d8c0268ad31a320c7c1538d2d1dc60382026c05b06c6009c38187010c4a1f44322801d005e198c0b2812d068e095c725804d1e9a346405883a707520e7446e8d67054a2e6456b8bb312f225441ed81a70d422c9c425873103b604f40cb404d8fa200740148437054e1fa4052804d1766093415f416580b60d8c01386290c4a00740178129008e059468c831f054e34b448588e511d214cc43b85fd0383097c033863e80b7009c38186290c42189400e802f011a04a402d8ad3008e059600e82a500d221f443b88dd12060a245838d1d0c7e0f94185825e80b7009c381808d025218a438086210fa2191400e802f0052016c0f88067008a074c293887d10ee244445e889d12aa240c1498461027604bc326891303e201140338689011a01f409c82a701f227bc00f802500320b0467b8f590af104e631286a11a0a1bac26085190a46136407e80d480b700740b2807f008e016c0a5895112aa046e6d4892b0bfa058424d8fa304bd016e00e82a713720b046e8896112be21f44a980890ea5009e3e88645003a00a4013849b00b6046c09c84a3094a0a344ba897b120a36a44958dc7134204ec0e081f10ff219fc377865b0dfe094c42886bd07a627320e0c2430d02400c455808c829719fc7a9413b89461cd4685808c827314dc6ef86c282371f44322802f0f1a1e1c12f84a3095e12b46a989030bfa14dc2628955022e3c5c18e831f06320c5401283cf01f2341c3538ee50cfa0ab46a540f9853e0a943448d4a80b7009c3e8801d06c6016c21b81ad054e03e41cb878d11d217f412f405b89363d3416a88dd094625e4146402780b604a40138363003a00bc08d80f91e9a3464470824300d2011c00a411b82520d8c00e802f008e046c7a68d1911c2090c034801482371e343e8801d086e06b41538397056a23aa02dc05b0f0a1e34134405b804e0d8c00e80f91e9a23744bc828d00fa016a07cc7d10c8a007418f813880b70d8c3e88645005e09d4394831f02963d3468c88e11ace01a434082a51e46225c4a8809709821a8407e833a804f016c4bd8989004e04b40468275063a0c4c197813a804f016c4bd828d131223043e88645005204a408d802701f21fe437781c105721e143d287710e521cac37f814b162e366466142b980b623044bd828d0252262408d86450fa203e401381c1065e164c023853902de196c0e981610046258426c8d971a6107066a9807d06360c5400d831d0e561cbc3c285370b2a12042a584cf099237ba07cc0471aa601f431f81c1065e0c5418e80f90e5507060e9807d105605ba08dc7f70f0e0ccc2a1876280b70ae408d812905b2016c31f83330cba26744618f1e80b701f415c895711061f44322801d005e354c023900303e21a2403381d300b63ff418d8627004a270469584d9058235fc07e8a4880b7074c00e80670572096c14982e306220d1419c8663008e01f42308957110600bc01490031ffa1a2431382eb006e016c00f80830af210e40e0845d136d016e00e80670fa2191401589c100b613646bf42e38cc6011c6a98883003a00a418c83150042006c0128339068a400c0f8868905d634ac171857885b3046c00e802f051a25d44be8dc71302143410280811aa60c744c38314823704b404687d10f0e191416c872b12ea260409d832f063618c43fb801d04b60a4c32e875f0a72046c24242e7834e0542171c2c11ef50b660468787025a007412d8293057222543e88645005e0c7418c83130c7618c4197813b13062414394814b0cba0b4c2428d51098200640f88d4b00ce416a169c48108fe006c3188318857324fc15bc65b02c10ad600e825b04be0a8603e80f885271914017853700c50a3629988c684ef13043a942758fa21914397872b0a661e14134c78700fa4222132c53902d504e6153813884c73e8c09a425f8936253211dc07d047609040e58f2a8493011400a423189ee142401142079e321cb20fec4df01b906e616484df0ce9060632782ad065637720b4c07d05e634220b2c01d00ce0b2402285c11ba105660148439031e0ad2013c5b9004d04d603f8cec825f198c49c40ad8f1602b2087c03100c7131423d405d89be307c25e84ee809b0a9c3ea8bb3189a275415d8292805b351c333834b05ae0962013c027005a013402e8091011d017600e86630d0a380c02e88da809b00b4013801d009a018c04740a580523ee2031c01d00d20b143418347011a095c1b1836f063a0a341508d6711ca34b2026c6631026380c79e824300d2198c34288131c061ba46f2829b0c8a1f443408f6a805b009c388804d08c2018c33186850c82193432788130cc60d1c12b80c7005a0d743dd854e811f0e0404640718d02) (ReplayFast.packedGroup 6 0xcc323847884331c0c322865d19a5070632e8221003a00fc09689ab0f1203bc32282510a76070414686f7005e019c3818f5f0c76011414884970932136436f890f0fe636f44c48983110624147bd8d0f0e5a113c309831d0792068c10c42918e06244469e890513121cb43b2831d1ead0a3632c8d59131224fc134c4df038907060968221003a03bc4d586450a76070448e8ea50c7619647af41c1825a088400e80ef135619143c486810382098e1218703025a0c4c18e8f470e59070609689ab0a760cbc32e81c0840f081c3b042518c6e195c29d8f5e844300fc096833f06ce39844e390510e0614cc3c486450e5a18c44ba897d0a7636a44c0850d044214cc6858e6704a211140ee842b0fe619746de4251831e0b9a110c12d1cc214cc3c487030c8a0cfc4e3872d12f6096c446421989b2126c24485191bb61d7c26080fd1f922622073c0450c9214dc381812d09be258c66b80e70d060b1c789895f067e271c4ba86c50ea21cb2109ce5f064e1eac3a040ef8a62088201fc12d125e00fc07784d90046126c096801d040a14ec1099035005e1974110824704a205440a7831d0016125c4888d491e9a08647058e5e84a322bc4458d67125a3d342c18a730431091e0d181a7089e045473f42218a6635a210cc319064e14cc3228f5e842703bc26c803f0a7600741028023093600cc298864708f2240449285830f0a1e2473a4205831e091a01fc0ef09b2008c4a3801d048e128c24d82130d86240c6d486490e06197425684af00fa351c0968ee500fe3dcc33f80bf001a125c29c818312920d0c19b803f03da0c94392820481df03bc31f849b128e007410c84a3042619747b987030d861924719421981de18fc4a3801d0a76091c0c782210431091e227811503b6075210cc12d1cbe0c9c18c8219128e00743f086f71c062a9c5548aab02f229941238a8b073e1a5c538424787be0f8c53d8aad0db21b4c46d85311549088624d85330f12160c4918da91c69086672f904481df04b4077892e83cf1bec33d40ef8cb204b400e87fd01de1a0c16284eb12c2257c6cb89331a92079c10984eb12be1a0c12186591ae5084e3f0888883cf14ec6de84991cbe0c9c0048e1881df19fc0968ff90c8a1c0c3fe865901de14ec3c48dbd04263f7a01fc07f1a32351c0968e59063218dc31d863103ce34ac6a58247007e0b3425181ff0df63ba2077c67f025a3fe432287030ffa19646a380ef129205f429c832f1a821da4109c00d1fe503be03e867f00fe04b47fc87fd0cb207b40ed8205058203bc362802304422582102cd190ffa0a546958d130c761a2c0d3831910520ec41de8aff14be086458a41f180fa148a0f7c7030cba191c24e852f0f1214ec2478dd48383090c1098d4c82cb1a04784415983de077c00e8f7b0dee0b042f541478cc61a246b0801d1cdd04ee6868d3300c1046e29c853b0cc6201c063411986ca1e4c5da8dd4815b0cbc3b440a58e2e340a048c31f0a6e0552026c391072e0c743e687408053192429b8155115e222c43b897f0c521cba013c63f00461364275401d803a009c72f802912b623bc026812d00a602947fc4053854e0242026c02912aa17f44a88d671b8e0134013801d0252014c31f80e1015a19f434482a5160d03864ce863e815b007433188db1ea2016e03e907c80a700a44aa85fd12a2260402680271cbe007424d825f1a120814230864f00b604ba014c04d004e397c00e802f015a0384230864f025e33cc3fb80290252150c029863f0936128c3c58d3e80a7011c2a1833300ce267446088c5098e26342d74029809a009c070864f1cbe02b4230812f003a00bc014812d07163fe422b8437035a0a9c048805311ca23ac15f82471b5222547868d0b00ce3cc424140e1815a01340138e5f003a00bc26280e1025a3fe40d682a7012223a447585fd112a3d440e0809e81c300742628647009a00bc09480e1086e06b415387d50d4e189c08c863f1a36126c1cb8d8f1a1104660338043013e3e6c44940e1803a1314323804d015a1a240138e5f005e0c9c68c8f731ff20c540e98025065e03e469582c101c2189c31186290d461a9c41687cd107a21141ff88f50bfa24cc23d87610231038601281d30086019c094802f10ee270c48188bd113a34240b78489138102b6026801d048601a4340805b0c8e13146e280a5025202b431f82c300863f32056c02f0936051a052c027064e016c72f801d025a02b418c849b05a9016e00e82a5004e00a402d80ad0946129425380e1064e029421b82bb00a503861c5812d0c9e397c0b98319068e07fc74b803d049e1d2415d83ac815b04b400e82a50d0201a402680271cbe18fc1618b0711ba23846b38d491266358c47288f3008a3dec048832709661fdc832855b015a10c40c0855f0475024609681ad12e1016e00e82a50d0201a4121804d005e04a402d863f160e010c148405b825200740348243005e128c801853d008e062c460816b02ce21f41f78ec8809b02443778027003a00a402681f1093601ac02d895112aa36a46e385fd04be3424252813b0cb61bfc03f8fa307160564676405b83e2126c02680271cbe007408d818100b60c9c7fc8315025a0cbc0b0405b83e2007408d84c5094e12942608165009a009c0d680e112ee1f5421b8e5f00520c6c18c873b0652016c0ff41f1804e))) (q (ReplayFast.packedGroup 6 0xd943b388e312d200fc26f84ea80970c6c38b8828807f00d41b2876711c2358c46e8d97068e011432d84df06fa0acc24c4035825a00fc6a9808d068e12cc80b83631a32392c058805f0cb61a0c1628645009614cc01a878500b21e4c26f82f111ba238447189791ac625a4398837d0d7e1b140e5869707e6207202cc059007e1d3202cc0350f0a00fc259804b0a66017c80b801d011a346429c80590be2184c0c780990b02020c839892280b300d401f876f0a72017c32d9017003a02341a38257073a0ea41d38d1906c621c43758059008a137c4d18141013203f4848405980be00fc32d9017003a02341a38257073a0e9c6a9812d01623464041824719ea408402c83dd1599020e025803f202e007410280350f0a02341a38257074e354c09680b1206a338424e89e508e900d6025805f007e12cc3229017011a346416286830cb600741a38257073a0ea41d38d53025a02c4042808b0fe61dd404188750dd61bec35e9021006a258402882590bfa0bc454d9034810714e4299801d0c26063c04c8225043e020c05d40998cb6011426f81d10281022e341865b003a21bc436868f0c261bac02284df03a2228a042c03f202e0074046834704ae0e741d4836d1aa61df43bf87f31012199c330803510ea184c4ae8ecf183900d602f803f202e023468c82c50d06196c00e834704ae0e9c19283631aa604b437586fd0d7a408410e895f006a3524099404b807e405c00e808d068e095c1ce83a9064a354c096807d0a9e1e8443a877f0df61bf4333804b0439020e1238a588097012c4ae405f810600fc1a384c31a8e405c00e8d530cc6201c3bd879f018e15442a9808d04ae0e741d48325025a1bdc701863f00ae21c436f82f5043a181c31e868700be1282041c03f096619143319017003a201c063854f0a66354c1a3877b0f0a14e40468257073a0ea40968e4b1a320d8c3c988dd124e25e439886f7081621c40c785f10b0100fe01f8085120624ac04582690116007401f80851206359c3ae825b12f6243444c82210c8a1c0c0e0865d00fa011437b8ee51d4a019c01780830a6e131404e831d056e113c04c80fd1a4a068c0dd8acf1cd1026604d8099053e068c1e240838382128c0738337068608843818085120619743228ee51d4a022c00e803f1ace1d7403e80830fc6133c2e782d3050612041de829881cf088438180851206070432e86451dca3a94045801d0dee00fc6b3875d04b625ec486889900fa04b418d83130c620c7404e84a308fe133c041409d8c8a14dc262872f0e5a1f343c28875056e113a045c08504b625ec48182210c8a1c0c32e812d067e271c828863b1dca085404e8125011614dc7c0409da0a218ec11087030cba19147728215007e011419f8d670eba226c495867f09be33ac6f08447085640243f989b0810b088432287030382197401f808520a218c40ac867f01ce22fc04e82431e12061204ec221010a0cfc09689c702b200fc0e0905109be039c251818d0c620d9c1898321064a18ec04e8164831b1c0c13a8ccd19d5059625180df088e06340b2409da0a218c431d812d06ce0cfc18983bf013a352a0c6c6fb09ea1bf42418019006e15cc69541658946037c03e88710fe213bc264847e81cf414431d82210cba00fc14980e7042905660e0808520a20cfc110812d138e0d9c322807d024a14dc1498a6f04861a041318f5d044e1e143e684470dee21d2092c1c120a218c4096833f0442271c32287030cba128c45f808b04ea25d4772809d1e39022e01f90510c6e011431d8367067e088432287030cba111c4078d5f0dbe10ac6a884d9113a3782042c221038201f401f801d02ca0214060853700ce097c14680450dee020c3f184cf0b9e148c28c848108fe0b4c1de80fd09b200643178d4b01f20b0c3408daa810700fc0e0801d051a37c437b87db0a1600bc0b2807d0116113c2cb87af024a132404185bb01fa37aa092c12d0a46120423f8121024600f43188232811700746f886f7008a01f408081d10106146424084d9003200dc07c818d1c1e04942914083808a1304264808b0b761a24041408582ca007411087030382197403e803f051a1f6c02286f70522128c04284d90a32148426084d1099e132407e802f01161a2428580830b76153440685ef02b2077c44e88911991020e033801d19de020c14f8d2b01360b04447889b1ef6113c0d9823a810b0704251801d0dee00fc02287db02ca0884381865d00fa04b415c82b505820b0c48f868900ce27a414b8d2b003e021404182d501aa03f474f85231a4a139c26783bd0b761c6418c42d583960fd41f790071a810ae60e0803f008a197444f8d97093214e42518302856f040466442b58946007403e80d90a46134403388b720f6037206cc0fd01b2035c0e8806702390a4600e86f70c8a00cc14986c308f63a9448f849b098201b46a885190a46227426c8eee851b19fc01f82c90ffa007411081c10cba01f426f86c512ce257c6b180451d12004406e80d70396074407e844f047d059611086450e06197401f8d190eba090c0b24221838204b41938e61003a1eac10cc7e11c25070601f8221038234643ae824305861a0446e88e10bfa365c4998d630432397c193865d003a1f8483280450a76223424c864f1a16137c3a08e670dee1e147bd8763089e184c3f9887084a3) (q (ReplayFast.packedGroup 6 0x34a424d849d0fdd029600e803f014a046c1c5803500a20a9c022864f08c2397c0d6802f00ce007437b80c7127204bc679865f0cca035c06584c1013e223c44a8da911a6342c24c84d90a4203f406d8121024609e401e848481b707440c7881a81af00742f88613086a07440808e8f19a2088a065c04500ce02a407e8097111e36a4685849909b21462063c2a7003a0d941428f2301fa040426080b18c2602a6291806b0a3d029600e809d89461fba04dc07d1b2e25e424c808b88021caa041c65f0de61934774407780fa4132028c055006a0144041849b0946191c03b80591b3a1b0a03bc03500a2020c251813f00fa00fc00e86f70116147c08e8435023e12b425785b31cbe0e2c3d58df508aa21d443987cd0fb21f7c40685bb013601dc104409b825a0dfc18d8e8d055e07fa045c0510106128c32380330936015400e8035098211dc481825b1b5225ec02f80590a721eac6f9408380aa00d404d831f0e0603043eb8083098213440198f16810700fc02a809b0e06014432e8ebb006a01644ba8ee514961a2444d808b008a01f400e86f70a32020c26c87b11f89026e0288099803a1fba045c0511d7601f400e8055006a244448280590be9020e28c852309b2047406c81a9086a074422a82c1132203a40548ac480b30c7c38180c11aa9014602a803f003a016402886470cba011454d849d02363b6a02fc65d008a125a028c38b00aa00fc01a812d0076184432784a71a1612944888d490412292c400805104f22e0402ec2af049d016602a803f003a00d4096831f0e0603043eb86450f121cbc08c89751b52260432e80591002342c0208e67023612646de84d912d901660f7803480ab00fc00e80351aa60d1c12b8663100e0c746db877b0f0a1e8c3d0832d049a14cc3eb86450e6225d44bd8d6704b608244468461025d00fe02e805509be196c02283471aa60b2400e867f007e24444af84991a1a1b1429c849b0fe6362c3be862d01061e8201fc05f0006003c33f805d00aa0d1c12b831d007e02341bf808f003a2404458808b00b205540dc80c10fe61e5c3be85530a9e154444684cd0076207a045c67f007e017403c8055068e007401a81a303522ec4446854f0f421df484687f3093606e202fc67f007e017403c805509be00d46a98a9f008a0d1c164801d0116240402f81a303522ec408e8613111a153c3d08e310efa072c12087f308623eb2045c05d00aa137c32d8045068e354c164891112be227424c8d0d0d8a037429c849b0fe6072c6c58e310c5a020e24e8e6680bf017c33f805d00aa0d1c12b831d09be196c01a8d53153e0114164801d11ce016468681b91232365c452896101ba1afc1f186970729016648288b1068e095c18e80350936016406087d70c8a0544398857d2119016624d805880bf19fc02e8055068e095c18e84df0cb600d46a98a9f008a007402f80830936126429c808b11ce0e643eb805980b21842045c67f008a0b2400e895f113a1b1435f80db01ba1fcc37581d10efa184c3cb819f0a45017602a834704ae0c7426f865b007e02341bf808f006a354c54f80450592007403381ad0cfe0a9c02e805f0936020c24c85390116257c44e86c50d7e22dc06c80dd0fe6221c1f9877d0b421e5c0e387d709ae2bc2045c2a7035a00bc44888b111ce027c1cc84c10f9a1f5c3cb850f0c9e158c2b48e0081070b2448889191b2e239c45289610ffd017e26f82c91a1a06e4488891911ce22941c883e301b9017615380671a52007424d8059893a423202ac05f00aa0cbc3fe82c9006a016421a81d107fe23dc44184df116d016600e808b00b2026402e8059011601541a187fd003a00d404181c703ae0752041c2c9003a182c2e685cb10e2020c6078c33182a0e3430786fd1b622f82041c2ff05dd017602c808b006a026c02e81c70b3e168c414405d8b5a16e44144059811600d40d6805506861ff401f82c9003a114c177805900fa0174432808313ea2b7c5718a5301fe16641a9810281070074164803f0ffa022c02a834308a60bbc02c805d10ca01f4115808302f6164202ec035035a2b9c511822b1676032c60f85a1038e16b41bf805c810700d4096817f0bca020a045c0fd00ce0b2402284df01ae22944b481c4810720a42d185b9038d0156096805f00aa019c32c82c9008a137c0c1817d0a72072c6d6849880b3137c02c4055810600d402f8055007e0074096805105de232474382fb05fe022c04d809d0c161734438409d838e07241bf8b028137007404cc6130481022e0d68435020206fc4fc4083806a017c0d68055025a00fc05288290b3e16b42f685df0bd217940e3818700a20bbc74384df05f627ec080823c80bf020c3818035063e1f5c32280c10e5e017c4ba40838cfe1ff432c801d008a137c0dc81c5093625843088d970c8e218c24c807d0f563f0202fc92b04d101563fe82c9006a04b402f808303be012c02a858d1841021618d863b1ae9012e6dc804a80ab017c01a808303ae1ff4164801d17d62b9c198822d045608a46148c0f14462a1421980550b9a30cc4378c210fae15bc3d5405580aa0b2401a81c7021222a42e881910ade3082041c7fd059206a404185ad0b7206544148ae6810706a40f9859f0bda070c57340598cb2011429d805880bf196460e8539008a137c02cc4991b2e25840e2403f806a) (ReplayFast.packedGroup 6 0x3448889010d86126c29b864900be007401a831f120a42343818d54802700a4096892f001a00d400e87ab1cbe246447c8911120201f40148d47025a16442cb854f00d6097c3fe80752102036c6708435039603d41608f7e801b01f40148d47025a004c0068537014a076c4a4817d125e042400e84930f5603aa052c013001a14dc6fa8e5f00fa00a46a38035025a017c00e87ab0cfe16443f7854f0a9a126c03584af095a02943e687d90fbe11c403a80db03ca05e407940a5806a06a41c580330052351c0968e13014a0ca40258179022207fc06d80f7059a13144d340a5803a0292079c5bb0636132c25f83830d19036e03a8a88819700a46a3803501e6181467e807e814b21bc435830908a90036014812d001a24bc045c0290cb6351c09680cb01160d1c105408b806a039418f80da801b00a432d807d1a8e04b40ed89b3213205f405884a3125e0cbc00680230b2e1ff407287850e061d844c1867f1d11004e03e80291a8e04b402f808b0026076c4d9909902fa0cbc052810983b6007426c8135022a08fc07b845304f5029632d80b10002002c3fe81150472068c0aa88af12562604275876900fe189443f401380be004c05280e481d31304323847a81cb01ac04c40a58026022c02f865b0052351c0528ebd01b700d40149035037e118426c8435035201f46a3812d0ffa0334378803d01b60cdc0c1817d0a9a039402586ad06b62bba06dc43503520cb45758ae914aa085c22a830713ed0296009805f003a04fc8468013027e1924045805f0cb600a46a3812d0ffa1c0c05280db0f0a1cb44ba89811f1e1d7a06dc13f0c9200cc01a81a90052036c03e8108814b1c0c3248033006a06a403e8029065e02943c280e90213055400581038b2a14e405840e98c92036e445897f1aa902963818206802700d402f84350352022c32d80291a8e04b4011849b014a032c01986490d86240c48688f11116055400580130162125429c818312ba05fc19787fd0e06072c12986b707fd032e01484a300450296014802300be00743d5849b006a06a4045865b00fa00a425180330c8e11e4486888b02aa002c1aa80b08117017c01a812d063a0c7c731808b014902c624c8517092d029600e87ab1bea397c03e8029006a076c4a4854d022a08e46fe8e130fb21f7c1c185bb09ca04d2045c31d025a00d418f82b10ffa00743d58e630352022c2a68db91c260664585408b806a007418f87ab0ac901de2f48db880bf00a44a340558cb21afc36286eb0fea02c2029c07d06ba165a028c63300bd00fe24d849d03e100a601f8035025a014433f80531ace1d6c1ba8e51011a398c66e863b0e02397c32c87d70c8a01540198537017e2164009800d002201e40148d4b034606a420181dd023a08da02ac03f006a01440298d670eb6394472f87010c6218ec1ba8cdd025a398c0468da91a16399c033802f035a015406d84830032092c6a58d2b05960afa02ac03f006a01440298d670eb60dd4046892b09be33ac6d48d0b1ca2397c3188cdd0a66121412580770659014e01a890312ea014c3808e5f1aa6032c18f87d70c8a1cac3c2878900fa128c2cb405391ca00fc01a8e510546015405287d7007e014472882c71ec60d8c3b388e312d2239401a82a300aa029402989030cfe0cfc0748033020611e423d849b0d2a037c26c808a8207014401f80350a621d5a074c055007e3d8c1b180511ca21d9c4718969006a0a8c163806d0cfe0cfc26f808b0dd603a43f98e151015022e36086bf0fe6195c32c8db680a719fc30b869100a5015601f8f6306c60144728876711c625a401a82a3058e254433f86ef17be185c029c4df0d7d0146096803f067e00d402887d501160a8c02a88e512ea040c7b1831700a624841b1831d034606a41c981dd023a10c411b41038faa1c0472f8d53063e19143c3872a811700d41ba8a6f0d120b747288cdd052e397c12282bf04de0cb202acd67007e01b412a8f631cbe191402a4051807e00d440786f70116090c03682a30d0201440818f6301d2359c12a41038c6e18ec3808e5f1aa61b84322865d1e12110a074c8e5111e00fc19f8035025a3d8c18b836304aa0c7446e8d97014a1f343eb864f01d221c443686130f2e342c733802f1d1d03a6218844903520e42052c33f025a0c5c18e8f6306c600d44908393034606b40d48431023a07748234051806a00fc40786f701160a8c19f812d0c8e014403e805511ca240c4ba80cb01ae1e8405287aa81af337c43581a90f9a2482065c6471cbe354c052c29300b1022e34482dd0b12394202acd67007e0cfc096824300da1a0412a8a330a2222aa028c647006600fc01a811b0a6212744468e4712063bfc7db8d670546110a01fc035007e029402a865d0e06014406580e7008a007437b831f035a00bc03382a70fae191406b80e9094603fc44788931b5225e4045849681d3191401a87d7063e14cc08d8eb30e5d039e24d8045003a1bdc18f81ad005e019c38180e70a6601f415387d70c8a03a407fc09f012e130407e852281d31c0c32e849b111e224c44a8981013623ac244839907360f441eb876881cf00bc0d6831f0c8a019c06d801d0dee0a9c3eb872f01ae25ec29188951e09036e26082a70fae191404f8f0f0e5d032e01a80a5063e0144063c5370a010296052803500a206b4033801d054e))))) (q (q (q (ReplayFast.packedGroup 6 0x126c7e0411186c6029468c41098252192424e9093031622ec19785f903a618aa07dc07d0f4221aa079c5370c9203943988785051503ae32481cb00da090c0228537006607d443b88b512062a6c03e800b039a1114072904b02a903961a0862a81b701b4121804506fa227c019887c819b049c81c40cb80fa1f343e8880b1f0d02b603e849b0d4e1a841b584c108da11a43758e68814b01b4163820e811f365c4bc84990c421caa032c01d0fc20194444408d8926125432d887a80cb002c04682cf07da0192046c01d0fc21e5c70e408b8df60a7203bc919118a02ac0054065946a002a031c5431329017e0948d6b0a1a06740b5404d8016012e32d853d008e34c426f80b0807b00bc07e8115006f069c04b40358cb233ac6c28f148053193c00d802506ee03ec118806b0905004e701863f05ca206407b85150401003e1b18d1d06d100363f0861312d6113c3758af510dd002e01a8029009a003400590350a62127402f801d001e099c1378e81004613640098d53068e095c1968797004e196c01b80290016003c0269035001a004c3a6402d84e609c41378261059a15b2013c663100e1dea009ce810046136424e8531004d003e014800d001640d424e8531009a003c26c8013004f197429d802c8027009c014800b0026042c6a3807503b603c481a800f027e1364006849d00be0074298812d068e061c29c803d0dba1b6c6db8c91188e0fcc5af403d9aa60b0400e865b0d060ba422684910cce1e5c6cb877b12c239e2013c0290016004c0858d4700ea076c07882c1206a003c26c800d093a017c298804d025a34d432d8027068e061c01bc539005b191c72240278cb614ec3fe8e351c8a365c30c89610d89004e014800b206a003c09f800d093a14c40c78a98801f00a4006800b206a017c298803500464204741818f086a1154546400b806a06b400680130016003c0138533006a0c7c0268155111622cc4bf88e9006a0c7c00687d70c8a0e6439883630f120232013ce5f004e118432780630c8200a4009800b00d2394400e838b025a3c3401e803700ca00346a38035005a076c67681150c2601ac07882cd05ae0afc13c8d4b00961982031c013001601a472f8e51003a009c327838b005204b42308f0d007a00dc032800d1a8e00d431a802d03b633b408a806b01e20b3416b82790df61ea433d40278026002c0328009001e00d40d6800d009a14c4013864700c5009e006804d0052240c4868da91116053c0aa818f063a076c67682b11292136470186591f85004e1538034801700a4096892f006a06b40068029025a002c18e831f0562009c230864f0026099c01e824f05763c32009c029001a00d40d6800b063a0ac40138461063e04b4731801d1a8e004c03f86f1005a076c676861300d60454025c07f05be1ff40788077051e2f3c5db856b178500b60d6818f086a06fc5288a5706020afa013c6471a521bb44ff401380160c7401a831f1cbe05cc0968e6306c60ac400e81ad001a01340148ad5057a3c8c47088e30982131444b8969012e009c07e806b094a129c0ff86fd0a3e184c0c781bf14a1002e01a81ad001a01340148d47025a002c6a9834704ae2a7c02580130a660cb412587d710b20e6423088e50de2359c56a40138052004c27484e5006a002c6a98a9f068e023400e81ad001a0134096806b0f2e00b4047837f0116193c23f8d9f096e16ea045c49d1a5100b60d68f23098a022a009c00b003a00a401180130f2e126c01a8d53153e0d1c12b81ad001a01340968d29094a129c0458135005a063c21a81bf1702295c1808a50811706b456a8f231ace130447287b68027012c01a8d53153e0d1c12b81ad001a00a40968013065a11841258f0d15aa1f5c6b38e3880970d1c12b8035035a00340148d47025a0d6c0be81db031e10d40df8a5680273a0c196826b04da12c2005c65d001a00a40098e030a761ff401484d91c0600d4066807f035a00340268d470cfe012c0ed811501e20b04362896112ce17f46cb88b3112e223470480b1013e126c00584c113b60552025c67f035a063c21a808b0162002c0a688af116a22cc495889511d2012a045c67f1222365c44888e712c2012e04f839b0d2a1aea009c035035a00340148d47025a008c24d80130ffa34a423084a5094e14ec0458a3d00fe04d4378818f037e00f449e80cb01ea07b416682bf03fe012c56c408b8052008c24d8035035a003402688dd11c2365c459808b112e125c04f80970016130407e814d103e063c0ed90188117365c459849700160552009c029006a003429d8d1b002600a4011849b006a06b4006804d1a8e34a432780a50116244424b800b029a063c0ed8e910d020a02045cd491122022a052c8af116a359c44a808b95aa025c07e8a6c802706b43c485330e061f5c6ea8f11073100360268029006a0034009831f011618fc251853710b1022e00680290116380c840408b802600a481a8537006a0034026805f1a360c7c0d484350fae34ba026c029005e00cc81a4013805204b449780e5011600a4011849b006a00346c9801d0f56346c72f807d0dee128c019864719ca11dc481890d1ace23bc20c8013009a10d40ed859a811700a47f78034802718b431786e2801b00a46a3812d0cb6003469e89890026017c052808b03b626cc84c817d0ffa1c0c05640a58026) (ReplayFast.packedGroup 6 0x1bbc33f88110fe6196c08380410d7a08d44b0404180ca007408d80410042206400486ef09a613fc2658811102a0b0407b81e903c2105420f85bb0166018452240b3816631ec030c5f300c102ce00e843b043608447fa8c57162609f40598bc8820f1bbc083412d80ca007440c80df09361bbc40887f31f2a041e083840e8237002c032801d1032002426087f309b2196c26a895f12a61d4c0fb40bd8a4604fc28f407b835236ea030c7131eed010603a81408013019400e88190dde19fc3f9865b00821af44af8d4912a6002405e864700f60a7c030894e80f7019400e881900821bbc3f98009081e02f424e807d0936137c32d867f0d7a25846cb8045093214e465480bd00ca007440c80091022010437787f3081e126c06f84ef00f6137c32d867f0d7a257c4a989671ac62584459800b0ea60d0423684691f6202e405d801b0346271c6a140bd80ca007440c80091022010437787f3081e126c06f84ef00f616dc2d0865b0cfe1af44af8953007605dc308814b053e40e405c80bd03860472004c065003a206432d867f0fe61bbc02086bd12be254c4b08d9719c20024410829f029640d4025850e8013019400e88190cb619fc3f986ef00821af44af895312c2365c2fe8647111a01f408d814b17be1e6c7fa8ff7001202c429c8121027e1652090c07d19c202a400e80df024212b416886fe8237019400e88190cb619fc3f986ef00821af44b085fd111a338403a88b31b2e0a7c05c80bb002e006c096811b028303d42128a88825b153c35a411b827e13640d180331a6214e408c8df91b760a8c095411980fa14dc654404180ca007440c865b10221fcc160810700ea3384020829f104202e4019801701e203d40f5841f09b204a4023829509aa090c13f85c08083019400e88190fe620440838ce105821bbc33f8041023225440a58611206a143c0358047009614f407b8919118a24c208cc65b1b5224ac35d84d91f2a037c02584a280831fcc032801d1032204408382c10cb61bbc33f86470232046c351814b00ca007440c87f31022041c67080750582196c09084d9027e13544b085fd1b2e22cc446807d0f36010407881e303d501060198075002e01046a380b7092a11a46fc41218c8e338403a865b003a3e5406f80f500de12b400b807d10ba02a418286fe8237338403a865b0dde19fc00e895112aa24ac2fe86bb111a136403e80df01ea338c2568017207a1bfa08cc64700ca007440c8ce100ea1bbc33f87f317be25444aa892b0bfa1aec26c80df01ea03dc24d80210846107c36187090635041e160865b0dde19fc00e84df0bb60b1c26a87d500f225844af8d9712a6343424d80df09de12ec69d829f02961a94350846b0c2102360258e3d1ea1019640388031016046400581210e121e5c032808d0c9e01dc01781ad020601f42518e530a1e06042ca84850fbe132442b87771f52006c09641038252012c0c58911116240c203bc46100ca1c2403a8f7909a200ec363804b0316207c6a7891100ee22c4197811b02a102364058121100e19fc08c87970e12002c023865b10121fcc019864700de01f4045808d09b2008c24d84af020611dc23c8ce50dd61fac37e8e1320aa38141948b810c5e0f3c02785250c1a14e435e8d830161040e32d864700de011c4818da9016214e403e87970b210236403865b0016202c090864700de00cc33f811900ca1e5c02387f3011a126c24f810303020a9c0d685930a7234c44888919120222444a988c508f6028404f86a30d4e1d1c29682f7020e00443e788a70e0e35c2081c807024204643f9800b008e00cc32d864700de023424d807d0f2e040c403880b024204643f9800b008e00cc32d864700de023424d802309ca01f433f87970e12200c40489191b2e22944b08cf10d76056c2698def0b2a1ddc0968fa8811b01f4323867f0cb602344888d971202258468484770d76338426086eb0151048e091804a826b01f47344123922222c404041218016011c08c88070cb6200c404880b0fe604843d081230266126c36189031b5202c429c8564826714dc019865b0cfe191401184d91e7e14e469889111232365c48088a512c211ec14986bb0982056a091c80b100e196c00587f31012200c08c81210f4201f4251802309b2048c4578da903c5048e40381190fe6202c404880300160484251802309ca136433f8129008e196c6a98123024e0454831802f0e3e3cfc29c85470eee34c46cb89610d76390c2678def1c0e04b61bf831a824f04a40c48125034633a40d3807509a23bea092c14d02a200bc06041239aa6201c08c87f310162024401800b0242128c01184e509b2196c18e831f024a049c67881231a3213dc1694127808e25844af8d8d1a92396c716832f03263d3418a41259aa6201c08c84a30046139426c87a100fa002c32d88031012202c3f98115024625846cb81e28247128c33f8cf10d7634647218319099e37ba090c6450cfe04a4023865b0096062c29e806f122224646cb88b1118a258405581670e8e0cbc1f78613022a1b1435e84d90dd6147c26884c9099e00bc6f7869b01010466403880b0232002c08fc04b1b421cd208cc11f0232153a08fc7a100fa202c40387f30b2a126c33f81b88237008472541199016201c26f82c90cb61fcc08c8d9712c235ba08cc4df0f4201f432d8d0d1a62)) (q (ReplayFast.packedGroup 6 0xc541979092809b00d4308806f009a29ba037c00b006614c4021818b0252090c340806d1d7e0a8c04388af11c20dec0a983891a39013600580350c22191c03740358016010c29f818b025200bc0338035003a0ccc45088c1117a237c44a88b1120a03bc71d8153009a068c0d381ad063a1c0c3c4844f0eba343c1e440ef805e05dc07784c1028b06b4691404d801600bc02181291c76054c0d181a7035a0c743f088fa806b002c0188067005e010c29f818b025200d402687030f121914299809702020d9c18e8145065e05ac71d88bd034624144118728828b0c744e38315003618c4242404d8016062c026814502ee006c2608e61001600bc09481ad054e027c44788931ace22cc0a682551cc50136005802f0a7e062c02683670193002c0948e611cbe0c9c01283151e3a0cbc121816b1ffa2302026c00b0c9e00bc29f818b025206b4153814f1c7622bc45a832f1ace225472f8255013e0c6c260801b090500d6005802f008614fc0c581290cb2137c02687030f1219142998035012e111c080831d03a207840a780c9115e359c0c241d18016343c4ba8da900950406005812903a2054a064c00b0a6614fc0c58129029e38ec457832f1b8e26040b38dbd03961fcc7de4097801600bc09481ad1baa3a6c0a7404d809a0d9c04b8d110289025e00584df005e010c29f818b0252397c1938315065e05ac71d885f1182068c222893f079233ac3f0404d801600c432784df0cfe00bc29f818b025206b4153804d029a11fc242831d1cbe130400d831906c6063c1ba404d8016019c02188af116a07cc6e3889502ce032404b40318016019c021818b025214c401883331142230412d81f50c3a043a018c00b0a62019c01780430a7e062c094804d0c8e043c481890d1b8e2604018888b1c6e05ac0b3862306f6054c1ba832f039606b418e8315088a397c21587f31b790136005853100ce00bc021853f031604a412189f31d7e013445e88af12ea0c7471b816b06f60cbc0d181ad06ce111418a83c90e02397c3e687891cc900de0178067020200da0bfc6eb02fd07ce03388af116a24ac44a809f012e130407e810100a907c6033824883df0d4449d894319b219b43ca825d0881067e35086eb0dc21b8c3f984d9033d07b6043888480df196403741eb848601b464641e9805e010c0338129071e1a9c313887683cb008c26c8d31146a14f456841e38cba028c1a741e1834606b41b383c883bf17a466f41dd9b5228d20edc1cb085d075e32d804b1a621e8429c809a80cb019444f41d5865e10ba0e8c88b12fe1cb2095c1150255018e3f980090e06018a0e7c1290a6e00cc03d8091035a04720e4c65d0666150c3b28989131634f46b589fd1469071e6a588c91a55070e03e8e0c8383185c1b541bf8d56002a0a4c149068106ee6a9890880b3191402c41b99f1233820d9c6671fc1018e32e8062807b00f46704029804200a2048c0330121067e32e846e833b06b46a74199839e3cd20cac0430f05064641f886a831f0a94791418d8cb2340208cc5310231061e3f082128307110c172417f8fc21d0a0bec68b1b9105ee03a89c882f30ccc45c40fb801203ea041c4a9010505de29889da82e7002438d41698fca247a0b2c40307610566298881e828b14c43de41418cfe14aa09ecd531bed04b60048714824700246db411b80121dea08bc0090ef102ce0048a66813700243be408980121e02032c4df0cb6365c0258d0d1a6201f424d882a809b00bc2988031115e054a022c445048100c601888768013002c004804500d2090c02680a312bd0136032801d103202cc02684a301be136432d87f309a90136032801d103201140048047009627cc48840458166019400e881501121c24327804500fe01343468117013601f4251850f1ca6367c0fc84850b2a1fb47d483c100360da40f481a081370024032801d103202cc0448709022e00bc02282db0c9e026c1b4800b0096040c48c81a7118a078422280ab065e109a04dc02f0135045e032801d008a0b6c40c808901661fcc3c2879b0ede045c0f58d4700521ad208bc65b003a011c025853d123236a46cb88c51246258449884d509b2037c07b849b0b0a0452026c04501660224327870908c20024032801d102a19043b68116808b02240598065003a206432d88110fe6011426f84d512c2365c24a849b01be29a4026850e822f193c00e82db00fe051469d81f91a72091411787ed0b920afc81483050151026e0d6810300150226059800900ca007440c87f3001600bc0728123008e1f44322865b003a128c06f84d909aa25844af809b12a618a43a9814b0112270a059c00900ca007440c80b30a6e00c426281168167019400e88190166126c06f84d90012196c3f9811b003a19fc37784c50c8e13544af89530d46246c16d8720823702cc24e879b00ca007440c849b01be136432d80090fe6011426a89610bfa365c7e18168816702cc0048065003a2064046800a816702cc005410781ca17e2059c00900ca007440c865b008e02cc032801d103219fc032801d1032136406f84df0012041c16d801d0dde191c390813c820f019400e881909b2037c00486ef0c8e0a9409e40b3892a24444808d088083011c00540098012019400e881900c2010428484f701bd018627a850701bd010608d812d00ca007440c80df0936) (q (ReplayFast.packedGroup 6 0x3600580510e0600d40038129001a25d402c85430cba267445e88c51b3626340c68ea480a3001c00e80290fdd00de00581d300863fa201ac00b000e0074014807d02520034457801f0a86267438188c1118a072469e898d0f0a33e4101818d00c6039c012c6f7089e21ca00fc01d003100360058007066604a46e38e57001a038200cc7ab0302223c73a802f02890036005867f0592074c021892b1136071472a80d309b2232a003c00b008600a403e800d0e06001c00f801914de090c03685430cba1a046cd805f122222f42688e411c6e01ba00fc00b0052126c2a1805109450066005802f001a1c0c02181290cba0064322868103d50066005865d000e0034381864505ba00d478d8559004a006414f801f1f6e1f443c380370126189c242862d0c623b1c04381790fe63892049c00b0cba150c033802f0e0604a44b981f112ea262c3958765065e271a01bc00b0526131448185fd12aa07a200fc00b006a001c2ac82a9055a0a7c78d8019004a007c1b482dd0cba150c0068043005239044888d3d120222444828989052600dc04984450af2203c041833d085100d6003800d006a13042628f1d06ea009400c84830c62194c18c83850635024e32287d10f0e1214318898e810f002c322870311ba25540c18eff0fa21e1c7ce819e808b002c01781290af60a4a003c00b001a010c01486590a86137c24c8911123224044628e37008a021c0b88006810f19646cd8086808b002c2a186590086137c24c8919118a38dc4888901001a00a403380a3008a097c06f80070126178c372855c8127112403e89e7087a274a043c029042a18ec6898d2700fa04740db8445047a10fc210903e80f7002c03380430252024c04a80d502be0492022c00b00ce196438180430f0e33ac3fa896112ce257c4998d6312a640043b087530296058c04980d4800f037c26c800d0e0600a4022800680bf002c32481ec800f030418f86590e0600a403e86450cfe01644ba897d125614346758055000e02fa02ac00b0252055403d81a3023a2182022c067006306b4017831f00fa191433f87d7054e00c44bd82a10e5500c644a89571f2203fa006c00b008600a403e812900623de40198543001a015402f88d70a4e22f471b811d036e011202ac00b001a00a40188f790066010c0948eaf00aa29bc24d82431bb10156005800d0cba150c01480311ef2191c019804300fa04a453782430d023afc15181eb10fa149c4a8889f11ba24440c182890932390477f80d10faa04e2006c00b0cba150c01480311ef2191c019804300fa04a433f84df0932244448c8d97120235244a988c512c238dc675811d001a11243ad807906ea027c24d806b08ee130404380c90152015429386eb01861a845138387144903263d5844900fa27844ef89d103de166204fc00b0052150c32e804309be12644888d491b2e258448c88c51c6e00343ad837519d61eac03e80df013e01840ef8a68815f2e0418c409f8016037c26c8ceb0cfe19640188043005204a471b811d0892015472182c10d761fcc7df40978016010c4ec40878cfe0a7c34c8e6d052901be08e851a8063002c0218029025200bc0338181006200d41b3805f03e225cc0f188e11206097c03780870c9e121400c8f1b01f21a04710904e810f191c087406f801600a401780670062060401a805f12e6223c1b38543008603247308143004a03e404f405f84863c6c0128ff8806b002c033802f008606b41538035013e35147204031801619742a180290302019c02184df093227746cb803112c2003201ac00b00ce00bc0d682a7013e223c44c8d6712b6060c0f487d51dfd003633f865919d61eac0064031801619fc0148181005e04a40d682a7013e223c44c892b071e256c67586a70d461eac3e68dfe8053002c01487890e060724005803500521c0c0188ce100de126c24e863f0cba1344410864500be28d46898963122101be00580290f1200c429f8e1703ba248a01ac00b005e00a429987890e0600c429f818b0252011c32e8a350c8a025c4888d3d06ce22c46a881bf0ff600840954029801600c40c58129005235b46d08a348053002c018853f1cbe1cfc01a8047146a244448c8d49118a02ac498832f0052090c4f986110326134401d8ce100d60c6c42e854501ed00a600582db005205e201ac00b006214c4019849d0c8e11e40ee89028063002c021853f031604a401a849b00de00c419981d31142230469e8d0b0c8e05d2037c00b006a126c29f87891c2e248c4948da904b61b0c6854031801600d424d80430a7e062c094803102d6230412d8d3d1a1614c41284031865e397c7fd800b065e00c401a849b009a064c685831b02f224441b1868100da0a8c6a48d1c809b002c0c581290a6200cc323806f08f20dd448680af062900c60058035008614fc0c580670062342c0828911135a270a01ac00b009a00d43818789039100d60058035009a0ccc30886472125013600580430a7e062c094804d010e0cbc0b588c5131a19746a64087809a00d402f80870326399c318903e810f002c01a804d00be19141b385330f121c0c021818b025200cc080831d062a18ec75c86810cba07aa02fc00b0a6619143c487030a7e062c18f8059020225d44be80030066359c02f81931cce0cbc3188a2a809b002c01a86110c8e013472f832706ce) (ReplayFast.packedGroup 6 0xc000801d0032011c32d80210052128c01184d90062365c24c85391e7d00c60108019000600a4251802309b2196c18f81ad0fae19fc153800111d225841cc839b1dea0f5c3624029863e031a010c00b008e000403382c903a6137c03280dc8033000c18f802f035a00c2001c007000219fc153801d0f2e000c03e81810cb6008400c80350c8e027200cc00b008e25444aa8da90bfa0062010c00b008e019c16481d309be007c44d80dc8007001c0d68001003a1e5c6a9800b005e023432781028003001c0148021009a039432287d714de0a2c1518785007a013c000800300a900f600380090042198c096828b1aa612e40268029007a00ec2c587a10a96151c2408e670fd2133431783790f950156003800b0012198c096853905161e141a0864501ca04a40c585330e6225d46e38d6702ce060c12a81da809b00f4014894a807b002c00380210052191c019803d01ca1f5c53780f30516090c4ba878512e6013c036858b0c7d00f6003800b0066191c0108663051604b43c2879b0a72062c2988f02804300a4026807d0042338401e84d11ef222fc25188210a46194c7c28084807b002c003804d0042196c0238647007a039429b87d7068202141518055122202c429c841b0136052c3c288ce80ab001c010803d010a0a8c29b80e50066013403e80291162254c0a58054810b001c00483410e9e0b6c1ba813d02ca10a201ec00b000e00cc323804d0042196c0148ce1008e01f409487090f360d0408d809b0c5a18d429c816d01620a8c48889191162254c4628bdf126200f481881a303523d82029c0070e12046c04d86c90a721f3405889970d410086003804d005200842688f79117e0574322863106821d5c72640218016001c0268129005200cc037807900420d0425c8d5306ea0c5432d84df089a126c06f85a100a60cb41228d4b0c6a1a343458fa902590086003800b025200cc037804d008e00a4384879b0cb6137c1a083750236026c18a831b0a720c8c1948021003612640d989190af2231471b406f80da025a026c007001604a4014818b0682354c026807500c600ec268815d033a0c5c025831d122201bc458812480df00a44a580638016191c483404d800e002c0048d53068200a4021804d0a66039432287d700c613440ae84df06360d8c1ba8767014a090c151806d058e23740e68ed312f21bac203873080c7002c0038108809b001c6a9834100520134268815d0c220c6c24d8375054604ea026c0071aa60d0424e804c80bf012c727815080b3001c005811b022e0cbc132403580121a9c35187cd1d5500a6003800b025206b401782a7006a00a407286450fae0a2c3c28047009e01f42c5805104861a040348f6912e603f44a8834d1ba501460038d5306820dd464d8f1c809f002c299804f010100a60058007006a06b4384828b0f3600a445a825b1ea211843279003025d00a6005818b005e04a40a6831d005100d60058007054e00bc0d68129006a039432287d70682011c01880510122053425181890606037c49a8f390a7213643c2814b011e2552028c00b000e22bc45a8da904b6255c12f814b01be13640eb404f9d361cc201ac0070cfe00bc0d68709068200a418e80310f36046c36489350f9a126c23884a28063002c094818b0096393c0a64029800e0d04384813d062e0d8c1ba818f098213144bb40198162097c29c81e48013001c004400d853e0a941538558800f002c00c8007146a244419985430252011c48c88c502de072c480800d093639c400e802900fa12bc25184ad04be33840cc813f0d863b1422884531cbe008402780cf203900660058007003201d42a18047146a2464462893112223524480865d001a126c01484af094612b401a8ce1006604fc32390191d8a03dc23b8021009e0b4416d84c104861a046a880b90e02151405740198016001c51a891112020034014825e801b002c014800d00321c0c15081c88033002c0068007146a34f44c48029038500460db85d4801b002c003802309b21974014807d025218fc0238543146a244448c8d97122e23144b0800d1d7619fc675803500620044442803d02d61d6400c817f0d7500f6005818902ad0066005802900fa001c32e802309b218fc51a8d9712c200346708543008e2464462893119d619fc48b8ebb122200d43d58019054600c400888851cbe254c473832f0eb21aec36286eb1c860b0426083770d4e0c6c06b87cd081221d200ccce100ea0b6c0b6874f06ea006201ac905000e366c02c8ff48063002c0038a3512223524014802309b218fc6cb8961001a338412a8ceb00ea150c0238919118a24c409486110f5600cc293824305b605b43a7801981e20ddc31a862f055e0aac024808503ce0cf2006c00b000e150c0238a35123223144988d9712c224446d4863f0046136432e802900fa27cc0b6867f19d618bc31d800d002235cc3d58181030e002c01788b1112204a40d680a1206203f40c484490dcd0036005804713e60b6c390802f116222446a489010c7e01f40948527007a095400c874f0c520ddc18c829300620c740b283bd024e08f2003c03500160034033806d000e074c00e8043005204a42a1865d133a23046e38d3d119a126426c84df018a3a7c344811d1d72062440d400d801a00d6005849b000e074c19980430252150c0b78da10405)))) (q (q (ReplayFast.packedGroup 6 0x34094804300523a940cb8681026e386a014c00b00120004003800d02d2354c00b801d0f42074c094804309be00f460b8111113e0c6443380d9026224740be81ab0d1a3ea40444025800e00240058001003614dc0198d53002e003400e87a100fa009401386f7065e21cc72e844e804b002c0008007001a007c0b48017003a1e8403e81290086196c26f803d0cfe227c4b080d90d7e0134375815b0a9629a4290401f800e0004004801b002e003400e87a100fa0a4c2628903121a226c44c8019056e009200dc001000e005c006801d0f4239d2006c001000e007c0068193207100360058001000e005c00f84a3000603940948043005e032c81c801b00520144006828b1d7e12043c284c11ba500a60058001000e005c00f84a300061914065903900360d046a9802f01ca04a406f80290f0a1e84016872b0c5207c4240895904ed00b60058001000e005c00f84a3000619140658d53068240e400d80df00521e84377867f09be196c072804312ea25ec4be8da91136255c28684990ea601ec3504029800e005c04d811b0a9618b45348482803f007c0058007000200a400185370c9200cc00b80431d32085432d84df0c6a1a3471f849b01be13bc2a5812c8053002c00180170086019c010c001000e14dc0728033008a032c26286291e2d007e00080070016000c01980170252010c0758ebf01b625d407987d11f19000e00083270005005e00380010016010c0c58d53000a14cc08480170e6a047c46088bd11be220c458875d003e05a40c984d11d4a0c64340806d063a2c1c0dc8ea302a1007e00580070a7a005c39a88c11a7a22f408f804300ce028c8018623028e136424c40178002001c0058005021214f40c5812920720d041b380e5002e22f44588081005e064a00bc00b00020024021819502ce111471740058002001c1938003003a1e5c10c40038002001c80840018002001400b8003094618fa000c0070016354c0c58129000600040028d1b1b26198c00e863f174e126c20c80470a7a23746c6892700b21e1470b8796800b001c0058001002e000c00e80050f42128c6a98027065e007c4608129006d007e00580070012005c00284a300fa000400e80030dee074c021866311be220c1048689028e1b8426c82c101b20374291806709a100160058001000a082446e8d8d0e69001600480070002007400186f70cc61a240a386e109b20b04003800b0a7a00040e980170006198c0c58913000a22f446d88b11331005e003801f00fa000c00080171a36191c00e86f71c0618fc07d814719ca126c3e68da6803f001c00b849d0006000468d8d930c8e0074019853108f2240c6b38419174d005e003800b0002074c0218003003a04a401980170f42007c29b8d5303b2009c29c832f02de230445e825b11621b0c07486f7039e00fa00fc00b0012001c00f8017000200743d0807d0252074c02180030cc621ec0918539065e0ce40b788c111be34f44ab82090b661bdc0a38a4b01f621cc26c806b0f9a1f7c22a8499133604740e0829f1d19007e0058007002e000400e87a10252000c331802900ce007c0d682a70246159c6e38030802f002c00081d30c8e22ea001c0070006000400e802100fa1e840168075002e118401d84d102ba338445f84a31042148c31686310ca61934182811b005601241e74017800e002c016865b008e005c18f81290006000401986490a6e1f5c027849b0d861134481890d04b6136c26e8da91ace222c4bd80b101221cbc2a081af034a18a4382859d12e6014c039404f8016005c0008003005a008401986490a6e1f5c33f8ce10cb6011c094802309b238fc02685390162244448088b112a603a40488ea301590136003801d1e7d00b600580070002007401087a1008e005c0948003059200b401d84d10cfe128c26f803d113e255406c815b0f1d00b6005800700020b2400e80210f42011c03e80170252000c01986490a6e19fc3eb865b09be00f471f889f12aa258424d80d90d7e35fc375815b0b4203ec53485ab09ad00860058017063e000c0c58533004201d4016803b09a2067402f402d8016062c094849d0bf10086005811f0001005e00581290006000401080471ef2196c3238033009a013c24d802d0a7202c448889011a9211dc0298016805b002c00380010042013c257806b0936000c0948f79006601346708647003a022c33f879702e600b4162836505460a1c46e819b0bfa1f3482a8478805b001c044802d00b9013e010804e80a70a8c51e404f8132000200bc00b000e00040018ce100ea3de4323865b003a022c023807d0cfe1e5c26080bd0dd61bf4027806b095e017429c80b11222254c0298db5002e006c01c80f51eaa06ea029c0070f9a1a747098053068a2e0202ec00702e6026c0598667079e2e0401c805c809f002c00086eb0cb6011c33f802309b2013c29c84991232365c46289610d7e0fc435d805587ea05ba027c007000200743cb8592809b002c00480070002000c7bc86470cb6011c03e867f003a1e5c38482c909be01bc03c803d113e23d44b080d90d7e1bac43980a90862130446a849b0a4229a42a58e9d01360224333814906c6071a01ec00b000e137c00e8d8d1b2e34340eb849b00630cbc01b4021800e002c000800300c6047c03b40198016011c03382c903a607f2001c00b000e) (q (ReplayFast.packedGroup 5 0x340058007002601f40018011031233840a08047019a00cc323801701ca0304065810702a6126c45788b500460d046d4825b12ae13640eb80e9015a1bbc0074017800e003400580010c8e004c03e800300220624670865b008e0334384879b0032006c1688017093604fc25681210dfe13041708235120625546e38fd10d92016200bc00b00020034003801b0582006437786470066196c0018141008e008c26c86bf12c217f46cb80b1092a14e400b811908f5006e003800d0016000400480190dde004c3cd86470066000c670865b1fea090c0a0807d0036126c09f81210982018423b8235120625544b98fd10d461a7c0c8827f105e308a00dc0070026016a00bc019098211a400b4019800e000400480130f3601f44f54017800e003400580010066008c26c800319c2004c721800f0c8e196c02381350f361c2403e8011031205040668017115e25446fc81530d42044c18e87cd0dfe192c3a04017801a001c00580130f36196c0238da91f0602c2007c00d0002002c0018ce10cb63fd41218141053e02ec6fc88af125625cc13f86be8007001c0058001001200340098047019a00bc001904305ca0a6c121868100d20054470800f066a069c2b3863e8007003400080070012004c03e8003002e032c322801905820b6c03886eb0dde111c7c54019800e002c00680010012000c00b80e50032400c45a8367024e0cd200cc00d0109005e00380010012004c03e87090a1e394c327879b099e01840fc87e10fba1bbc73940038016003400980470006008403480848027003400380010016006400b803b00360b9429e804700ea062c066863f00262e9c26888ed0936072c2f9815901c5005e000800b000e062c066849d002d006e005800d0002002429e8047003201d40258ce11222246448088c5111a02ac498803b09a20cbc41080b707560edc2154019800e002c00680010012033401780470a7a006402580b120860b9414d861f0c4601a48018015118223840558931001e075200cc00100160034004853d008e244448c89f3118a0da416d80ab1262075200bc1070005004600680010021003600580070002002400b800d003a1e840e981290086354c00d84a3003222fc316862f02363ae419780371182220c433837d09b21b7a00cc009000e000400580170036128c6a9800d003a1e840e9807d0252010c033802f0032009c37b832f10e603ec01b844f077623040fd81a7135e131a00cc00b000e005c006801d0f4204a400c803d113d006e0058001003604a40218033003e00a418e802509361b0c4818da91d7e34347524029800e002c000801f003614dc32480331aa6) (ReplayFast.packedGroup 4 0x2494023853d00b21e1470b40138022001c33140118022004c25180050006002c004800f0002003400380130cb61e84023807d0022126c3618903095a12bc6d48dc70cfe02c429c809b065e396c227886f10e61f3437585070dfa3a140d8817a8027001c006800b0006003c000800900c6004424d80470a7a012c00b81611222246426c88c5014e244c4a08db313e60f9c1ed80128023000c00c865b002219fc00d82c520c6007600582430252011c017902c803700040078009000e00346a9802309ca1e840be85930006002c0068009000e003c00087a1008e01f429c80b1123223146d9844f022a1abc43787e31f510066006802309b2005e0058003001e000400480470a7a196c02589191b2e23144b08913015625046d983e707b633c4009c44f1a32313a008c00d0012003c000800b000e004432d87a1008e01f40098ce1002e1bac43980fb07460eec1dc83b5087e103200bc007000a003c006800b00060044099867f0252196c023802309b2005c29c80b11232365c462896107e2015435f4017800e003c0088f3e8027003c0028007001a0004324867f0526131448185fd1b52255405880350a720a7c152808900fe2e72008c00500161274297818b1531003e00e8003800e000c009858b001a18fc001c00f0006004c5e0400f8002))) (q (ReplayFast.packedGroup 3 0xec03a84611aa607642a3854b0fb6008c76584ed0b7637bc0da836d005603b40d040098002003400780070032004400980410016000c6a98027065e076429c8f730d02090c094802f003a400c03488c1002a05bc47083eb1e9500160028019001a003c00980110012001c0008d53004e0d1419c8e030c7e015c37b84ad095e0bd447f827900720832002c001001a004402080051ee6090c03480448033004c003800f0f41005e03e80138016005c023800b0026003c0048001000e004400681291c062e9c36f8f3d058219f412180a7005e01a414d902a802f001c00980050016062c094849d0d86354c48189011b8e) (q (ReplayFast.packedGroup 2 0x12ac47f80171cb6230469e849309b2121c00d80b50bf604342dd8def06da33da00dc00b0032000c020800f002200040038013000a002400a849b1aa60764013832f002e396c4608d3d0926136424387db036a06f47d44017801e003400080170012113c08587d2802b003c00380130022000400680050012) (ReplayFast.packedGroup 1 0x6400780410006002c0098011001a001c0008d530fb60764013854b0a8e0cbc0028083001201d401d80150936)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h25 h35 h40 h54 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u54 Z2734 54)
  have u89 := (R Z5879 u25 25)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z4767,Z778,Z778⟩,⟨Z1579,Z5455,Z1579,Z1579⟩,(R u104 Z2469 104)⟩,⟨⟨(R u65 Z233 65),Z3323,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1037,(R Z4962 u76 76),Z1037,Z1037⟩,⟨(R Z1760 u106 106),Z5747,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u54 (R u49 Z2688 49) 54)⟩,⟨⟨Z355,Z3620,Z355,Z355⟩,⟨(R u84 Z1219 84),Z5155,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u104 Z2065 104),Z2893⟩,⟨⟨(R Z561 u76 76),Z3850,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u89 Z1491 89),Z5314,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2265,Z3050⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3259,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z4811,Z800,Z800⟩,⟨Z1596,(R Z5493 u106 106),Z1596,Z1596⟩,(R u49 Z2496 49)⟩,⟨⟨Z273,Z3386,Z273,Z273⟩,⟨Z1084,(R Z5023 u76 76),Z1084,Z1084⟩,⟨(R Z1844 u40 40),Z5813,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u54 Z2756 54)⟩,⟨⟨(R u104 Z397 104),Z3716,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u89 Z1315 89),Z5199,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u104 Z2081 104),Z2958⟩,⟨⟨Z665,Z3888,Z665,Z665⟩,⟨Z1529,Z5361,Z1529,Z1529⟩,(R u109 Z2315 109),Z3084⟩⟩,⟨⟨⟨Z88,Z3277,Z88,Z88⟩,⟨(R Z829 u76 76),Z4891,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1631,Z5586,Z1631,Z1631⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z300,Z3427,Z300,Z300⟩,⟨Z1129,(R Z5056 u76 76),Z1129,Z1129⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,Z2811⟩,⟨⟨(R u10 Z471 10),Z3763,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1380 89),Z5241,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R u35 Z2204 35),Z2994⟩,⟨⟨(R Z719 u74 74),(R Z4228 u106 106),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1545,(R Z5401 u106 106),Z1545,Z1545⟩,(R u45 Z2332 45),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3295,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),(R Z4922 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5715,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2603 113)⟩,⟨⟨Z331,Z3524,Z331,Z331⟩,⟨Z1172,Z5098,Z1172,Z1172⟩,(R Z2001 u40 40),Z2835⟩,⟨⟨Z522,Z3821,Z522,Z522⟩,⟨(R Z1443 u76 76),Z5277,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2243,Z3021⟩,⟨⟨Z758,Z4637,Z758,Z758⟩,⟨Z1562,Z5430,Z1562,Z1562⟩,(R u109 Z2412 109),Z3197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3243,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z785,Z4775,Z785,Z785⟩,⟨Z1583,Z5460,Z1583,Z1583⟩,(R u104 Z2476 104)⟩,⟨⟨Z257,Z3327,Z257,Z257⟩,⟨Z1046,(R Z5003 u76 76),Z1046,Z1046⟩,⟨(R u35 Z1770 35),Z5751,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z379 u40 40),Z3637,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u84 Z1226 84),Z5170,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u104 Z2069 104),(R u113 Z2921 113)⟩,⟨⟨(R u10 Z566 10),Z3855,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1506,Z5322,Z1506,Z1506⟩,Z2274,Z3055⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,(R Z4852 u106 106),Z805,Z805⟩,⟨Z1601,Z5502,Z1601,Z1601⟩,(R u49 Z2503 49)⟩,⟨⟨Z287,Z3394,Z287,Z287⟩,⟨Z1104,(R Z5032 u76 76),Z1104,Z1104⟩,⟨Z1858,Z5830,Z1858,Z1858⟩,(R u54 Z2760 54)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3729,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u89 Z1323 89),Z5207,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u109 Z2122 109),Z2967⟩,⟨⟨(R u10 Z683 10),Z3892,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1533,(R Z5366 u106 106),Z1533,Z1533⟩,(R u109 Z2319 109),Z3089⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3281,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z922 84),Z4897,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1642,Z5648,Z1642,Z1642⟩,(R u49 Z2530 49)⟩,⟨⟨Z308,Z3439,Z308,Z308⟩,⟨Z1149,Z5072,Z1149,Z1149⟩,⟨(R u104 Z1951 104),Z5874,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2818⟩,⟨⟨(R u10 Z476 10),Z3769,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨Z1386,Z5253,Z1386,Z1386⟩,Z2219,(R Z2998 u106 106)⟩,⟨⟨(R Z723 u74 74),Z4272,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1549,Z5408,Z1549,Z1549⟩,(R u109 Z2363 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3302,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1013 84),(R Z4933 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,(R u20 Z2646 20)⟩,⟨⟨Z341,Z3601,Z341,Z341⟩,⟨Z1177,Z5104,Z1177,Z1177⟩,(R u104 Z2012 104),Z2839⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,⟨Z1475,Z5282,Z1475,Z1475⟩,Z2251,Z3025⟩,⟨⟨Z764,Z4693,Z764,Z764⟩,⟨Z1566,Z5441,Z1566,Z1566⟩,(R u109 Z2422 109),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3247,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,Z4788,Z791,Z791⟩,⟨Z1587,Z5473,Z1587,Z1587⟩,Z2480⟩,⟨⟨Z262,Z3373,Z262,Z262⟩,⟨Z1053,(R Z5008 u76 76),Z1053,Z1053⟩,⟨(R u35 (R Z1786 u33 33) 35),(R Z5773 u106 106),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u54 Z2745 54)⟩,⟨⟨(R u104 Z386 104),Z3644,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u89 Z1264 89),Z5182,(R u89 Z1264 89),(R u89 Z1264 89)⟩,(R u104 Z2073 104),(R u113 Z2930 113)⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,⟨Z1521,Z5329,Z1521,Z1521⟩,(R (R Z2291 u76 76) u106 106),Z3076⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3269,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z813,Z4858,Z813,Z813⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,(R u113 Z2508 113)⟩,⟨⟨Z292,Z3413,Z292,Z292⟩,⟨Z1110,(R (R Z5038 u76 76) u106 106),Z1110,Z1110⟩,⟨(R Z1868 u99 99),(R Z5849 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2796⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3737,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,(R u10 Z2151 10),Z2972⟩,⟨⟨Z699,Z4157,Z699,Z699⟩,⟨Z1537,Z5370,Z1537,Z1537⟩,(R u109 Z2323 109),Z3097⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3286,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z967 84),(R Z4905 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1651,Z5676,Z1651,Z1651⟩,(R u113 Z2557 113)⟩,⟨⟨Z320,Z3471,Z320,Z320⟩,⟨Z1163,Z5078,Z1163,Z1163⟩,⟨(R u104 Z1963 104),Z5880,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2827⟩,⟨⟨(R u10 Z482 10),Z3810,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u20 Z1412 20),(R Z5261 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2231,Z3005⟩,⟨⟨Z732,Z4521,Z732,Z732⟩,⟨Z1554,Z5412,Z1554,Z1554⟩,(R u45 Z2383 45),(R u54 Z3169 54)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3314,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1017 84),(R Z4944 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1730,(R Z5734 u106 106),Z1730,Z1730⟩,(R u84 Z2667 84)⟩,⟨⟨Z347,Z3606,Z347,Z347⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,(R u104 Z2057 104),(R Z2865 u40 40)⟩,⟨⟨Z550,Z3833,Z550,Z550⟩,⟨Z1481,Z5299,Z1481,Z1481⟩,Z2256,Z3032⟩,⟨⟨Z770,(R Z4747 u76 76),Z770,Z770⟩,⟨Z1571,Z5445,Z1571,Z1571⟩,Z2435,(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3255,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z796,Z4802,Z796,Z796⟩,⟨Z1591,Z5483,Z1591,Z1591⟩,(R u49 Z2491 49)⟩,⟨⟨Z269,Z3380,Z269,Z269⟩,⟨(R Z1072 u81 81),(R (R Z5014 u76 76) u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5807,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u54 Z2750 54)⟩,⟨⟨(R u104 Z392 104),Z3651,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u89 (R Z1286 u81 81) 89),Z5192,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,(R u104 Z2077 104),(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R u109 Z654 109),Z3875,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1525,Z5350,Z1525,Z1525⟩,(R u45 Z2297 45),Z3080⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3273,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u76 76),Z4875,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1616,Z5541,Z1616,Z1616⟩,(R u113 Z2513 113)⟩,⟨⟨Z296,Z3420,Z296,Z296⟩,⟨(R Z1125 u118 118),(R Z5046 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u109 Z1906 109),Z5864,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2807⟩,⟨⟨(R u10 Z463 10),Z3759,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u89 Z1371 89),Z5220,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2189,Z2985⟩,⟨⟨Z712,Z4216,Z712,Z712⟩,⟨Z1541,Z5386,Z1541,Z1541⟩,(R u109 Z2327 109),Z3103⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3290,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z988 u81 81),(R (R Z4914 u76 76) u106 106),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1655,Z5700,Z1655,Z1655⟩,(R u49 Z2586 49)⟩,⟨⟨Z324,Z3517,Z324,Z324⟩,⟨Z1168,Z5087,Z1168,Z1168⟩,⟨Z1977,Z5887,Z1977,Z1977⟩,Z2831⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨(R u84 Z1429 84),Z5266,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2239 u99 99),Z3012⟩,⟨⟨Z752,Z4589,Z752,Z752⟩,⟨Z1558,Z5416,Z1558,Z1558⟩,(R u45 Z2393 45),Z3185⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3319,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1022 84),(R Z4955 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1736 u33 33),Z5741,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u84 Z2674 84)⟩,⟨⟨Z351,Z3612,Z351,Z351⟩,⟨(R u84 Z1209 84),Z5144,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u104 Z2061 104),(R u104 Z2876 104)⟩,⟨⟨Z557,Z3845,Z557,Z557⟩,⟨(R u89 Z1486 89),Z5306,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2260,Z3046⟩,⟨⟨Z774,Z4757,Z774,Z774⟩,⟨Z1575,Z5450,Z1575,Z1575⟩,(R Z2459 u40 40),Z3220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3238,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,Z4768,Z782,Z782⟩,⟨Z1580,Z5456,Z1580,Z1580⟩,(R u104 Z2470 104)⟩,⟨⟨(R u65 Z237 65),Z3324,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1038,(R Z4964 u76 76),Z1038,Z1038⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z375 u40 40),Z3632,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u84 Z1220 84),Z5156,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u104 Z2066 104),(R u49 Z2895 49)⟩,⟨⟨(R Z562 u76 76),Z3852,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,Z5315,Z1497,Z1497⟩,Z2266,Z3051⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z801,Z4812,Z801,Z801⟩,⟨Z1598,Z5499,Z1598,Z1598⟩,(R u49 Z2498 49)⟩,⟨⟨Z283,Z3388,Z283,Z283⟩,⟨(R u54 Z1085 54),(R Z5025 u76 76),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u104 Z1855 104),Z5814,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u54 Z2757 54)⟩,⟨⟨(R u104 Z399 104),Z3725,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u89 Z1318 89),Z5203,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u104 Z2082 104),Z2962⟩,⟨⟨Z671,Z3889,Z671,Z671⟩,⟨Z1530,Z5363,Z1530,Z1530⟩,(R u109 Z2316 109),Z3085⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3278,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4893,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1633,Z5606,Z1633,Z1633⟩,Z2522⟩,⟨⟨Z303,Z3428,Z303,Z303⟩,⟨Z1143,Z5058,Z1143,Z1143⟩,⟨(R u54 Z1930 54),Z5871,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2812⟩,⟨⟨(R u10 Z472 10),Z3764,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1381 89),Z5243,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R u35 Z2209 35),(R Z2995 u106 106)⟩,⟨⟨(R Z720 u74 74),Z4248,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1546,(R Z5402 u106 106),Z1546,Z1546⟩,(R u109 Z2357 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3296,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1009 84),(R Z4926 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5716,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨Z334,Z3525,Z334,Z334⟩,⟨Z1174,Z5099,Z1174,Z1174⟩,(R u104 Z2006 104),Z2836⟩,⟨⟨Z531,Z3822,Z531,Z531⟩,⟨Z1447,Z5279,Z1447,Z1447⟩,Z2244,Z3022⟩,⟨⟨Z759,Z4641,Z759,Z759⟩,⟨Z1563,Z5435,Z1563,Z1563⟩,(R u109 Z2419 109),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3244,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z786,Z4780,Z786,Z786⟩,⟨Z1584,Z5461,Z1584,Z1584⟩,Z2477⟩,⟨⟨Z258,Z3328,Z258,Z258⟩,⟨Z1048,(R Z5004 u76 76),Z1048,Z1048⟩,⟨(R u35 Z1771 35),Z5752,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u113 Z2725 113)⟩,⟨⟨Z381,Z3639,Z381,Z381⟩,⟨(R u84 Z1227 84),(R Z5177 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u104 Z2070 104),(R u113 Z2924 113)⟩,⟨⟨(R u10 Z569 10),Z3856,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1508,Z5325,Z1508,Z1508⟩,Z2276,Z3058⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3264,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z806,Z4854,Z806,Z806⟩,⟨Z1602,Z5504,Z1602,Z1602⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨Z288,Z3395,Z288,Z288⟩,⟨Z1105,(R Z5034 u76 76),Z1105,Z1105⟩,⟨Z1859,Z5832,Z1859,Z1859⟩,Z2787⟩,⟨⟨(R u65 Z443 65),Z3730,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1332,Z5211,Z1332,Z1332⟩,(R Z2133 u106 106),Z2968⟩,⟨⟨Z685,(R Z4049 u76 76),Z685,Z685⟩,⟨Z1534,Z5367,Z1534,Z1534⟩,(R u109 Z2320 109),Z3090⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3282,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),Z4899,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1646,Z5659,Z1646,Z1646⟩,(R u113 Z2550 113)⟩,⟨⟨Z309,Z3467,Z309,Z309⟩,⟨Z1157,Z5073,Z1157,Z1157⟩,⟨(R u104 Z1954 104),Z5876,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2821⟩,⟨⟨(R u10 Z478 10),Z3771,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1387,Z5255,Z1387,Z1387⟩,Z2221,Z2999⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1550,Z5409,Z1550,Z1550⟩,(R u109 Z2364 109),Z3153⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3311,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1014 84),(R Z4934 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1724,(R Z5725 u106 106),Z1724,Z1724⟩,(R u20 Z2647 20)⟩,⟨⟨Z343,Z3602,Z343,Z343⟩,⟨Z1178,Z5110,Z1178,Z1178⟩,(R u104 Z2013 104),Z2840⟩,⟨⟨Z536,Z3826,Z536,Z536⟩,⟨(R u89 Z1478 89),Z5283,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2253,Z3026⟩,⟨⟨Z767,Z4697,Z767,Z767⟩,⟨Z1567,Z5442,Z1567,Z1567⟩,(R u109 Z2423 109),Z3207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z4797,Z792,Z792⟩,⟨Z1588,Z5477,Z1588,Z1588⟩,(R u104 Z2481 104)⟩,⟨⟨Z263,Z3375,Z263,Z263⟩,⟨Z1058,(R Z5009 u76 76),Z1058,Z1058⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5785,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u54 Z2746 54)⟩,⟨⟨Z387,Z3645,Z387,Z387⟩,⟨(R u89 (R Z1282 u81 81) 89),Z5183,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,(R u104 Z2074 104),(R u113 Z2933 113)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1522,Z5338,Z1522,Z1522⟩,(R (R Z2292 u76 76) u106 106),Z3077⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3270,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z818,Z4864,Z818,Z818⟩,⟨Z1608,Z5508,Z1608,Z1608⟩,(R u113 Z2509 113)⟩,⟨⟨Z293,Z3415,Z293,Z293⟩,⟨Z1116,(R (R Z5039 u76 76) u106 106),Z1116,Z1116⟩,⟨(R u45 Z1873 45),(R Z5850 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2797⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3741,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,(R u10 Z2152 10),Z2973⟩,⟨⟨Z700,Z4184,Z700,Z700⟩,⟨Z1538,Z5371,Z1538,Z1538⟩,(R u109 Z2324 109),Z3099⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3287,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z968 84),(R Z4906 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1652,Z5679,Z1652,Z1652⟩,(R u113 Z2558 113)⟩,⟨⟨Z321,Z3472,Z321,Z321⟩,⟨Z1165,Z5080,Z1165,Z1165⟩,⟨(R u104 Z1965 104),Z5881,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2828⟩,⟨⟨(R u10 Z483 10),Z3811,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u20 Z1414 20),Z5263,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2234,Z3006⟩,⟨⟨Z741,Z4529,Z741,Z741⟩,⟨Z1555,Z5413,Z1555,Z1555⟩,(R u45 Z2384 45),Z3171⟩⟩,⟨⟨⟨Z218,Z3315,Z218,Z218⟩,⟨(R u84 Z1018 84),(R Z4946 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1733 u33 33),(R Z5736 u106 106),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u84 Z2669 84)⟩,⟨⟨Z348,Z3608,Z348,Z348⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,(R u104 Z2058 104),Z2871⟩,⟨⟨Z551,Z3837,Z551,Z551⟩,⟨Z1482,Z5300,Z1482,Z1482⟩,Z2257,Z3035⟩,⟨⟨Z771,Z4751,Z771,Z771⟩,⟨Z1572,(R Z5447 u106 106),Z1572,Z1572⟩,Z2454,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4808,Z797,Z797⟩,⟨Z1592,Z5484,Z1592,Z1592⟩,(R u49 Z2492 49)⟩,⟨⟨Z270,Z3382,Z270,Z270⟩,⟨(R Z1074 u81 81),(R Z5015 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1818,Z5808,Z1818,Z1818⟩,(R u54 Z2751 54)⟩,⟨⟨Z393,Z3654,Z393,Z393⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5195,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,(R u104 Z2078 104),Z2946⟩,⟨⟨(R u109 Z657 109),Z3880,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1526,Z5351,Z1526,Z1526⟩,(R u45 Z2299 45),Z3081⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u76 76),Z4879,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1622,Z5582,Z1622,Z1622⟩,(R u113 Z2515 113)⟩,⟨⟨Z297,Z3422,Z297,Z297⟩,⟨(R Z1126 u118 118),(R Z5051 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u109 Z1911 109),Z5865,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2808⟩,⟨⟨(R u10 Z465 10),Z3760,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1377,Z5221,Z1377,Z1377⟩,(R u35 Z2197 35),Z2987⟩,⟨⟨Z713,Z4217,Z713,Z713⟩,⟨Z1542,Z5389,Z1542,Z1542⟩,(R u109 Z2328 109),Z3104⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3291,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u20 Z1000 20),(R Z4915 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1656,Z5703,Z1656,Z1656⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z325,Z3519,Z325,Z325⟩,⟨Z1169,Z5090,Z1169,Z1169⟩,⟨(R u35 Z1989 35),Z5888,(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z2832⟩,⟨⟨Z515,Z3817,Z515,Z515⟩,⟨(R u84 Z1431 84),Z5267,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2240 u99 99),Z3015⟩,⟨⟨Z755,(R Z4621 u106 106),Z755,Z755⟩,⟨Z1559,Z5417,Z1559,Z1559⟩,(R u45 Z2396 45),Z3188⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3320,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,(R Z4958 u76 76),Z1023,Z1023⟩,⟨(R Z1737 u33 33),Z5743,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2675⟩,⟨⟨Z352,Z3613,Z352,Z352⟩,⟨(R u84 Z1213 84),Z5145,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u104 Z2062 104),(R u104 Z2883 104)⟩,⟨⟨Z558,Z3847,Z558,Z558⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,Z2261,Z3047⟩,⟨⟨Z775,Z4760,Z775,Z775⟩,⟨Z1576,Z5451,Z1576,Z1576⟩,(R Z2460 u40 40),Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3239,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4769,Z783,Z783⟩,⟨Z1581,(R Z5457 u106 106),Z1581,Z1581⟩,(R u104 Z2472 104)⟩,⟨⟨(R u65 Z239 65),Z3325,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1044,(R Z4965 u76 76),Z1044,Z1044⟩,⟨(R Z1762 u106 106),Z5749,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z377 u40 40),Z3633,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u84 Z1221 84),Z5164,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u104 Z2067 104),(R u49 Z2898 49)⟩,⟨⟨(R Z563 u76 76),Z3853,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,Z2267,Z3052⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3261,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z802,Z4841,Z802,Z802⟩,⟨Z1599,Z5500,Z1599,Z1599⟩,(R u49 Z2499 49)⟩,⟨⟨Z284,Z3390,Z284,Z284⟩,⟨(R u54 Z1086 54),(R (R Z5029 u76 76) u106 106),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u104 Z1856 104),Z5815,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u54 Z2758 54)⟩,⟨⟨Z400,Z3726,Z400,Z400⟩,⟨(R u89 Z1319 89),Z5204,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R u45 Z2084 45),Z2963⟩,⟨⟨(R u10 Z677 10),Z3890,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1531,Z5364,Z1531,Z1531⟩,(R u109 Z2317 109),Z3086⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3279,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z920 84),Z4894,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1635,Z5607,Z1635,Z1635⟩,(R u54 (R u49 Z2527 49) 54)⟩,⟨⟨Z304,Z3430,Z304,Z304⟩,⟨Z1144,Z5062,Z1144,Z1144⟩,⟨(R u54 Z1943 54),Z5872,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2813⟩,⟨⟨(R u10 Z474 10),Z3765,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u89 Z1382 89),Z5247,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2212,(R Z2996 u106 106)⟩,⟨⟨Z721,Z4249,Z721,Z721⟩,⟨Z1547,Z5403,Z1547,Z1547⟩,(R u109 Z2358 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z194,Z3297,Z194,Z194⟩,⟨(R u84 Z1011 84),(R Z4929 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5721,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨Z335,Z3598,Z335,Z335⟩,⟨Z1175,Z5100,Z1175,Z1175⟩,(R u104 Z2007 104),Z2837⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,⟨Z1449,Z5280,Z1449,Z1449⟩,Z2247,Z3023⟩,⟨⟨Z761,Z4645,Z761,Z761⟩,⟨Z1564,Z5438,Z1564,Z1564⟩,(R u109 Z2420 109),Z3203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3245,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z788,Z4782,Z788,Z788⟩,⟨Z1585,Z5462,Z1585,Z1585⟩,(R u104 Z2478 104)⟩,⟨⟨Z260,Z3370,Z260,Z260⟩,⟨Z1049,(R (R Z5005 u76 76) u106 106),Z1049,Z1049⟩,⟨(R u35 Z1772 35),(R Z5761 u106 106),(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u113 Z2726 113)⟩,⟨⟨Z382,Z3641,Z382,Z382⟩,⟨Z1232,Z5180,Z1232,Z1232⟩,(R u104 Z2071 104),(R u113 Z2927 113)⟩,⟨⟨Z572,Z3857,Z572,Z572⟩,⟨Z1513,Z5326,Z1513,Z1513⟩,Z2285,Z3064⟩⟩,⟨⟨⟨Z35,Z3266,Z35,Z35⟩,⟨Z807,Z4855,Z807,Z807⟩,⟨Z1603,Z5505,Z1603,Z1603⟩,(R u113 Z2506 113)⟩,⟨⟨Z290,Z3399,Z290,Z290⟩,⟨Z1107,(R Z5035 u76 76),Z1107,Z1107⟩,⟨(R u104 Z1861 104),Z5834,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2790⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3732,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R Z1340 u74 74),Z5214,(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u10 Z2145 10),Z2970⟩,⟨⟨(R u10 Z688 10),(R Z4097 u76 76),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1535,Z5368,Z1535,Z1535⟩,(R u109 Z2321 109),Z3094⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z924 84),Z4900,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1647,Z5661,Z1647,Z1647⟩,(R u113 Z2551 113)⟩,⟨⟨Z310,Z3469,Z310,Z310⟩,⟨Z1158,Z5075,Z1158,Z1158⟩,⟨Z1957,Z5877,Z1957,Z1957⟩,Z2822⟩,⟨⟨(R u10 Z480 10),Z3773,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1392,Z5259,Z1392,Z1392⟩,Z2222,Z3002⟩,⟨⟨Z729,Z4497,Z729,Z729⟩,⟨Z1552,Z5410,Z1552,Z1552⟩,(R u109 Z2365 109),Z3158⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3312,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1015 84),(R Z4935 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1725,Z5728,Z1725,Z1725⟩,(R u20 Z2648 20)⟩,⟨⟨Z344,Z3603,Z344,Z344⟩,⟨Z1179,Z5113,Z1179,Z1179⟩,Z2019,(R u54 Z2841 54)⟩,⟨⟨Z537,Z3829,Z537,Z537⟩,⟨(R u89 Z1479 89),Z5284,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2254,Z3030⟩,⟨⟨Z768,Z4725,Z768,Z768⟩,⟨Z1568,Z5443,Z1568,Z1568⟩,(R u109 Z2424 109),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3250,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z794,Z4798,Z794,Z794⟩,⟨Z1589,Z5480,Z1589,Z1589⟩,Z2484⟩,⟨⟨Z267,Z3376,Z267,Z267⟩,⟨(R Z1070 u81 81),(R Z5010 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5792,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u54 Z2748 54)⟩,⟨⟨(R u104 Z388 104),Z3647,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u89 (R Z1283 u81 81) 89),Z5186,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,(R u104 Z2075 104),(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R u109 Z648 109),Z3866,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1523,Z5339,Z1523,Z1523⟩,(R Z2293 u76 76),Z3078⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3271,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z819,Z4867,Z819,Z819⟩,⟨Z1609,Z5539,Z1609,Z1609⟩,(R u113 Z2511 113)⟩,⟨⟨Z294,Z3417,Z294,Z294⟩,⟨Z1119,(R Z5043 u76 76),Z1119,Z1119⟩,⟨(R u109 Z1899 109),(R Z5851 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2801⟩,⟨⟨(R u10 Z460 10),Z3756,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u89 Z1368 89),Z5218,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u10 Z2154 10),Z2976⟩,⟨⟨Z705,Z4205,Z705,Z705⟩,⟨Z1539,Z5372,Z1539,Z1539⟩,(R u109 Z2325 109),Z3100⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3288,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z969 84),(R Z4907 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1653,Z5697,Z1653,Z1653⟩,(R Z2574 u118 118)⟩,⟨⟨Z322,Z3473,Z322,Z322⟩,⟨Z1166,Z5082,Z1166,Z1166⟩,⟨Z1968,Z5882,Z1968,Z1968⟩,Z2829⟩,⟨⟨(R u10 Z484 10),Z3813,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u84 Z1422 84),Z5264,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2236 u99 99),Z3009⟩,⟨⟨Z748,Z4548,Z748,Z748⟩,⟨Z1556,Z5414,Z1556,Z1556⟩,(R u45 Z2385 45),(R u54 Z3173 54)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1019 84),(R Z4948 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1734 u33 33),(R Z5737 u106 106),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u84 Z2672 84)⟩,⟨⟨Z349,Z3609,Z349,Z349⟩,⟨(R u20 Z1188 20),Z5138,(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R u104 Z2059 104),(R u104 Z2872 104)⟩,⟨⟨Z555,Z3842,Z555,Z555⟩,⟨(R u89 Z1484 89),Z5302,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2258,Z3042⟩,⟨⟨Z772,Z4753,Z772,Z772⟩,⟨Z1573,Z5448,Z1573,Z1573⟩,(R Z2456 u40 40),Z3216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,Z4809,Z798,Z798⟩,⟨Z1593,Z5485,Z1593,Z1593⟩,(R u49 Z2494 49)⟩,⟨⟨Z271,Z3384,Z271,Z271⟩,⟨(R Z1075 u81 81),(R Z5017 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u35 Z1820 35),Z5810,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u54 Z2754 54)⟩,⟨⟨(R u104 Z394 104),Z3672,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1288,Z5196,Z1288,Z1288⟩,(R u104 Z2079 104),Z2950⟩,⟨⟨(R u109 Z659 109),Z3881,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1527,Z5352,Z1527,Z1527⟩,(R u45 Z2312 45),Z3082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3275,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z827,Z4880,Z827,Z827⟩,⟨Z1629,Z5583,Z1629,Z1629⟩,(R u113 Z2516 113)⟩,⟨⟨Z298,Z3424,Z298,Z298⟩,⟨(R Z1127 u118 118),(R Z5052 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u109 Z1912 109),Z5867,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2809⟩,⟨⟨(R u10 Z466 10),Z3761,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u89 Z1378 89),Z5224,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u35 Z2198 35),Z2990⟩,⟨⟨Z717,Z4220,Z717,Z717⟩,⟨Z1543,Z5395,Z1543,Z1543⟩,(R u45 Z2330 45),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3292,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u20 Z1002 20),(R Z4917 u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1657,(R Z5710 u106 106),Z1657,Z1657⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z326,Z3521,Z326,Z326⟩,⟨Z1170,Z5091,Z1170,Z1170⟩,⟨(R u35 Z1994 35),Z5889,(R u35 Z1994 35),(R u35 Z1994 35)⟩,Z2833⟩,⟨⟨Z518,Z3818,Z518,Z518⟩,⟨(R u84 Z1435 84),Z5268,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2241 u99 99),Z3018⟩,⟨⟨Z756,Z4625,Z756,Z756⟩,⟨Z1560,Z5420,Z1560,Z1560⟩,(R u109 Z2409 109),Z3191⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3321,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1025,(R (R Z4959 u76 76) u106 106),Z1025,Z1025⟩,⟨Z1750,Z5744,Z1750,Z1750⟩,Z2681⟩,⟨⟨Z353,Z3618,Z353,Z353⟩,⟨(R u84 Z1214 84),Z5146,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u104 Z2063 104),(R u104 Z2886 104)⟩,⟨⟨(R Z559 u76 76),Z3848,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1488,Z5309,Z1488,Z1488⟩,Z2262,Z3048⟩,⟨⟨Z776,Z4764,Z776,Z776⟩,⟨Z1577,Z5452,Z1577,Z1577⟩,(R Z2461 u40 40),Z3229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z784,Z4773,Z784,Z784⟩,⟨Z1582,Z5459,Z1582,Z1582⟩,(R u104 Z2475 104)⟩,⟨⟨Z247,Z3326,Z247,Z247⟩,⟨Z1045,(R (R Z4984 u76 76) u106 106),Z1045,Z1045⟩,⟨(R Z1763 u106 106),Z5750,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z378 u40 40),Z3635,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u84 Z1225 84),(R Z5165 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u104 Z2068 104),(R Z2916 u25 25)⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,⟨Z1504,Z5318,Z1504,Z1504⟩,Z2273,Z3053⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z803,Z4851,Z803,Z803⟩,⟨Z1600,Z5501,Z1600,Z1600⟩,(R u49 Z2501 49)⟩,⟨⟨Z285,Z3392,Z285,Z285⟩,⟨(R u54 Z1096 54),(R Z5030 u76 76),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u104 Z1857 104),Z5816,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u54 Z2759 54)⟩,⟨⟨Z406,Z3727,Z406,Z406⟩,⟨(R u89 Z1321 89),Z5206,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u109 Z2121 109),Z2965⟩,⟨⟨(R u10 Z682 10),Z3891,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1532,Z5365,Z1532,Z1532⟩,(R u109 Z2318 109),Z3088⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3280,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z921 84),Z4896,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1636,(R Z5610 u106 106),Z1636,Z1636⟩,(R u54 (R u49 Z2528 49) 54)⟩,⟨⟨Z307,Z3434,Z307,Z307⟩,⟨Z1145,Z5071,Z1145,Z1145⟩,⟨(R Z1946 u40 40),Z5873,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2815⟩,⟨⟨(R u10 Z475 10),Z3767,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 Z1383 89),Z5249,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2218,(R Z2997 u106 106)⟩,⟨⟨(R Z722 u74 74),Z4269,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1548,Z5405,Z1548,Z1548⟩,(R u109 Z2359 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3301,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1012 84),(R (R Z4930 u76 76) u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,(R u113 Z2616 113)⟩,⟨⟨Z340,Z3599,Z340,Z340⟩,⟨Z1176,Z5101,Z1176,Z1176⟩,(R u104 Z2011 104),Z2838⟩,⟨⟨Z534,Z3824,Z534,Z534⟩,⟨(R u89 Z1474 89),Z5281,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2249,Z3024⟩,⟨⟨Z762,Z4673,Z762,Z762⟩,⟨Z1565,Z5439,Z1565,Z1565⟩,(R u109 Z2421 109),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z790,Z4784,Z790,Z790⟩,⟨Z1586,Z5463,Z1586,Z1586⟩,(R u104 Z2479 104)⟩,⟨⟨Z261,Z3372,Z261,Z261⟩,⟨Z1051,(R Z5006 u76 76),Z1051,Z1051⟩,⟨(R u35 Z1782 35),(R Z5772 u106 106),(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R u54 Z2737 54)⟩,⟨⟨(R u104 Z383 104),Z3642,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u89 Z1262 89),Z5181,(R u89 Z1262 89),(R u89 Z1262 89)⟩,(R u104 Z2072 104),(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u10 Z578 10),Z3858,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1520,Z5327,Z1520,Z1520⟩,(R (R Z2290 u76 76) u106 106),Z3073⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3267,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z812,Z4857,Z812,Z812⟩,⟨Z1605,Z5506,Z1605,Z1605⟩,(R u113 Z2507 113)⟩,⟨⟨Z291,Z3412,Z291,Z291⟩,⟨Z1108,(R (R Z5036 u76 76) u106 106),Z1108,Z1108⟩,⟨(R u104 Z1862 104),Z5836,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2795⟩,⟨⟨(R u65 Z447 65),Z3733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z5215 u106 106),Z1341,Z1341⟩,Z2150,Z2971⟩,⟨⟨(R u10 Z690 10),Z4121,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1536,Z5369,Z1536,Z1536⟩,(R u109 Z2322 109),Z3095⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3284,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u81 81),Z4903,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1648,Z5662,Z1648,Z1648⟩,(R u113 Z2556 113)⟩,⟨⟨Z316,Z3470,Z316,Z316⟩,⟨Z1159,Z5077,Z1159,Z1159⟩,⟨(R u104 Z1961 104),Z5878,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2823⟩,⟨⟨(R u10 Z481 10),Z3774,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u20 Z1402 20),Z5260,(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2225,Z3003⟩,⟨⟨Z730,Z4509,Z730,Z730⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,(R Z2381 u106 106),(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3313,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1016 84),(R Z4941 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,(R u84 Z2661 84)⟩,⟨⟨Z346,Z3604,Z346,Z346⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,(R Z2029 u99 99),(R u54 Z2842 54)⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,⟨(R u89 Z1480 89),(R Z5296 u106 106),(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2255,Z3031⟩,⟨⟨Z769,(R Z4743 u76 76),Z769,Z769⟩,⟨Z1570,Z5444,Z1570,Z1570⟩,Z2433,(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3254,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4801,Z795,Z795⟩,⟨Z1590,(R Z5481 u106 106),Z1590,Z1590⟩,(R u49 Z2490 49)⟩,⟨⟨Z268,Z3378,Z268,Z268⟩,⟨(R Z1071 u81 81),(R Z5011 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5804,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u54 Z2749 54)⟩,⟨⟨(R u104 Z389 104),Z3649,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u89 (R Z1285 u81 81) 89),Z5189,(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,(R u104 Z2076 104),(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R u109 Z653 109),Z3868,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1524,Z5341,Z1524,Z1524⟩,(R (R Z2294 u76 76) u106 106),Z3079⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3272,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z824 u76 76),Z4872,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1610,Z5540,Z1610,Z1610⟩,(R u113 Z2512 113)⟩,⟨⟨Z295,Z3418,Z295,Z295⟩,⟨(R Z1124 u118 118),(R Z5044 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u109 Z1905 109),Z5863,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2803⟩,⟨⟨(R u10 Z462 10),Z3758,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u89 Z1370 89),Z5219,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u10 Z2156 10),Z2983⟩,⟨⟨Z711,Z4209,Z711,Z711⟩,⟨Z1540,Z5381,Z1540,Z1540⟩,(R u109 Z2326 109),Z3101⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3289,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z970 84),(R Z4910 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1654,Z5698,Z1654,Z1654⟩,Z2575⟩,⟨⟨Z323,Z3475,Z323,Z323⟩,⟨Z1167,Z5086,Z1167,Z1167⟩,⟨(R Z1975 u118 118),Z5885,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2830⟩,⟨⟨(R u10 Z485 10),Z3814,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u84 Z1425 84),Z5265,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2237 u99 99),Z3011⟩,⟨⟨Z751,Z4557,Z751,Z751⟩,⟨Z1557,Z5415,Z1557,Z1557⟩,(R u45 Z2386 45),(R u54 Z3176 54)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3317,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1020 84),(R Z4951 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1735 u33 33),Z5740,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u84 Z2673 84)⟩,⟨⟨Z350,Z3610,Z350,Z350⟩,⟨(R u20 Z1201 20),Z5143,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u104 Z2060 104),(R u104 Z2874 104)⟩,⟨⟨Z556,Z3843,Z556,Z556⟩,⟨(R u89 Z1485 89),Z5303,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2259,Z3044⟩,⟨⟨Z773,Z4754,Z773,Z773⟩,⟨Z1574,Z5449,Z1574,Z1574⟩,(R Z2457 u40 40),Z3218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z799,Z4810,Z799,Z799⟩,⟨Z1595,Z5487,Z1595,Z1595⟩,(R u49 Z2495 49)⟩,⟨⟨Z272,Z3385,Z272,Z272⟩,⟨Z1076,(R Z5020 u76 76),Z1076,Z1076⟩,⟨(R u35 Z1822 35),Z5812,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u54 Z2755 54)⟩,⟨⟨(R u104 Z395 104),Z3680,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u10 Z1307 10),Z5197,(R u10 Z1307 10),(R u10 Z1307 10)⟩,(R u104 Z2080 104),Z2956⟩,⟨⟨(R u109 Z660 109),Z3887,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1528,Z5359,Z1528,Z1528⟩,(R u109 Z2313 109),Z3083⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3276,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z828 u76 76),(R Z4885 u106 106),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1630,Z5584,Z1630,Z1630⟩,(R u113 Z2518 113)⟩,⟨⟨Z299,Z3425,Z299,Z299⟩,⟨(R Z1128 u118 118),(R Z5053 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1920,Z5869,Z1920,Z1920⟩,Z2810⟩,⟨⟨(R u10 Z469 10),Z3762,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u89 Z1379 89),Z5238,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2199,(R Z2993 u106 106)⟩,⟨⟨(R Z718 u74 74),Z4221,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1544,Z5396,Z1544,Z1544⟩,(R u45 Z2331 45),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3293,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),(R Z4920 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1658,Z5713,Z1658,Z1658⟩,(R u113 Z2602 113)⟩,⟨⟨Z328,Z3522,Z328,Z328⟩,⟨Z1171,Z5097,Z1171,Z1171⟩,⟨(R u35 Z1996 35),Z5890,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2834⟩,⟨⟨Z519,Z3820,Z519,Z519⟩,⟨(R u84 Z1438 84),(R Z5270 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2242,Z3020⟩,⟨⟨Z757,Z4629,Z757,Z757⟩,⟨Z1561,Z5429,Z1561,Z1561⟩,(R u109 Z2411 109),Z3196⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1026,(R Z4961 u76 76),Z1026,Z1026⟩,⟨(R Z1759 u106 106),Z5745,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨Z354,Z3619,Z354,Z354⟩,⟨(R u84 Z1215 84),Z5147,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u104 Z2064 104),(R Z2888 u118 118)⟩,⟨⟨(R Z560 u76 76),Z3849,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u89 Z1490 89),Z5311,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2264,Z3049⟩,⟨⟨Z777,Z4766,Z777,Z777⟩,⟨Z1578,Z5453,Z1578,Z1578⟩,(R u104 Z2466 104),Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529911 ok529911)
