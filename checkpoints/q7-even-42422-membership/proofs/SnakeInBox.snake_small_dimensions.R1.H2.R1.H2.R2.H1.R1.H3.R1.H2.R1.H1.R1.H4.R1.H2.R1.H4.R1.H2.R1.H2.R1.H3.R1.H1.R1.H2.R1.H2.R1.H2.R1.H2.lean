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
private def s529911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 87046201075363972785569808) (lf 9371873810140984098832) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744829) (lf 918834385179476022) (lf 141300197744829) (lf 141300197744829)) (lf 8121098345)) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094009387) (lf 1144037459110920216) (lf 4094009387) (lf 4094009387)) (node (lf 112713566560397) (lf 918844280784126024) (lf 112713566560397) (lf 112713566560397)) (lf 8657969263)) (node (node (lf 97317584773261) (lf 3187075) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443187381) (lf 8855301933377975222302) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415255) (lf 8855446079352376918102) (lf 135804250415255) (lf 135804250415255)) (lf 140204444672215)) (node (node (lf 10671579275) (lf 8264843985735028801552) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 9298167914032467279916) (lf 139100906021045) (lf 139100906021045)) (lf 17114603743) (lf 70927023792239))) (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062800) (lf 864776894657298456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (lf 16040943787)) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770743823) (lf 9371729701549977747484) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071978770998050958) (lf 8265105225299742343240) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880275)) (node (node (lf 1946361861) (lf 963877532305375248) (lf 1946361861) (lf 1946361861)) (node (lf 12282290327) (lf 8855401012569777553438) (lf 12282290327) (lf 12282290327)) (node (lf 48933972287513) (lf 1310752) (lf 48933972287513) (lf 48933972287513)) (lf 70926621139033)) (node (node (lf 990895282853224602) (lf 7895981161854204739600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401632412) (lf 8265042160611307880494) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123710025179297) (lf 9445881521099734106302))) (node (node (node (lf 122887) (lf 3277079) (lf 122887) (lf 122887)) (node (lf 1515687) (lf 1008901980485435416) (lf 1515687) (lf 1515687)) (node (lf 1026932878448541828) (lf 900825484228100160) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999)) (node (node (lf 87420906365067) (lf 3260771) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 9298023790048298139676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510190609) (lf 8265105227498765598796) (lf 6510190609) (lf 6510190609)) (lf 112434676557187077582389300)) (node (node (lf 47830836387863) (lf 1135014321366990912) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638710399019) (lf 9297942734051098345516) (lf 34638710399019) (lf 34638710399019)) (lf 136354006221000) (lf 9187586568371679461560)) (node (node (lf 87421577519247) (lf 7896017190651223769104) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 9298239972726016966702) (lf 69823216705591) (lf 69823216705591)) (lf 843811) (lf 70926621089889))) (node (node (node (lf 1006739467) (lf 3326251) (lf 1006739467) (lf 1006739467)) (node (lf 25841543503883) (lf 1080976068271767576) (lf 25841543503883) (lf 25841543503883)) (node (lf 127557845983428) (lf 1080969471202066496) (lf 127557845983428) (lf 127557845983428)) (lf 140203773485263)) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 7527046288075924013086) (lf 16174686353) (lf 16174686353)) (node (lf 1089988771729391762) (lf 9371909873022863589454) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543)) (node (node (lf 819742003734659206) (lf 1117010363385823267) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (lf 2056395) (lf 8658067517)) (node (node (lf 53328528793625) (lf 7600959357463881646096) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084410014100092207262) (lf 9298086853637220974644) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7852564549) (lf 141304224751857)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 8855401004873196158992) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197744801) (lf 9298086854736732602422) (lf 141300197744801) (lf 141300197744801)) (lf 16175145189)) (node (node (lf 81000834017453136398098436) (lf 3293509) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390292621) (lf 7084261378811794538524) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960038027404) (lf 9150503904843137646664) (lf 120960038027404) (lf 120960038027404)) (lf 140753663541480)) (node (node (lf 792721505079378056) (lf 3506559) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1098981675520925860) (lf 7600959365160463040542) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962176150) (lf 9298239994716249522262) (lf 999917878962176150) (lf 999917878962176150)) (lf 140204310421719)) (node (node (lf 2214830093) (lf 6715326490739862650896) (lf 2214830093) (lf 2214830093)) (node (lf 106115557138605) (lf 8855256906177794457646) (lf 106115557138605) (lf 106115557138605)) (lf 14967038111) (lf 115457138711704186097745982))) (node (node (node (lf 873778601320824964) (lf 3260687) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15369347237) (lf 86867055984664) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565911115726917) (lf 9371846811632964010042) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 8389484621)) (node (node (lf 1171471) (lf 3178841) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 7896017197248293535772) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583948877) (lf 9150593976835685220424) (lf 7583948877) (lf 7583948877)) (lf 2007157)) (node (node (lf 5704687641) (lf 927828389891694622) (lf 5704687641) (lf 5704687641)) (node (lf 135802505322647) (lf 8855446048566051340318) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297584173128) (lf 1605700) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 136905775554793)) (node (node (lf 1302559) (lf 6641611572038928285712) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 9371864819434403758126) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564942040) (lf 9408965512754617893054))) (node (node (node (lf 10134610055) (lf 3473689) (lf 10134610055) (lf 10134610055)) (node (lf 1515685) (lf 105558753935384) (lf 1515685) (lf 1515685)) (node (lf 1468220762757857286) (lf 9371846814931498893376) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 110621361578709332567638062)) (node (node (lf 113809185431687) (lf 3195245) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 9298077833243826683932) (lf 4362477585) (lf 4362477585)) (node (lf 7583899665) (lf 9150666036628746534988) (lf 7583899665) (lf 7583899665)) (lf 139104933028083)) (node (node (lf 84023517438318590189256710) (lf 1008916280780783688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107355) (lf 8855256905078282829868) (lf 12685107355) (lf 12685107355)) (lf 1827037) (lf 17114833147)) (node (node (lf 122608365592719) (lf 9371765723749927010320) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638307647519) (lf 8264961099116549947444) (lf 34638307647519) (lf 34638307647519)) (lf 13060808272824844976162) (lf 116061638510497148659695712))) (node (node (node (lf 10403029131) (lf 3244349) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1080977167783411736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1044953874296242312) (lf 8265105220901695832128) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203773452463)) (node (node (lf 7600842271574514024582) (lf 3277173) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16308953269) (lf 7600842271570151194654) (lf 16308953269) (lf 16308953269)) (node (lf 7852433477) (lf 9150666037728258162766) (lf 7852433477) (lf 7852433477)) (lf 66528440279127)) (node (node (lf 963870386419851398) (lf 927820693310210064) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95507501207548606221221916) (lf 9371846803936382615596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8389369941) (lf 139105067245757)) (node (node (lf 35736342732825) (lf 7600977371862391160848) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588483047582) (lf 9371954894725486215220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16443547813) (lf 141304224686273)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 8855446040869469945872) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 8855446061760190873654) (lf 141300197630113) (lf 141300197630113)) (lf 16712016073)) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 647183) (lf 8265069196502723313736) (lf 647183) (lf 647183)) (lf 140753663492272)) (node (node (lf 10403111059) (lf 3277185) (lf 10403111059) (lf 10403111059)) (node (lf 12819308727) (lf 9371846796239801221150) (lf 12819308727) (lf 12819308727)) (node (lf 1108007568553951382) (lf 9298240000213807661152) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9372063017957968363702)) (node (node (lf 88521223397517) (lf 7895918111459421437968) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472877) (lf 7896071250339426730030) (lf 139101174472877) (lf 139101174472877)) (lf 9371954918370892693662) (lf 141304358953151))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 12282355879) (lf 1116979577059786776) (lf 12282355879) (lf 12282355879)) (node (lf 11953940565911115702276) (lf 8265105217603160948794) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7583932461)) (node (node (lf 43433863553039) (lf 3293529) (lf 43433863553039) (lf 43433863553039)) (node (lf 96218744414351) (lf 8855274910680699322396) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198289) (lf 9372026963314640552008) (lf 5302198289) (lf 5302198289)) (lf 68727329415221)) (node (node (lf 10182836931263069306884) (lf 900827139535339566) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639513) (lf 9372026940224896368670) (lf 8120639513) (lf 8120639513)) (node (lf 103972048137830297584074776) (lf 2015350) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905775456473)) (node (node (lf 34636696838159) (lf 7527055287578597376016) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356211759) (lf 9371873826633658515502) (lf 35738356211759) (lf 35738356211759)) (lf 1153045214564909216) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 1450121) (lf 1135012667535654936) (lf 1450121) (lf 1450121)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (lf 132507192090831)) (node (node (lf 96217938911371) (lf 3342701) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 8855364982673246896156) (lf 12953460911) (lf 12953460911)) (node (lf 12396716463577138528272) (lf 1008919572671791182) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 139104933028021)) (node (node (lf 84023517546408279781031942) (lf 1080976073842098252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325099) (lf 7379562415175108132908) (lf 12819325099) (lf 12819325099)) (lf 1810587) (lf 17114816747)) (node (node (lf 8191210140627843104910) (lf 7527136352371890192400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96111964126363120197550110) (lf 864790090139303988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876163) (lf 116061638501487749844697152))) (node (node (node (lf 11476787339) (lf 3162431) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 131948912214040) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 9298167925027583557696) (lf 15772278987) (lf 15772278987)) (lf 9372026984762366017710)) (node (node (lf 2214731791) (lf 3211639) (lf 2214731791) (lf 2214731791)) (node (lf 102266796671122) (lf 7600878300367170224158) (lf 102266796671122) (lf 102266796671122)) (node (lf 5973401623) (lf 1008923970718318676) (lf 5973401623) (lf 5973401623)) (lf 113039213253971786519593014)) (node (node (lf 48930482233367) (lf 1080943082922508304) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714816837451367415836) (lf 8265060173910305767468) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16980353229) (lf 139104664395965)) (node (node (lf 53328528744465) (lf 9298077826646756917264) (lf 53328528744465) (lf 53328528744465)) (node (lf 70922862583869) (lf 7896071254737473241142) (lf 70922862583869) (lf 70922862583869)) (lf 909415) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 1008894837821505680) (lf 9372026932528314974224) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595480224) (lf 7379562422871689527354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 876587)) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 9297933718055750565916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131406606491791) (lf 9371873840927309676616) (lf 131406606491791) (lf 131406606491791)) (lf 16846332147)) (node (node (lf 1728659) (lf 918813493921341456) (lf 1728659) (lf 1728659)) (node (lf 135802505339063) (lf 8855364983772758523934) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 9372081028500401651824) (lf 66526963769431) (lf 66526963769431)) (lf 9372058511608756486326)) (node (node (lf 121506840682637) (lf 6420241635954756255760) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 9371810776238875213870) (lf 139100905971869) (lf 139100905971869)) (lf 70925010280481) (lf 140204310388959))) (node (node (node (lf 13221601413) (lf 3326229) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 918828887084204056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026932878649893058) (lf 9298239979323086733370) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13429734147099646853164)) (node (node (lf 81605370723237347941498886) (lf 3514795) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384971407) (lf 864776895999770652) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510190665) (lf 8855365009061525962828) (lf 6510190665) (lf 6510190665)) (lf 66528305913909)) (node (node (lf 10182981059645553131524) (lf 927843783054671907) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12953526453) (lf 7527055302971760164908) (lf 12953526453) (lf 12953526453)) (lf 136903762043081) (lf 136905641107641)) (node (node (lf 105014166282391) (lf 9150368766067990708240) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956079) (lf 8855401021365870575662) (lf 69823350956079) (lf 69823350956079)) (lf 942181) (lf 70926889590849))) (node (node (node (lf 13490004101) (lf 3195179) (lf 13490004101) (lf 13490004101)) (node (lf 1908873) (lf 1008916274136809496) (lf 1908873) (lf 1908873)) (node (lf 598025) (lf 8855365002464456196160) (lf 598025) (lf 598025)) (lf 132507192058031)) (node (node (lf 113810124955783) (lf 3260783) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686289) (lf 8265105201110486532124) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 8265105228598277226574) (lf 5839167571) (lf 5839167571)) (lf 1135043461982863540)) (node (node (lf 100615985488007) (lf 1117005970372755534) (lf 100615985488007) (lf 100615985488007)) (node (lf 16845856939) (lf 7896071249239915102252) (lf 16845856939) (lf 16845856939)) (lf 1826971) (lf 9372081034555501134010)) (node (node (lf 18144022470681) (lf 8855301925681393827856) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251527134608588390430) (lf 9371810779537410097204) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1089999768121016514) (lf 141304358969537))) (node (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204810) (lf 1135024762163740696) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 630853) (lf 9372026958916594040896) (lf 630853) (lf 630853)) (lf 9372022478413690945710)) (node (node (lf 88520417992845) (lf 3342711) (lf 88520417992845) (lf 88520417992845)) (node (lf 133053390700690) (lf 7600923336363444011038) (lf 133053390700690) (lf 133053390700690)) (node (lf 135804250415315) (lf 1144037459110920276) (lf 135804250415315) (lf 135804250415315)) (lf 113039213249465437307715638)) (node (node (lf 10671595675) (lf 7379400270195359711248) (lf 10671595675) (lf 10671595675)) (node (lf 106115557187741) (lf 8855364991469339918380) (lf 106115557187741) (lf 106115557187741)) (lf 8523620447) (lf 1153060609606779068)) (node (node (lf 87046200935750735069642768) (lf 8265069165716397735952) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96718788228421268288241696) (lf 9298023804341949300790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577847527) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 90117) (lf 90117)) (node (lf 88521357631633) (lf 963849490866536464) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691389089) (lf 8855355989767643299894) (lf 106115691389089) (lf 106115691389089)) (lf 8121032777)) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 1135039055815114776) (lf 3020251149) (lf 3020251149)) (node (lf 121509793800333) (lf 7896125307828606435400) (lf 121509793800333) (lf 121509793800333)) (lf 1056881)) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685058213) (lf 9150449838557864919070) (lf 12685058213) (lf 12685058213)) (node (lf 135804116164759) (lf 9298167937122211463254) (lf 135804116164759) (lf 135804116164759)) (lf 140204444672183)) (node (node (lf 12550660251) (lf 8855139796094808195088) (lf 12550660251) (lf 12550660251)) (node (lf 103916399599773) (lf 9371954890327439704108) (lf 103916399599773) (lf 103916399599773)) (lf 15101321375) (lf 70927023792191))) (node (node (node (lf 1204363) (lf 3162383) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 927827290380009496) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (lf 16846250155)) (node (node (lf 7527046286980976582794) (lf 3342673) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61027123585067) (lf 6715425576528734748700) (lf 61027123585067) (lf 61027123585067)) (node (lf 130856783569038) (lf 8855401035659521736776) (lf 130856783569038) (lf 130856783569038)) (lf 2023667)) (node (node (lf 3557007385) (lf 85764256006168) (lf 3557007385) (lf 3557007385)) (node (lf 16577388711) (lf 9150548917749667250206) (lf 16577388711) (lf 16577388711)) (node (lf 66526426865689) (lf 1392682) (lf 66526426865689) (lf 66526426865689)) (lf 70926621122649)) (node (node (lf 8117414157133615939724) (lf 8855211853688846254096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298010295745849426076) (lf 9371846805035894243374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 141302345474265) (lf 9445881521099733975230))) (node (node (node (lf 188423) (lf 3293463) (lf 188423) (lf 188423)) (node (lf 1368201) (lf 1080959575597105176) (lf 1368201) (lf 1368201)) (node (lf 5839118409) (lf 8265042170506912530496) (lf 5839118409) (lf 5839118409)) (lf 110621361578709332567834702)) (node (node (lf 113809185431691) (lf 3309923) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959783715651750) (lf 9371810766343270563868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583932433) (lf 8855401037858544992332) (lf 7583932433) (lf 7583932433)) (lf 112434528969722038816768052)) (node (node (lf 47832447000599) (lf 918844280247222307) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819341499) (lf 7084360466799689891884) (lf 12819341499) (lf 12819341499)) (lf 1117015867454570696) (lf 9445854497302006923448)) (node (node (lf 105014032031887) (lf 7527091316375616405520) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 9372026949020989390894) (lf 34638576082975) (lf 34638576082975)) (lf 942187) (lf 70926621089857))) (node (node (node (lf 2885787659) (lf 3359031) (lf 2885787659) (lf 2885787659)) (node (lf 32438613270539) (lf 113255335444504) (lf 32438613270539) (lf 32438613270539)) (node (lf 118760746287240) (lf 1116998268757901376) (lf 118760746287240) (lf 118760746287240)) (lf 140203773485231)) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855301943827497320592) (lf 8855211861385427648542) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327403610181) (lf 8855446074954330406990) (lf 64327403610181) (lf 64327403610181)) (lf 66528440377431)) (node (node (lf 963857191810515078) (lf 1080987068958376032) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738221977629) (lf 9371810775139363586092) (lf 35738221977629) (lf 35738221977629)) (lf 1663131) (lf 8389566525)) (node (node (lf 35736342749201) (lf 7896107262643771342864) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751548590) (lf 8855401024664405458996) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16443580645) (lf 141304224751841)))) (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 9150548910053085855760) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557171361) (lf 8265105215404137693238) (lf 106115557171361) (lf 106115557171361)) (lf 15638241481)) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 8855148809891132719132) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960037978252) (lf 9298077857433082495048) (lf 120960037978252) (lf 120960037978252)) (lf 1153054011731804336)) (node (node (lf 792721505079361672) (lf 3178881) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499191) (lf 900806792530427934) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310421687)) (node (node (lf 4093911069) (lf 7084261372214724771856) (lf 4093911069) (lf 4093911069)) (node (lf 106115557138589) (lf 7084387489496965791790) (lf 106115557138589) (lf 106115557138589)) (lf 17114587343) (lf 141304358985975))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 963857187447488536) (lf 15369412773) (lf 15369412773)) (node (lf 11953868503918762827780) (lf 7896134307331279798330) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 8389533797)) (node (node (lf 43431850270727) (lf 3211609) (lf 43431850270727) (lf 43431850270727)) (node (lf 131403519221931) (lf 7084369465202851627036) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231057) (lf 9298167929425630068808) (lf 5302231057) (lf 5302231057)) (lf 68727597867123)) (node (node (lf 5704491013) (lf 963857187447529502) (lf 5704491013) (lf 5704491013)) (node (lf 9076653869361651826838) (lf 9298167906335885885470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1769560) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905775554777)) (node (node (lf 18144022421519) (lf 6715398548333900709904) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356244527) (lf 8265069182209072152622) (lf 35738356244527) (lf 35738356244527)) (lf 1013431976714764448) (lf 2105473))) (node (node (node (lf 11208351879) (lf 3178785) (lf 11208351879) (lf 11208351879)) (node (lf 1351817) (lf 963875879145439256) (lf 1351817) (lf 1351817)) (node (lf 1468229558850879494) (lf 8265060184905422045248) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 110621361578709332299202606)) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834161) (lf 9371864809538799108124) (lf 7583834161) (lf 7583834161)) (node (lf 7584096273) (lf 9298239989218691383372) (lf 7584096273) (lf 7584096273)) (lf 136905641320629)) (node (node (lf 84023517546408279848181778) (lf 1144024269602144328) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 16845873339) (lf 7084387488397454164012) (lf 16845873339) (lf 16845873339)) (lf 1810643) (lf 16980599019)) (node (node (lf 7010483411371519295630) (lf 7527109330774125920272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672815) (lf 9150404814656219037748) (lf 69823216672815) (lf 69823216672815)) (lf 1892581) (lf 116061638510497148659695680))) (node (node (node (lf 11476770955) (lf 3277117) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 1117005965339246616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893214411) (lf 8855401031261475225664) (lf 13893214411) (lf 13893214411)) (lf 131407143362735)) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 12550840467) (lf 9150368773764572102686) (lf 12550840467) (lf 12550840467)) (node (lf 102762974726248130400632900) (lf 9298239990318203011150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440148023)) (node (node (lf 7896026205551422750854) (lf 79170474541072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919687724) (lf 7600977387255553949740) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 15101305037) (lf 141304224719069)) (node (node (lf 53328528777241) (lf 918813494458548240) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 9298239976024551850036) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15369543845) (lf 141304224555201)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326211) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 123708011454621) (lf 9298167898639304491024) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 9150666024534118629430) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150666052579048063176)) (node (node (lf 112710479126669) (lf 3260743) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123812) (lf 7600833263271384809500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731087) (lf 8855365006862502707272) (lf 7449731087) (lf 7449731087)) (lf 1990771)) (node (node (lf 1237139) (lf 3309953) (lf 1237139) (lf 1237139)) (node (lf 12416639127) (lf 8855355976573503766558) (lf 12416639127) (lf 12416639127)) (node (lf 1777753) (lf 9372026976508780085344) (lf 1777753) (lf 1777753)) (lf 9372063017957968232630)) (node (node (lf 103914654638235) (lf 8855148803294062952464) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 8265006131814288850990) (lf 139101174472861) (lf 139101174472861)) (lf 1843297) (lf 141304358887647))) (node (node (node (lf 9463472261) (lf 3195157) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 1134993975837704216) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 8855446063959214129210) (lf 125907840344261) (lf 125907840344261)) (lf 8389238829)) (node (node (lf 43433863667727) (lf 3342681) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 7379562406379015110684) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096335) (lf 9372062992111659581512) (lf 7584096335) (lf 7584096335)) (lf 68727597867093)) (node (node (lf 10182981046451145162756) (lf 927848737299611694) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12416639157) (lf 9372080983420424912926) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297449857048) (lf 2097280) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 136905775325369)) (node (node (lf 88521357615255) (lf 7600842263873569800208) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211743) (lf 963865983540953134) (lf 35738356211743) (lf 35738356211743)) (lf 1153045214430691488) (lf 70927023808577))) (node (node (node (lf 9731907719) (lf 3293473) (lf 9731907719) (lf 9731907719)) (node (lf 1908913) (lf 918844280247222296) (lf 1908913) (lf 1908913)) (node (lf 598085) (lf 927847081992372288) (lf 598085) (lf 598085)) (lf 132507192090799)) (node (node (lf 113810124955787) (lf 3162479) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702673) (lf 9298086840443081441308) (lf 11879702673) (lf 11879702673)) (node (lf 12396716473472877428752) (lf 1080977167783460942) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 139104664461493)) (node (node (lf 100615985488019) (lf 963883575726948387) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325083) (lf 7527136367765052981292) (lf 12819325083) (lf 12819325083)) (lf 1827027) (lf 17114816699)) (node (node (lf 8191210140627843072142) (lf 7600923328666862616592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856891438) (lf 7896071253637961613364) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1925351) (lf 141304359002337))) (node (node (node (lf 13624270987) (lf 3211583) (lf 13624270987) (lf 13624270987)) (node (lf 837765199746654346) (lf 1008923970718318616) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893197963) (lf 9371954901322555981888) (lf 13893197963) (lf 13893197963)) (lf 8855513644349823500462)) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 133053390700724) (lf 8855256897381701435422) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426915254295) (lf 1080981565829988436) (lf 65426915254295) (lf 65426915254295)) (lf 113039213253971786519461942)) (node (node (lf 5972959257) (lf 6346382602065745772560) (lf 5972959257) (lf 5972959257)) (node (lf 95509714830349899516968988) (lf 8855355984270085161004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 14832738461) (lf 1153060609606975708)) (node (node (lf 53330676293657) (lf 9371864802941729341456) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862583841) (lf 8265006136212335362102) (lf 70922862583841) (lf 70922862583841)) (lf 974951) (lf 141303419248833)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079196) (lf 9298275985030361579536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933327044768) (lf 864793388674187322) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7449960491)) (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580074636) (lf 7084333436405832597532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130856783569098) (lf 1117002666804412488) (lf 130856783569098) (lf 130856783569098)) (lf 16443662547)) (node (node (lf 1946361875) (lf 918841536031588368) (lf 1946361875) (lf 1946361875)) (node (lf 12819292327) (lf 9298086841542593069086) (lf 12819292327) (lf 12819292327)) (node (lf 53332287348761) (lf 1146892) (lf 53332287348761) (lf 53332287348761)) (lf 2039929)) (node (node (lf 121508719730829) (lf 6862963493724590800912) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 7527172397661583638574) (lf 139100905906333) (lf 139100905906333)) (lf 8657838113) (lf 140204310388927))) (node (node (node (lf 13221798021) (lf 3162391) (lf 13221798021) (lf 13221798021)) (node (lf 466993) (lf 963864884028997656) (lf 466993) (lf 466993)) (node (lf 918844288368394372) (lf 9372026955618059157562) (lf 918844288368394372) (lf 918844288368394372)) (lf 13429788193594112835628)) (node (node (lf 81605370723245044590043146) (lf 3162467) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131404458746023) (lf 7896071240443822080028) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583932489) (lf 9150512914241415659596) (lf 7583932489) (lf 7583932489)) (lf 68727329300565)) (node (node (lf 10182981059645553180676) (lf 918841539252813888) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16711688377) (lf 7600842279266732589100) (lf 16711688377) (lf 16711688377)) (lf 136904298930377) (lf 141303956185305)) (node (node (lf 122606352326807) (lf 9297942718657935556624) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956063) (lf 8855446057362144362542) (lf 69823350956063) (lf 69823350956063)) (lf 827427) (lf 70926889525345))) (node (node (node (lf 13490069641) (lf 3244331) (lf 13490069641) (lf 13490069641)) (node (lf 8560118009300832780424) (lf 1080973869248479256) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 5973286981) (lf 9150512907644345892928) (lf 5973286981) (lf 5973286981)) (lf 140203907735759)) (node (node (lf 113811198697607) (lf 3285391) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686381) (lf 8855401011470265925660) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 8855401038958056620110) (lf 16309215443) (lf 16309215443)) (lf 1117027414004498612)) (node (node (lf 118208171532423) (lf 1008923970718318627) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150619963546) (lf 8265006130714777223212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1728715) (lf 2072701)) (node (node (lf 53328528793629) (lf 9298023783451228373008) (lf 53328528793629) (lf 53328528793629)) (node (lf 96114251522628260181950494) (lf 7600959377255090946100) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1876069) (lf 141304358904033))) (node (node (node (lf 15944059559941) (lf 3375425) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944579064422538) (lf 1144031961552699416) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5167947789) (lf 9298276011418640646208) (lf 5167947789) (lf 5167947789)) (lf 1974385)) (node (node (lf 97316511015053) (lf 3375481) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 864777995511398430) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1117024657037197396) (lf 119311441748119) (lf 119311441748119)) (lf 140204444672243)) (node (node (lf 10537361547) (lf 7526974222785304559632) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 9298086849239174463532) (lf 139101174472891) (lf 139101174472891)) (lf 8523603999) (lf 1139548161054572732)) (node (node (lf 87046201075363972919820312) (lf 8855364976076177129488) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268288176160) (lf 9371810780636921724982) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040911015) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 1080943082922999824) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 7896134305132256542774) (lf 106115691323553) (lf 106115691323553)) (lf 16175145191)) (node (node (lf 81000834017453136398098442) (lf 3227973) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4094009357) (lf 1144046255204073496) (lf 4094009357) (lf 4094009357)) (node (lf 120960038027460) (lf 8265060189303468556360) (lf 120960038027460) (lf 120960038027460)) (lf 141303419363561)) (node (node (lf 792713258540826760) (lf 3359103) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443220149) (lf 9298023791147809767454) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068439) (lf 9371954913417183887446) (lf 135804653068439) (lf 135804653068439)) (lf 136905775440087)) (node (node (lf 6862900449933387776138) (lf 9371648630159615164432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 9298239971626505338924) (lf 139100906021037) (lf 139100906021037)) (lf 14967038159) (lf 70927023726655))) (node (node (node (lf 1597579) (lf 3211535) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 1134992876326060056) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (lf 15772246187)) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 7084360458003596869660) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231113) (lf 9371909869724328706120) (lf 5302231113) (lf 5302231113)) (lf 2056435)) (node (node (lf 5704491033) (lf 117653515821080) (lf 5704491033) (lf 5704491033)) (node (lf 16577388695) (lf 9298122870339612098590) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769369) (lf 1540156) (lf 66526963769369) (lf 66526963769369)) (lf 113643749955257345633878072)) (node (node (lf 990895282651873420) (lf 9297933711458680799248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 8855355985369596788782) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123709890961569) (lf 9445881521099197104318))) (node (node (node (lf 9597689991) (lf 3326231) (lf 9597689991) (lf 9597689991)) (node (lf 1908903) (lf 819754091852234776) (lf 1908903) (lf 1908903)) (node (lf 6912925769) (lf 8855337980866691924032) (lf 6912925769) (lf 6912925769)) (lf 110621361578709332567834670)) (node (node (lf 87420906365063) (lf 3342691) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 7600959364060951412764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096329) (lf 8855446073854818779212) (lf 7584096329) (lf 7584096329)) (lf 112434676543674628493180980)) (node (node (lf 47832447049751) (lf 927851487487967304) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559979) (lf 7084369473998944649260) (lf 105016045559979) (lf 105016045559979)) (lf 136354476007624) (lf 9445854496202495295672)) (node (node (lf 105014031999119) (lf 7896026197850478526480) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 9298276001523035996206) (lf 69823216705583) (lf 69823216705583)) (lf 876579) (lf 70926620958785))) (node (node (node (lf 2885804043) (lf 3178813) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 963883575726948376) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 127556839309448) (lf 1135012667535818816) (lf 127556839309448) (lf 127556839309448)) (lf 131407411798191)) (node (node (lf 7600842271574581174410) (lf 3195253) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12550856885) (lf 6715398556030482104350) (lf 12550856885) (lf 12550856885)) (node (lf 5973385285) (lf 9150593980134220103758) (lf 5973385285) (lf 5973385285)) (lf 69827109511255)) (node (node (lf 963870386419851410) (lf 702640708586242064) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723570810909) (lf 7527172396562072010796) (lf 68723570810909) (lf 68723570810909)) (lf 2056347) (lf 141304224768245)) (node (node (lf 53330676293663) (lf 8265042144118633463824) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588751548574) (lf 9371909858729212428340) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638241477) (lf 141304224751809)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 123708011454623) (lf 9298122862643030704144) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 8855401025763917086774) (lf 106115557105825) (lf 106115557105825)) (lf 16712081641)) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059277) (lf 9371657643955939688476) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 9371864833728054919240) (lf 1695823) (lf 1695823)) (lf 132507124957360)) (node (node (lf 1204243) (lf 3211649) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 8265042151815214858270) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108004270019068054) (lf 9372081014206750490710) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204310192311)) (node (node (lf 33537319477261) (lf 7526983229984559317008) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 8855274920576303972398) (lf 139101174472885) (lf 139101174472885)) (lf 14966972575) (lf 141304358985967))) (node (node (node (lf 106501) (lf 3326223) (lf 106501) (lf 106501)) (node (lf 1026919682631049348) (lf 1008893184392282136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 8855364999165921312826) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389533773)) (node (node (lf 25840603766799) (lf 3227993) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458762415) (lf 8855256896282189807644) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510207049) (lf 9371954905720602493000) (lf 6510207049) (lf 6510207049)) (lf 66528306159701)) (node (node (lf 5704687645) (lf 864785690750451747) (lf 5704687645) (lf 5704687645)) (node (lf 4362543159) (lf 9150666011339979096094) (lf 4362543159) (lf 4362543159)) (node (lf 103972048137830297584173080) (lf 1949806) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 141303956299993)) (node (node (lf 34636831121431) (lf 6862972500923845558288) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356244511) (lf 8855364992568851546158) (lf 35738356244511) (lf 35738356244511)) (lf 9445746397716005191840) (lf 70927023841377))) (node (node (node (lf 11208417415) (lf 3211553) (lf 11208417415) (lf 11208417415)) (node (lf 1908901) (lf 1008911876090232856) (lf 1908901) (lf 1908901)) (node (lf 1468229559387750406) (lf 8855355995265201438784) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 110621361574202983892762670)) (node (node (lf 113810124972175) (lf 3260781) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 927827290783072284) (lf 7583703057) (lf 7583703057)) (node (lf 12396716473472877428808) (lf 9372026965513663807564) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 139104664576181)) (node (node (lf 84023517546404981246148614) (lf 1008918473160097827) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399583387) (lf 7527109346167288709164) (lf 103916399583387) (lf 103916399583387)) (lf 1810635) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 7600896307069098344464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 9297978767246163886132) (lf 69823216672799) (lf 69823216672799)) (lf 1925349) (lf 116061638510497148122693696))) (node (node (node (lf 13624254603) (lf 3309885) (lf 13624254603) (lf 13624254603)) (node (lf 102816082665643) (lf 117653516222488) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772262603) (lf 9298122889031309770816) (lf 15772262603) (lf 15772262603)) (lf 140203773255855)) (node (node (lf 18143082831885) (lf 3342709) (lf 18143082831885) (lf 18143082831885)) (node (lf 12550856851) (lf 9297942726354516951070) (lf 12550856851) (lf 12550856851)) (node (lf 1761367) (lf 9372026966613175435342) (lf 1761367) (lf 1761367)) (lf 69826975260759)) (node (node (lf 2214797335) (lf 963849490866044944) (lf 2214797335) (lf 2214797335)) (node (lf 95509714830349899919687708) (lf 918828887621337132) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 16980386013) (lf 141304224719037)) (node (node (lf 53330676293661) (lf 7896125277042280857616) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 9372026952319524274228) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 141303956250849)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 9371954874934276915216) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 9298239977124063477814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925227)) (node (node (lf 112711552868493) (lf 3293511) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 7895981168451274506268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731087) (lf 9150512912042392404040) (lf 7449731087) (lf 7449731087)) (lf 7986913395)) (node (node (lf 14161207443) (lf 3342721) (lf 14161207443) (lf 14161207443)) (node (lf 16577405111) (lf 927828390294700062) (lf 16577405111) (lf 16577405111)) (node (lf 66526426882133) (lf 9298276037806919712880) (lf 66526426882133) (lf 66526426882133)) (lf 9150697582724241866934)) (node (node (lf 103914386186381) (lf 9297870661063897497616) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 8855301942174068244526) (lf 103915996946589) (lf 103915996946589)) (lf 8657838169) (lf 141304358887615))) (node (node (node (lf 13221568645) (lf 3227925) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 1144001175226662936) (lf 12282290311) (lf 12282290311)) (node (lf 112713432342661) (lf 9298167921729048674362) (lf 112713432342661) (lf 112713432342661)) (lf 13429788193594113032268)) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 7527136358968959959068) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510206993) (lf 9372081006510169096264) (lf 6510206993) (lf 6510206993)) (lf 68727597867061)) (node (node (lf 10182981059645553180690) (lf 1008913530592428078) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12953526455) (lf 6862972516317008347180) (lf 12953526455) (lf 12953526455)) (lf 123709622509769) (lf 141303956283625)) (node (node (lf 88521357615247) (lf 8264925050528321617936) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 1080959575597416494) (lf 69823350956087) (lf 69823350956087)) (lf 843877) (lf 70927023611969))) (node (node (node (lf 13490004103) (lf 3326241) (lf 13490004103) (lf 13490004103)) (node (lf 1515657) (lf 927851479636181016) (lf 1515657) (lf 1515657)) (node (lf 5973286981) (lf 7896134310629814681664) (lf 5973286981) (lf 5973286981)) (lf 140203907735783)) (node (node (lf 113811198697611) (lf 3211631) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686383) (lf 9371873816738053865500) (lf 16174686383) (lf 16174686383)) (node (lf 12396716473472877395984) (lf 1117005965339295822) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 1135043461982863588)) (node (node (lf 118208171532435) (lf 1080977167783411747) (lf 118208171532435) (lf 118208171532435)) (node (lf 16845889723) (lf 7600923344060025405484) (lf 16845889723) (lf 16845889723)) (lf 1827019) (lf 16846315707)) (node (node (lf 8191210140077751713934) (lf 7896071233846752313360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856891422) (lf 9150449850652492824628) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1990887) (lf 141304358969585))) (node (node (node (lf 11476885643) (lf 3244351) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064430763) (lf 1080981565829988376) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634004080183119200394) (lf 9150666030031676768320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762365821102)) (node (node (lf 82208726765350394861289480) (lf 3277175) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133053122248850) (lf 9297978755151535980574) (lf 133053122248850) (lf 133053122248850)) (node (lf 7986667543) (lf 1144031961552699476) (lf 7986667543) (lf 7986667543)) (lf 113038991888536552793096246)) (node (node (lf 5973155865) (lf 6420169578360718196752) (lf 5973155865) (lf 5973155865)) (node (lf 106115557187765) (lf 9371864818334892130348) (lf 106115557187765) (lf 106115557187765)) (lf 16980353181) (lf 1153060609606975676)) (node (node (lf 53330676293649) (lf 927820693713305616) (lf 53330676293649) (lf 53330676293649)) (node (lf 70922862567457) (lf 8855301946572114755638) (lf 70922862567457) (lf 70922862567457)) (lf 16040927463) (lf 9482770506747171700960)))) (node (node (node (node (lf 1138823) (lf 3260685) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773776) (lf 774704900767711256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602263833815416992) (lf 7896071256936496496698) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16846282987)) (node (node (lf 6346382602072256233604) (lf 3244369) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 122059683872910) (lf 1135017065582329928) (lf 122059683872910) (lf 122059683872910)) (lf 2007283)) (node (node (lf 5704458259) (lf 927820693310300176) (lf 5704458259) (lf 5704458259)) (node (lf 12819292311) (lf 1080950779504394270) (lf 12819292311) (lf 12819292311)) (node (lf 66526963769429) (lf 1163278) (lf 66526963769429) (lf 66526963769429)) (lf 70926621139061)) (node (node (lf 846764701413228684) (lf 7084324422609508073488) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084401006900703232156) (lf 7600959373956556062766) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 106390194929471084095537184) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3211543) (lf 1105927) (lf 1105927)) (node (lf 1368229) (lf 1080958476085461016) (lf 1368229) (lf 1368229)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429788190295175299116)) (node (node (lf 81605370723245044590043142) (lf 3195235) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 8855301932278463594524) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167980561) (lf 963882476215369804) (lf 5167980561) (lf 5167980561)) (lf 68727329169461)) (node (node (lf 1237015) (lf 927847081589604387) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 8264925065921484406828) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 123159866687688) (lf 141303956054201)) (node (node (lf 105014166282383) (lf 6715425569931664982032) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 9298167915131978907694) (lf 34638576148527) (lf 34638576148527)) (lf 876647) (lf 70926889525313))) (node (node (node (lf 900799099506311300) (lf 3260715) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 112155823800344) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 9298086860234290741312) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735727)) (node (node (lf 113811198828687) (lf 3309935) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460881) (lf 9298239962830412316700) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 9150548944137946316878) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980596)) (node (node (lf 118209782210711) (lf 1008923977362178134) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (lf 2056403) (lf 8658067573)) (node (node (lf 18144022437905) (lf 9371810759746200797200) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372719) (lf 7896134304032744914996) (lf 106115691372719) (lf 106115691372719)) (lf 958565) (lf 141304358904001))) (node (node (node (lf 42333143965709) (lf 3440961) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 1080987063388209176) (lf 1417261) (lf 1417261)) (node (lf 630797) (lf 9372081002112122585152) (lf 630797) (lf 630797)) (lf 8657969263)) (node (node (lf 88520417992841) (lf 3449251) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852236853) (lf 7896071241543333707806) (lf 7852236853) (lf 7852236853)) (node (lf 135804653084887) (lf 1135039055815114836) (lf 135804653084887) (lf 135804653084887)) (lf 136905775538391)) (node (node (lf 12550643867) (lf 7600761199080276983824) (lf 12550643867) (lf 12550643867)) (node (lf 103916399665325) (lf 8265105209906579554348) (lf 103916399665325) (lf 103916399665325)) (lf 15101321431) (lf 1153060609204125884)) (node (node (lf 87046201075363972919820304) (lf 9150512881256066826256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96718788228421268019740704) (lf 900819986669961270) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16577781927) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 8265105194513416765456) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 8855364996966898057270) (lf 141300197744817) (lf 141300197744817)) (lf 15638257865)) (node (node (lf 81000834017453136196747268) (lf 3260741) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511147) (lf 6420178592157042720796) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713499443340) (lf 8855355999663247949896) (lf 112713499443340) (lf 112713499443340)) (lf 141303419363505)) (node (node (lf 792721505079378060) (lf 3383707) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16443154597) (lf 7527172388865490616350) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568621101266) (lf 9150666042126304673878) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 136905775308983)) (node (node (lf 1286173) (lf 6420178585559972954128) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7600878309163263246382) (lf 139100906021021) (lf 139100906021021)) (lf 17114587351) (lf 69826975227967))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 864777994168942616) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 9371810782835944980538) (lf 46734412161093) (lf 46734412161093)) (lf 8389533803)) (node (node (lf 7527046286980976582788) (lf 3490135) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61027123585039) (lf 7600869292068403839004) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510207053) (lf 8855446071655795523656) (lf 6510207053) (lf 6510207053)) (lf 1990867)) (node (node (lf 5704458245) (lf 927827290380066844) (lf 5704458245) (lf 5704458245)) (node (lf 105015642742935) (lf 9371909846634584522782) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 1556542) (lf 66526426767385) (lf 66526426767385)) (lf 141303956300021)) (node (node (lf 990895282853224588) (lf 9371720687753653223440) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 9298077843139431333934) (lf 1564735) (lf 1564735)) (lf 141302345441441) (lf 9445881518900173848766))) (node (node (node (lf 10134560903) (lf 3424537) (lf 10134560903) (lf 10134560903)) (node (lf 1450149) (lf 1080966172666970136) (lf 1450149) (lf 1450149)) (node (lf 1468229559387799624) (lf 9298059838636526469184) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477615) (lf 8855355975473992138780) (lf 4362477615) (lf 4362477615)) (node (lf 6510157841) (lf 9150593979034708475980) (lf 6510157841) (lf 6510157841)) (lf 112434676557187076642734132)) (node (node (lf 84022336846697872777953286) (lf 963880284506996808) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107371) (lf 7600878308063751618604) (lf 12685107371) (lf 12685107371)) (lf 1007709) (lf 8523849851)) (node (node (lf 122606218043535) (lf 8264961079325340647440) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705567) (lf 9372080992216517935150) (lf 69823216705567) (lf 69823216705567)) (lf 942115) (lf 70926084087873))) (node (node (node (lf 9597722763) (lf 3195197) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1008919572671741976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127557845983368) (lf 1144019866924777536) (lf 127557845983368) (lf 127557845983368)) (lf 140203773452495)) (node (node (lf 7600842271574581174406) (lf 3228021) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282405011) (lf 7084333437505344225310) (lf 12282405011) (lf 12282405011)) (node (lf 7852466261) (lf 9298167932724164952142) (lf 7852466261) (lf 7852466261)) (lf 69827109511223)) (node (node (lf 963870385950048390) (lf 918813493921251344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570745373) (lf 7600959372857044434988) (lf 68723570745373) (lf 68723570745373)) (lf 9224371956932425629850) (lf 141304224768189)) (node (node (lf 18143888220177) (lf 8855337954478412857360) (lf 18143888220177) (lf 18143888220177)) (node (lf 9371810785588751483038) (lf 8855446060660679245876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16443547845) (lf 141304224686305)))) (node (node (node (node (lf 155659) (lf 3293443) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 9371909838938003128336) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728417) (lf 9150548930943806783542) (lf 141300197728417) (lf 141300197728417)) (lf 16175145161)) (node (node (lf 112709673787525) (lf 3211591) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511117) (lf 7084324429206577840156) (lf 103915728511117) (lf 103915728511117)) (node (lf 909391) (lf 7896134315027861192776) (lf 909391) (lf 909391)) (lf 140753663541424)) (node (node (lf 188435) (lf 3244417) (lf 188435) (lf 188435)) (node (lf 11437512784544570728486) (lf 8855337962174994251806) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1108007568621101206) (lf 9150666047623862812768) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 9372063017957968363734)) (node (node (lf 4093878285) (lf 7600770206279531741200) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 7600923345159537033262) (lf 106115557073053) (lf 106115557073053)) (lf 17114587295) (lf 141304358953199))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1080950779503951896) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 1080966172667183162) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8389533741)) (node (node (lf 43432789811215) (lf 3277145) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221903) (lf 7084387479601361141788) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583948873) (lf 9298239987019668127816) (lf 7583948873) (lf 7583948873)) (lf 68727329415253)) (node (node (lf 5704687621) (lf 878307491996762156) (lf 5704687621) (lf 5704687621)) (node (lf 4362543129) (lf 9298239963929923944478) (lf 4362543129) (lf 4362543129)) (node (lf 103972048106303450790821912) (lf 1998964) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 141303956299961)) (node (node (lf 34636831121423) (lf 7084333429808762830864) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823350956091) (lf 9298086850338686091310) (lf 69823350956091) (lf 69823350956091)) (lf 1153045214564941984) (lf 70927023841345))) (node (node (node (lf 747680011046158471) (lf 3244321) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1515697) (lf 1080969471201902616) (lf 1515697) (lf 1515697)) (node (lf 1468229559387799558) (lf 9150503900445091135552) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 140203907735787)) (node (node (lf 113811198713999) (lf 3309933) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 7896134290838605381660) (lf 11879702701) (lf 11879702701)) (node (lf 12396644405983100600336) (lf 963883575726997582) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 139104933028069)) (node (node (lf 84023517546408279848181766) (lf 1080976068271767587) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 138001394393259) (lf 8855274919476792344620) (lf 138001394393259) (lf 138001394393259)) (lf 2056413) (lf 17114816755)) (node (node (lf 8191210140627843104918) (lf 7896044212248988041232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216607263) (lf 9371765743541136310324) (lf 69823216607263) (lf 69823216607263)) (lf 1990885) (lf 116061638510494949099438144))) (node (node (node (lf 10403045515) (lf 3326269) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 123151745450008) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 8855446067257749012544) (lf 13758980235) (lf 13758980235)) (lf 9372026984762366017742)) (node (node (lf 1140973581) (lf 3162487) (lf 1140973581) (lf 1140973581)) (node (lf 16308986039) (lf 7527091324072197799966) (lf 16308986039) (lf 16308986039)) (node (lf 7986683991) (lf 9298276019115222040654) (lf 7986683991) (lf 7986683991)) (lf 113039213253971786519593046)) (node (node (lf 5972893719) (lf 1008885487810838544) (lf 5972893719) (lf 5972893719)) (node (lf 95509714830349899919622172) (lf 7896125292435443646508) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15101304989) (lf 141304224522429)) (node (node (lf 35736342700049) (lf 8855355968876922372112) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356260897) (lf 864791189650931766) (lf 35738356260897) (lf 35738356260897)) (lf 7986864231) (lf 141303956250817)))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1138821) (lf 1138821)) (node (lf 864779649745649808) (lf 9298239956233342550032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545760) (lf 9372026953419035902006) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 909419)) (node (node (lf 112710479093893) (lf 3342663) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123788) (lf 8264916049926136627228) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405532717199) (lf 9298086864632337252424) (lf 131405532717199) (lf 131405532717199)) (lf 16577896691)) (node (node (lf 1269907) (lf 878297594512916496) (lf 1269907) (lf 1269907)) (node (lf 105015777091735) (lf 7896134291938117009438) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 9372063014101892137072) (lf 48934106603545) (lf 48934106603545)) (lf 9372063017957162926262)) (node (node (lf 103914654638221) (lf 9371657637358869921808) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 9298023799943902789678) (lf 139100905971885) (lf 139100905971885)) (lf 6510288929) (lf 140204578889967))) (node (node (node (lf 11074117765) (lf 3277077) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 864785690750451736) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 9371954898024021098554) (lf 125907840311429) (lf 125907840311429)) (lf 13429788193594113032236)) (node (node (lf 81605370651179753903570950) (lf 3490145) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458746027) (lf 7600923335263932383260) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583948817) (lf 7896134317226884448332) (lf 7583948817) (lf 7583948817)) (lf 66528306045013)) (node (node (lf 10182981059645284696068) (lf 1080971125167358006) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16711622839) (lf 7084333445201925619756) (lf 16711622839) (lf 16711622839)) (lf 136904298930391) (lf 141303956283609)) (node (node (lf 88521357582479) (lf 8855220860888101011472) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356146207) (lf 8265105211006091182126) (lf 35738356146207) (lf 35738356146207)) (lf 876645) (lf 70926889590881))) (node (node (node (lf 9731907717) (lf 3162411) (lf 9731907717) (lf 9731907717)) (node (lf 1908921) (lf 109956800512024) (lf 1908921) (lf 1908921)) (node (lf 729161) (lf 8265069192104676802624) (lf 729161) (lf 729161)) (lf 132507192058063)) (node (node (lf 96217938911367) (lf 3244399) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460909) (lf 1144000075715477532) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473472743178256) (lf 1144027563506171982) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 9298276040563618513076)) (node (node (lf 118209782145171) (lf 1080977173353726030) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550758555) (lf 864785692092792876) (lf 12550758555) (lf 12550758555)) (lf 2056415) (lf 16846250171)) (node (node (lf 1318945) (lf 8265006115321614434320) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 9298023803242437673012) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1990891) (lf 141304358969569))) (node (node (node (lf 13624500363) (lf 3326271) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981860438154) (lf 1117010363385823256) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (lf 9372026984762097385646)) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053390684306) (lf 8855274911780210950174) (lf 133053390684306) (lf 133053390684306)) (node (lf 103367511432038939215151126) (lf 1080987063388209236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113039213253971785714155574)) (node (node (lf 84628054252200188107210760) (lf 7084252365015470014480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187757) (lf 7896134299634698403884) (lf 106115557187757) (lf 106115557187757)) (lf 1135030266232406172) (lf 9445872513900345000124)) (node (node (lf 87045020344130017658339344) (lf 7896134284241535614992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96716463925156082222497824) (lf 9150449851752004452406) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16577798375) (lf 9482770506747171700928)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 810733698323546136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 8265006138411358617658) (lf 1614019) (lf 1614019)) (lf 16040943819)) (node (node (lf 7526974222789667537028) (lf 3260753) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189349391) (lf 8855220867485170778140) (lf 26941189349391) (lf 26941189349391)) (node (lf 130855776895118) (lf 1144024264971288648) (lf 130855776895118) (lf 130855776895118)) (lf 16846348531)) (node (node (lf 5704491027) (lf 927848735286345744) (lf 5704491027) (lf 5704491027)) (node (lf 16577454263) (lf 8265105202209998159902) (lf 16577454263) (lf 16577454263)) (node (lf 53332287332377) (lf 1228822) (lf 53332287332377) (lf 53332287332377)) (lf 66528440393817)) (node (node (lf 990879889489084556) (lf 7527046280379342618640) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697948) (lf 900815588623450158) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 141302345490649) (lf 9445881521099734106334))) (node (node (node (lf 1543626759) (lf 3227927) (lf 1543626759) (lf 1543626759)) (node (lf 1450151) (lf 864786790262095896) (lf 1450151) (lf 1450151)) (node (lf 1026930679425286276) (lf 7600959383852160712768) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13429788193593710182444)) (node (node (lf 81605370723245044522893318) (lf 3228003) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458745999) (lf 9150449837458353291292) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096333) (lf 1080976068271833164) (lf 7584096333) (lf 7584096333)) (lf 112434676557187077582389332)) (node (node (lf 30238650343447) (lf 1008913531800387648) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 8855220876281263800364) (lf 1531963) (lf 1531963)) (lf 136354476007638) (lf 9445854497302812360888)) (node (node (lf 122606352326799) (lf 7600869285471334072336) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148511) (lf 9150666020136072118318) (lf 34638576148511) (lf 34638576148511)) (lf 942183) (lf 70926889394241))) (node (node (node (lf 1138699) (lf 3309867) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 963882476215304216) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 963875879145603136) (lf 119310502109321) (lf 119310502109321)) (lf 132507191861423)) (node (node (lf 6420178585566483398790) (lf 3342703) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174817457) (lf 7084324430306089467934) (lf 16174817457) (lf 16174817457)) (node (lf 16309182611) (lf 9298122896727891165262) (lf 16309182611) (lf 16309182611)) (lf 1135043461982748852)) (node (node (lf 118209782145159) (lf 1080981565829988387) (lf 118209782145159) (lf 118209782145159)) (node (lf 35738222026805) (lf 9150449846254446313516) (lf 35738222026805) (lf 35738222026805)) (lf 1728667) (lf 70926889558077)) (node (node (lf 35736342749209) (lf 7527172381168909221904) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117047) (lf 8855364995867386429492) (lf 140200686117047) (lf 140200686117047)) (lf 827461) (lf 141304358772929))) (node (node (node (lf 80999653353768227677749252) (lf 3506497) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 1135030259721961496) (lf 33538124898317) (lf 33538124898317)) (node (lf 5167947789) (lf 7600977402648716738632) (lf 5167947789) (lf 5167947789)) (lf 925807)) (node (node (lf 97317584773263) (lf 3506553) (lf 97317584773263) (lf 97317584773263)) (node (lf 12685090997) (lf 8265006123018195828766) (lf 12685090997) (lf 12685090997)) (node (lf 122610110881943) (lf 1144046255204073556) (lf 122610110881943) (lf 122610110881943)) (lf 136905775538359)) (node (node (lf 10671579283) (lf 7895909104260166680592) (lf 10671579283) (lf 10671579283)) (node (lf 103916399665309) (lf 8855446056262632734764) (lf 103916399665309) (lf 103916399665309)) (lf 15101321423) (lf 2089087)) (node (node (lf 87046201075363972919787536) (lf 9298086833846011674640) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421857) (lf 8265042165009354391606) (lf 106115691421857) (lf 106115691421857)) (lf 1108016365787996326) (lf 9482761497348356702400))))))
set_option maxRecDepth 524288 in
private def p529911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c446984e6d8966129c643470f8e1e34c2735c6170cfa1d8431b4e698e2a34c2733c5f3089539961118e638c3209926aec5ef1ab9354e2f88d529cc305cc295416782ce347a6a9c4951aa5397e189832104b50e8e1d18d249c03043c6988d1f064a1c5221cc4391a510fee303860f0ce1069e14182b91c01041e0838251020506760d3855103390fe600c8023013908ee1fc823b07f5397606b80d10051012602480670051396e18e82f08e2f174c2eb870e8e271c4c2ea87169cb3126c2ad85069caf177c23f8aa1850618e20b2c58f0b0e0592546c54f0a921e942fc87a2950f0cec3ec841484f709ec5438aa1076e2a32543c3b907762a1a13dcac315360f3c544417b82f605f413d4e55863e0bca729c24d04a60a4a728c24b04a20a4a727c41f0072026c2204e4d822e05f417b4e4b8c1e1a3432886570bb1345e0b28d1e998f331c66487c51989331e3e187c7198d1ece3d98d170f6a343a3d9c7c50f66344a724c1a901ca347472489b7016627ea724c0af015a2eb20b2c165003e05a2052c0a51a350ad615a8d1c9c8f06a40e281b91a3a348403080ed016d39162dd85b71c87018c1344e41884613ec34d84e09c7f045c08c85669c7b1a742ec4e3584fa18e2473c883107f240c45544018802349a3cac7951a5920b647988e69053205441646858d0a34b2406ce350d850d3e4068828869b0d3c1a685668903120468d4809907e07e4404884e8cdf19bc6964861902a218271dc5811c4538e642c890311a91b562b886d49c6f1a6c36e40e181c2347271ac88711b623a2719c56b0b5215542444deb9bd620ea38cc571091215843b9468f8d1e094c34446a38d461c62718c901110138be00380030c320a0413448cd901a233242ec80d10b938b62ee88c711c635343604345868a348a715c2a304d538a634b87270e21389e0d88d26851b0a346924e25920220ea07cc0f91a39388e2b585a89c431d8470fc2810c7910a627185e10851387634a871f0ddd386e30a8619029e348a6d0c6951b4138662f8848f0d02364a700c27d0506348c0388e009c2f19fc30b86429c2b001c001861b04cd039e1e783cb02a10396072801d01cd384e2ee8763050a063431e8e11810a383e4678e0d916a207a705c1ad0291382630c80070006099c703c6391c0b215c48088c6995711b423586788fd31fa43f98caa9c07380c14082b98572348a701c27d050a0a0468d8d2300ce380631082769437286c3808a0c9bff0a7415086730c42348a6fec31f06a20faa6fdc5951bf31a0c26648b18be2185c33f86469023204445847fb8ff634ca3fec7fd1a65373e6e788909bbb17c42478ddd1b1e112a6fbc901111937d641d89011095227e46d889e9be73624420472b8e5634aa411c901104537c603580289bdf14bc6f6c88d1bd7240445447958f2a349a6f4c8950b9220444614de7883e120403684749bcb183c2334de3904e37864798890905720ac45a88dc9bbf18e431a827d0eb60e926eec67f1b8d1c6618f87189bb7209c6ecc8f3107d375e0a68845902a21126eac7191a61374e08082db013937462f285eb04b5373e47988d69acf01ac1468d669b9b1d6c3ae839f080234ca6dac5f91b69372e1a88dc29b93107c2204dc788ee13426e2c007000609f430c82689b8701ac310827a9b8301ac13d48bd8d2a1774402c805117a17226dfc5ed0895210e40888429b7b34c42fc879b0e32175c33c4dbb902e36e648088569b6f20444154db58f3619e26d9c16f026d36c62ca87210a6135160b7810f1a8936be0b7810f09e205326d6c01f1b570c2c18682f51b531a8c6984da7861a05426d2c2d90209368e42c89031049368638f86f49b3f115c248844a9b3b00f424880b89b2f365c68f4d9b8b2a1c84294427984f2348a6ccc90310b104ee07c81bd043d04d62dd85b705420d0413540058276001409a472d821e05b409a440988123482251c72d1a61127e24f85550945365e0248d1c9b2b06241004813902a204a6c9c44b099a363e6c7888c9b230b840824d8f9202226262bcd8f1b2233943e18c569b231f043e38c5a9b1f33a467187c518b1363637c8d8b91ea362646d88929b0f09dc69143e987d2349a6c2c6d51a5d01360268d1e8b4f169c6904d8385a6360a6c0cd810992132c6484d8380a6031c0824d8193f213144f04d7f8ff614ec3fb4d7d805a020a6bdc8591af3240c4474347868e34926bbc0ef017135d601085f91ac535ce180830704b535c61f8875f06d535be13d8d229adb00bc6a8847f1ad7222c0438d69902a20820a7c071056a053a6b3c34504e5359614280869ac71a8c2ec4d6189ca04ca6afc4e5085d053e1a8827a8297052c005814e9abb088c30d85c88def00e40c48d1a8de71bcc2df86f69ab7107c21d85710ef535663ad84e70bba1afa6abc0ef08fa02226aac5f30922354e020844a9aa300bc23f85df0859353e2da85bd0c7935362dc85c30c79352e18e811302d5352613e82831a4601c41a382f90bae09e26a3c2230c360a8c1a0827f04c9350e35182f90646350a6a2c4f10291350e35182f905ee0c54181825a9a83185c33f8d349a7f09f41428d1b0072029269ec29d054e09dc0388d1c9a77186c151864c9a730d3403a82789a6f0a8c1a0826481130a140c78085810a000c04440bd835e02ee05d8009017934d62ef84790c69) (ReplayFast.packedGroup 6 0xffe6928d2107fe349a10ac2151a410de61bc8d248fbb1f7469947f38fe634ca3f5c7eb1a651f963f28d328437086c690421f843e348210ec21d1a4108861108d208433086469047e18ffe34ca3c7cd331a5a1e3c698476f9a661dbc69246858d0a34ca3eac7d51a65169e69985a71a551e763f08d32881f34cc690840f1a491c9e6998d310e4e34ba39bcd331a561cdc697476b9a661dac697473b9a661cec69547919a4e34cc3c88d30894734cc2518d2a881334cc2048d26880334cc2008d2487c30f8469340e981d2347227ecd3109fa34aa3c9cd330f2634b23cccd2d0f3234c227fcd2b09fe347a0ddcd210376347a0e3cd1f038e3472282cd1f0a0a34c22d0cd2d0f3a349a0e4cd27039234722cfcd2b0b4234820dfcd21037e3472243cd330b3e34aa212c42500f2121a286c13d0dc2144c286477d8f561aa41ae877c8ef31eac1ae87788ef70d74354877a841f083c690421184223482065c0cb1a3903160628d1c818f031c68e420984123482084c1d701520422085c07903ae042a083c1d700f202a40834103815201e40eb8102820b02a403c81049b2302a403c8d909b0701e46c140fd9a4203f468e4095812a346a060c0c11a39030e0618d1c9aff34cc6bf8d2a87cb0f9469343eb87d6349a0d1c07906ba075c0d1435b86ba0e9c12e835a834b01e41ae81a483430d740eb81a08ccf199c696465b8cb634b232bc6571a59125e69684971a39126669684991a3919b63368d2c81bb037468e465f8cbe34b2335c66b1a591276054849c894302a432084a081b3036468e449b8c82126a066c0cd1a3903260648d1c81a7034c68e40cf819e347206dc0db1a39038e0718d1c87cf0f9c69346718ce234b233ac6751a5919e633c8d2c8cef19dc69640e581ca3472139c2731a4509d613a8d228e271c4c698470d8e1a34c237fc6ff1a611c0e3818d308e171c2c6984315862a34c20acc1591a3d057e0af8d1e86230c4469343199a620c64693431d9a4e0c7468f431b8636349a191c3231a61055e0ab8d1e87bb0f7469347f78fee34ca07bcd1d01ee346a09dcd211a3a349c09d8d1a837b349c69081bd1a390afe6938d2d057e3472025c04b1a3901160228d1c86570e9c370813d0655104669984111a41101e69984071a4d101669084051a4d1036692840d1a410abe69682af1a3903fe69080ff1a390ab669382ad1a59040669081011a3503ee68d80fb1a390aa669182a91a391fe63fc8d328daf1b5c69746dd8dba34ba36fc6df1a5d1b6636c8d2e87430e84692439f873e34926d2c0a900f23692136c26d1a4502460488d1a851f34941478d1a850f348c1438d248513348c1448d1a852334941488d1a8517348c1458d1a85270d7412e82928d9b1b34697430386063492182cd25060a34ba6b9cd731a5d0e061c08d24872f0e5c6924399873234921c5c38b1a490c261ae86a906110dfe1bf8d24872b0e546924389871234921bec37d1a49102e690840b1a49100e69084031a4d03e669080f91a35080e1018d20832f349468d81971a4114fe29f8d2a82c3058468f416382c6347a0b4c1691a3d1d0628986a90dc21d026a1cd311a863492233c51308cd1196212846488c3144c212846088d3144c21284688a7b14f46954d5b86ba34a43548d5a8a8b151469545418a8234aa21ec43d1a5110ee21d8d28887f10fc69445f78bee34c22fccd2d0bf234c22fec5fd1a6117ee2fd8d2c8d2f34bc34b8d308f3734c4693879b1a5935d66968d751a61140668f8d310a0234aa194cd1f1a4e0ca4698472b9a5e1cac69843498692349217fc2ff1a490c4e1898d1e868f0d1c691431f9a620c7c69343439a4a0d0c6934d4b9a4e352c68f46738ce634b2241cd290906346a240c4811a51022e0458d1a8137026c68d448980f21222245c42500f2122a04cc0991a35023e0478d1a890b10942424433886634a214dc07906ba0a6a14cc07904ba0d7414c429780f20d7412e82968f4f1eac32086e1074e1e9a2ffc6410dc217fa24fc0a90c82127a027c13d0152013a231c513084a118a138c2711a4534e66928d391a450d4669183511a4d053e6918d27029e34721a2cd25068a349a311c6231a450ad669382b51a450a36691828d1a350ade6938d2d056e348a310cd230c4234b2137c26f1a4501c668e80711a4500d601a8d28886b10d469446f78dee34a22f3cd2f0bce34a220fc41f1a511a7634e8019067e0d0417b83051a493a863c38d3a9d3f0cd410f4e31808611546a2842f107738c441d4277802e188413b4e7f821e051c73f81329d3b0bec17e8e9b85ee3a6634e8d2e9d2f043c0d6816d028d3a562f984f5089d3a4e2f787870c8934de1118d369d230a7406fc0df1a390c9668f83251a613a3e18a832304b520e6199830884ef0aac13b4815902a20e2746c2fb05e91c56698871b0e293a2e021816682d705ac68f4e89885e3a1422347f58fea34ca743c42f08963a166fb88808a87150c6954e8381d602ea1aac3551a4d3a060878133029a39fe71288309cfb00fc087816d1cf706ac0a44e27853a0adc71380ba9cf317bc70b4df988f237e273bc6090d06324a73ac10f008613d4705c16d1c1522c624788b09c5338a469843a5874a3492710c6191c410c9e1f981ad03f50c5e193831704b539ce30b867d0c6939c648088009cdf1d841fa8ac08e23)) (q (ReplayFast.packedGroup 6 0x234049843d08f22d4a27bc7ed16be0cc456f87db16c615ec3f38b610e8e197c3c483e71212241445c8907114e23ec27b8b510c061c9435a876306fe2d0a27bc57b0a6a2d5c5ac84d902821b9427b4d2f8afe28dc56f81d9151e15bc0ea81dd0cfe1e545b18d2f09762d4429a853b16b234ac5af4d2f951e26745a980931a5b11ac2444d2b82821b94691c3291a2d3486235849a8d3b1a7469748399d3e348213bcd2304ee34b2354ce8f1a610d761ae86a91071347e72f8d1e9a5334b47138d229a4f349c72d8d1e82f705ec6914d1b9a623954693416582ca347a1fdc3fb1a591c5e38b8d30951b346c7278d288f5734bc6958e411a3d0e9e3d583a71519347668f8e471a4d09761ae825d1ca51b8612e835d1ca10c5e69383171a3d190672e8d1c8093347c68e80491a350fe61fc8d1a834f34b40d38d1c8a27144c32086e11cb12a1e1ae83a7150d380e71e8d2e9ac7358c6984d339a5e38a46994dff9a4e386c68e40798a2601e43d58e328e3301e435487ab0e3137f63d585131c7537c628987ab1c451b5636a8d2e9a4b38dc69746a39a621a8c693434d9a460d346924cab995634b26f2c5131bc9379e6948de71a3536f66938dbd1a591fa63f48d329ba734846e98d1a9b9337246944ddf9a4637c468d4a1b943634c26e8cdd11a51373668e8e031a5936d66938d311b6a34b26e5cdff1a59370e6938d311bfa348a6e0cd271a4634b46e58d1a9acf348c6968dc31a3535266918dc11a351e8e6928d231a36359c69345b39bbe34922d8cd271b9a34920ebc51303ae1eac2d94207840e3482105c20b1a4106e66908d270372347a0e2cd1f1a4e071468e415382a6347a0dbcd211a3e06dc68e45af8f56075c2d745a98a261eac2d445ad8f56075c28985ac8b57075c28987ab0b61073e3d586e1074e1e8a09ec1d7027a0e9c0e741d58a26075c2d540a9827a0e9c05481d4839b075c09e80a90399074e0eb813d074e02a40e945a59a56169469045a39a56168c6994217842e34823edc7db1a651f4e3e98d328f431eac32083a70dc21e823d4c641074e1b843d447a58f5619041d387a48f3f1eac32086e10f3d070668f81c11a39070e69381c31a3906ce69081b31a3d06d669081b51a391e2e698878b1a651e36699878d1a591e5e69687971a6101de03b8d2280eb01d4691406980d2346a039c0731a3901be0378d1c80db01b468d434b869634921acc3591a450d5e1ab8d2286a70d4c693465d8cba34b2334c6691a59035e06b8d1c81a3034468e40d581aa3472281cd310a06347a0aec15d1a3d13e669584f91a611c263848d308e031c0469845118dc204f428845378a6e34aa29ac5351a5513ee69584fb1a3d056e0ad8d1e8a0f144c37085068a171b84289813d0a15142609e85130a11143e289813d0dc2143a1f1c3e31a4d1d1628986a90f561d1239fc7ab0dc21aa439f47438f561b8428987428faf1f5c69947e38fc634ca3f6c7ed1a651c163828d308e0f1c1c69846fd8dfa34c237dc6fb1a6114ee29d8d2a8a7314e469546998d3234ba34dc69b1a5d1b463688d2e8d971b2c697473d9a661cf469547339a561ccc698472f9a621cbc6994301860234ba39ccd2f0e7234aa183c3071a5d00de01b8d1a807700ec69442c3874e097432082c285830e9c054825d05810b1632083a704ba02a416241919a42064468d41939a4a064c6904383870634920cccd210332346a0cdcd250336346a0cacd25032a346a3f3c7e71a651d9e69287671a651dde3d586a906ba1dda3b4cd250ed234ba3b2cd330eca34ba364c6c91a5d0e1e1c38d248edb3494699876d1a5d1dc669787711a490e6e1cd8d24870b0e1469240a7814e346a051c0a31a35027604e8d1a8143028468d415582aa347a08ac1151a3d04460888d1e8227044c68f439d873a349236dc6db1a5d07460eb80a9074e07420e5c1d7027a02a41d381ca833f01e40eb819e833b01e41ae81d703390c861908d1e8567348c1598d2c8563348c1588d1c857b34b415e8d1c8577349c15d8d2c8e6334ac3988d308e6b34cc39a8d2e8e5334bc3948d30806700cc68d4047808e347a22fcd2b08be34a222ecd2b08ba34a2350c6a11a611a7e34f8d308cab1954696468b8f561904345468f8f56190434746918f561a4221bc4371a511b3e3678d2e8da71b4c69745e38bc634ba2f4c5e91a5d17ae2f58d288bcb1794694409f813e346a220c4411a51024e0498d1a811b023468d4097812e346a035cd2300d6346a01ccd290072346a033cd1d00ce346a2fac5f51a59196632c8d2c8d0f34b43438d32855734b41558d22857334b415c8d1c8f2b1e5469946538ca634b2328c6511a59193e3278d2c9a7f34fc6944d3d9a7a348a3ffcd251a923472344c7ab0c821a22346c6410d190a5603c825d05291dce3d586a90ee51dd63d5835d0d521dd2332c6651a59198e3318d2c8cc31984696461f8c3e34b230ec61d1a5918963128d22883b1eac1ae81d708390e3e1c78d2487230e44692437786ee349220dc7ab03ae0e9c20d47ef8fde34ca3f8c7f11a650e361c68d2486eb0dd469244158f560e9c1ae8414840b0814690420d841a34821efc3df1a4d1f7e3ef8d328fb31f64699437b86f63492209c1d7074e0d7420944178f56075c1d3835d082d10663d583a706ba075c20c439387263492109c2131a41) (ReplayFast.packedGroup 6 0x20bc21a8433093a126c0de80dd01a6194432d8b37005217645b183c509be2d2c3aa8566905f15cc24246778d32159a301c49b0cad040e235848d0b26040c06385850b1a2d64300cadf028215a6089816282071274081452191e613ae442842c82eb193c2ec416982c60b9c0b440f596ba24bc0b7817509ee03d441788e1109213ac5ad857d16ae148429184e7024a04a42728b5116be2a3c5a182110ade1b444ce8d2b086a16a425b872716aa11ac24e850709ba122402444f796b20b3628b8b5681eb2d745ab851f0a46139c092812916b62d7c5478b430afa08442b786d1133a34ac16684b716aa11ac24e848901e913ae33b81768663148c5ab41d99b2e012c195415385da00a2093cb5b09662d742468477011a031c10d81870ae6021440b890110ae049c2448b6315be2d44307892d00e603a414e868d057e0ae41e38e62824f2d442598b5d0c1e1234063848900e603a4346865c8207023407c8b5508d6033410d857309110236093899d0206016c5a8808d16b6078425c84ad15be2d4c5aa80cd0b1a13da046c127133a040c02d8b51011a2d742758601095e15a2046c127133a040c02d8b51011a2d542528b530ad6110c5ac81530afa16ba0a9c127133a040c02d8b51011a2d542528b530ad605cc0a9844316b22d5c07b8057125e1fb43f38b5f16c21acc24585e70c55054e2488b54811b049c4ce810300b6015c2bf808d09ee109a093c0c7125e079c0ee81f101e203cc5478adf16b6019c2b7858302e616bc0938b51097a13242588b5316ba2d5404b87db01ba00a45b18b3702da07140a983cb1689040e08181d916b607840f58adf151e03345aa84a709662d4c5ae833101250766081860105c2042c3018b53011a2d542528b5102e6049a046c6010afe03340678adf166e0764547856f0b5e02343ed83cf16c5180e03380c7125e023c049817300522a3c09381d916a22b7c0668b5508862d640b681548c032d74275856b02e6049c5a884af16aa15fc06680cf0b5e2b7c59b8d2f03b20f0c5478b4b012605f40cf44eb96ba2d4c69584a9097615b45aa8b510afe1802081c10702120b841698b5d166e040c5ad8d310b0613ac5a98d2b097615b45a8860183aa049a275c5830ad607540938b51095e13dc5aa410383d612fc547809316a5031e2758b5b1c522d4402a80c703e207840f5899d15be2a3c06281030212024c1708b53097e2d72063ce2916a201542758b5b018e365c301899d0c02132c392c4650c1e2d72301c0c71b2e12445aa84eb0c0611ac713849d0b1a086a301c72516be031c6cb849116aa127c7148b5100aa13ac5ad801d002a2d4c25f8b5d1b22196c328865f014a2d8c59b8d8704060a841f4815f0c051c9671180c71b2e12445aa804d1c522d4402a84eb16b6005449786110a721c9423286010406345c19b8e2716a6110425f8dd105c22d72713c46b0ae61224049460189222d545ad899d043e130407781bb16a608d6240849c818f13ac5ad80c7168a050c09f8b5915be16243928203133a12d42608b5516a613dc06c40c79c522d4402a84eb16b6007449782351c4e2b7c10f821b02822d6402780c9018e03e45aa84a7091e2d4c2b984890aaa1802713c2351c522d442758b5b1c662d5425a8e269c67015402780d89c5313ac5ad84c7097212b4262899d16a62d545ae80530192364404987249c4f267410187249007200c0094d79802635e44014e2389d6386e5ad86778a3e2d5a33ac6770ba619d2695cb5d16a618b45b048ff8f2607443ca44eb91fe34ac02984eb020e042417082d316ba2cdc69885830e4a15bc04981d516a6049c25d8b509a632b7c0d781d901662a3c5aa856f0afe16bc69748ff9a5623fc5ac8d97018a050456f4d2b89d626740f381dd151e2b7c2b7858301e2075406c812716aa12c45a848ff89d605b400a88ff0a6a109c39284eb1b2e056c56f81dd133a041c049442796a22d5c4978b53084e10ea47fc57d09d605c40ad8adf03b22a3c453c56f03a913ae45284eb1b2e05bc4538b59114a267400a892f0b4e169429b853516ae1c945af8b5108a612c4315843b16aa179c23586b309122d843be8196914f22942758d9702822b7c1038724914b0844392ca8f0dd304945ab462b8a6a10fa300c55b0c3e144423a85f90e1a32aa275c01d002a267427580ef15be0284057856996aa15fc27bc46b093913ae00e8015040e082c4ce80ef0139136601182f886630b8408542e985c20422093c4510a6a14ec4538b57146e2d7c09384f705d22d8435989090b0216bc2b78125151d0ba65af856d0b5e155c2c0858312122b7c35c877703b22d0c1cc8a8e824f14ec51b8451114e14d45ae868316be2d74300833116b22d5c26c892d05d21c9447f88b9114a24243e9878f16c21ba437185690c4e18b431584eb0b92049c461842d111322d4444490996be2d645b186e50bf21a5c38742e996be2d6435986b916c22d0c3e98b630dca1c4c2fc82e90e1d229e5a88a370a7614d4453867f16b923ee021844a914f183c27b868b05c226740f381dd151e2b7c2b785830b5d13de5af8b5916ae1f9c3ed8b6116c61acc37286970e1e172c6c2408d95be15fc0ee81d91a5e26745478b5d0ade1f6c3f681d516c62d7c27b8603011a14d45a8408d88a20232301cadf1a562d62046c2e1125e1a3412c86090216))) (q (q (ReplayFast.packedGroup 6 0x3b9e74c82230c3234c419f8341060a0bda772c18303a13b8e0dc8d169dc30aac49740bd81e202f276fc2db0d213b7619f82f89db703c476cc1ab016d376e6ed81509b830adc6e04ed785f60bf41a182f09dab1e541f34ed38d4e1382768c3550d4a0be2767c29d054201ac6c34ecd868e09d2765c18901013b2608981669c0b099c70286369d8f01c413e82851d8b0d1c13944eb91e600c42754ec385f61b72760c6d509113a8e34b877f0f0a3a8a75fc6210bb13af64408ebb9202234a5a8c47b01de12347548d510d062d4275ccdf108813ade1468d869d6b0a3413c4eb382de29f2758c2d50d153abe2bf8df09d5b2374450c8b511413aae1508bba9d531a5c3938ea78f1e1c3a752c6970cb61a44751c7270e1d3a7e0d884790d062e9458982a10152060c6a44e8f85220a3c3544e718ace38fc2704e63807e06c40a34e5d80ca397272fc05f00d6397615080be9cb737442ec4e4780c2391a72cc0eb01e2395603380a09ca703ac077819707f1394601c8dde9c9f18646984e4781de02da720c56b03a938f610f859702e228b452681e312dd38ee176827896a3220c5a884d09c6f1d747394e298bc238a2325c2a70d021e14324c6490b7a192a719c06b0c42359c13c82cf05161aa2714c03109d210ba713c071005124be0358d87051224ba711c1bd043d386e0e2816a9b8b36a474648bb894622ea41fc83f106534c603282a104d5203627480310bc220342174d2f91e62212696c483014934ae6e2828c96bf13a401885e1026e10bc5aec887106d2d662c680d3030207425abc4cf16a2220a5aacb5111912d4e47e847b16972d2c4414b519206226a5a5c903168b226c2664b438c360a941354adf802639c44404a8f84d228de6dc888091fb11ec47e492f8516096a496c29d067e09f4132826c92130adc338490588120f92405c80b002523f6017842c910f236c44348e1832e028a462c75d199522ee6d48e68914b241c482485789461e44389484788120fa2417c4f100861122392c5f708cd1bf62f386da8dd31c6c2a2469b836e087a34cc5710ee519de2a9850e8c0721841334601920222ec2e4452780de0382291c5cb0b9a19ba053c6670cc21762051c0a3002e029a27bc1b702d5118e46285c8884f23f442343318086113a166c571091105a632d87f8824f03240618028818f1a6c33b409780720122046c015003a0272028c097024e2d6c028856b011a11ac242408d824e2d6c3008b55011a049c5ad8097146e031c4ce8603096e2d740b484f70a762d5c24784e91212124432e806701c505a62318534811b025c2298b5080a32d4c374809716a611ec0938b5b146e023406380510a4e2d645ab8125151e081c56f814102c6006401180a0824f28dc0b4899d084e28dc0b4899d012e02344178b5510ae12cc02d8724812f28dc0938e1b146e02340938699059a2d4c255809716a90b361668b5900a215f45aa8df1096e0cc45ae442796a6149c3744169898212d45a9882f16a9049e0938039146e02340b48b5900a22d542918b5b0a6a2d4421384b111c1148e0288b55146e023425384b511c22d4a0b4ca370a4605a45ad882f16a6149c260899c82d32d5c51b808d09da031c0928a8f040e2b7c094814102d22d0a291c127146e02340638b550a46169c3418b5d0c0226742588b5108ba1244348806705aa038a300ca37011a2292291c127146e02345ad84b5133a124407c4127946e023437e8b53024e24b45ad4127946e0234452812716b2148c51b808d018e26740778b57024a2a3c1038adf01c205045a541278dfa2d4c2918b55146e0234093857d133a12c425b8b5116ba180429a46fd8a461ba651b808d16aa129c5ad84ab0d3322944ce45238a4628dc417846b02062d6a301c47b16a626745aa84b516b615ac24546019be20cc2293ca37011a031c0288b590dd2080c300409780a22d641668a3680a3014404b852388fa2d4a04bc05108d6025c5a281038ad6122204bcd2b02062d5c2c2846b093610cc04b892f0c0619442ec8a3709b6148c28386fd16bd040e04b845716a1014669580390206161402880a101eb019c239849c80a334ac07a848300a22d4207ac0970b0a040c4ce84c709922d6c5ae8df10fda2d7c2938a3680a334ac23580970b0a040c6978433093a2d5c033809d0322139c02884670c222d7c2918a3680a31614497825100a201540148a3709ba03d42b386991c9534ae04b846388b62d44230c46104b2118a04bc1031a5e26746958b5b0a6a169c2d28b51097a2d4c23586e91a5a025c0cb8485125e18ac3b085e70efa2d82696c1031a5e34ac5ad85a5133a14d45a884bd1a5a2d4a695c103133a13046954103820634be0468a369a572d4c4178a36820716144978a37114a2d6c5a2810305c22d4c25c8b5100b6183c6f284650a7234ac24e8d91093e15842a684730072196c05284410d221fe40cb877b0bcd34ae5ad8a3702062d4c23e80f896c706dc06f8b4b8046058a5a2cb5b16ba12fc5a984cb133a040c51b492d905e2d5425a88e1933a049e51b885700b611445aa80eb114a2d6c2598b5d05c22d5c0928a8f0126080c0828126914b0844374ca8f0dd228da198c7ed06622d7a42bcb5516a212b44528b5a90931824348482f8b26040c4ce81f1044215cc10f858d02f211ac063892f098e132c5a88b5d0c06) (ReplayFast.packedGroup 6 0x3d863108f5f85723ada11cc5fb047139862cb8e609ebb010c6d74f379b2e071415f80de8277127c09d4f038bce107c01c84409687044c74c822300ca3b9c5a1831d1db9369e0d88da69a97185c781472584462d0a344c7911e71144e13e828100d6028209dce990d1238ac289846b08c2126c20f85e7086a15242c2858b0912019c09d87270e261b6c38782e70e4a0154014413b88d6126c2a484890afe19fc23b85f1091a11442778447111a224448088f31132235c2668e790b2e1e1c204813a8a2738ac34485f1091a11446a584ed0b0a111c44688931202236c43288410a261c9c79b8f5f064a044c7ae4269844609a27aece9905ea0c142f3841f08823d746c24f5f8bce107c74c80430a1236bc08c830b0db611046c283051ebb00e43ad8285031e3b4a79bc48d08a213b42ef84e500623a22289cd4b0b0a144c3444ed385ea0be417d833f06e1352e3448d4b1da6179c20f844100b2379433f8f369eb33a646c24ed388c21a22211c4231da5352e715868908c2107c2f38f5d0eda110424684510be21a242778447112223cc46b8e99002a00ac00c8039031e3d646a587871c2d3d76344848d08a217c4277844708c2179c20f889311b623d444888f311ae2234480886509de185c74c85f108821b746c280150056006401c82fb060a1c6c142818f1eb2352c3c386f30c9a0ec41de83689eb703e404f4f239b2e0c740e281609c571a2474c8e2b1e453d6644988db108222344808831008605bc0878daf02620c2c7464f57822605827a2c3250226365c7a3816a9e6f179c20f8441002a006479b832502cd3cde278816f14e93c9e0878f449e47118420f8f230b0a126c2ad847108e6142479b81131b2e00a2791cf271e6a3c8c2788f33864a207a793c60f1e4e1a2a715c6890be2123422887210f0213bc2238891112623cc46d88d711ea1bbc2e18d378cfa190a40fc1131b2e059a344ce990d121cdc40f83050eda1b6240fc6890e6e3a642f8848d08a2207c27685850a6a111c4468891120223cc46388d70c2e17c4246867f0936385c210846b0efe34dc2f384411b0a00e43ad847d050a18ea69bce2b1a821d6c3fa481f8d12207c7a886170e6e3a642f8848d08a219fc7968f33083e117422f85e71e321b6c6c285fd06021d6c3b58f57088211ac24d84890b16019c389832505ce010c014844b01b6223c49789030502216469b4f57807211f4142863b118e24044468f549e6738ac799846b093615242424f51863e215a40fc6890e6e207c235849b0afe3d427a5c3e705ca0fa2664cd971a95207e30b86890e6e3a642f8848d08a219fc664841f0bce11046c2802b00721d6c0c7847d050a18ec46388cf120222d4446881f089600240434cc9999238ae3078f4b0d19332623c85df0cfe185c2f8848d08a233244a78e2b088e3bd6446890111023572715c6e30dca3bd42e448bf830e027a344ce990be212342288689060a185c33e88bf0c861e043c283431a3522fe2f888d711aa23cc481889110b2112c223803d0012003402184ed0226352c17b833f1c560d1a344ce99117e11742f38f5708d6126c2a485570b0a16342c586890e563d3e3bc8d848d131a247a74f57917e11743448f569027204c0094f579d3222fc2f38f570e56361420f84410072063c340847d158e15d40d285650ef13d5e45f841f0bce110401c848d0f021a0430b87611cf211f414288d50c76232648188c89eab112c7a6c03d00860c9476448bf9e9a22fc235849b0afe16142c6858b1e9e1cac29f4f4f8d021e0468584f51e63044c6cb8162917f3d3424684511e9e1d6c30b867d0bbe22fc3958f309ea71dfc3c288d3863e1c4a45fc5f10f02190c46b88d311e6240444888bf1216112c223803d001a010c2768d4b0b920fc437187ca9e9b183c7a64353863e0d4c17c4ef39de617227a8c5850a7d3d3e7a7860f0d113d3e3b0867d08f2332a7a6c68b1e9709442324f49836e106c0e24f4781a600a27a2c0431af220ba7a1c25504ae11a27a0c25104a611a279fc1110ace1386211811509c13cf621184e09e771dfc3264f3986521c4a088cd97038204440b14ef59dea190a79bc461083e016479784669e6b15fc24d854d0b513cce3958f2d0cfe1a5c22884790bbe2544797846500b2016c4f78a610a7e12342c9857f0b4e168c5a9849b03de39640f38563189a2b1c0d0838e9e6319fc2f88479199214843db87b11a82385c75d88c68a43177c23c8df91b26227400085209e5f182c2fb85d89e5b11c438b858b09353cae24d85610f493ca61858e689e4f09446f24f2586161bd2791c6810b2a3402790c1b702c53c7e089831d1e3b0d4417c4f1b807200a278cc5e71c053c5e0d483e49e2b0d441394f138bbe11e46aec031085934ee3c385ef1aba3bd469d4d4b838a352a788c4e702de14ba787ce991c7e138417c83530acd3c3648088ee9ce33a6471f8e7106a60bda738ce991ce13c2e2cb81710a613c2639b8d849e0f01c46c34871920221c2782c5ef1e071a043c086429e031d4c3d44eff87fe0f9a77ec02301bd180e30b829d056a191c03182830c06237a77dc4010ff53be616c810a9def10243fe4ef591ae3bce47988be9de301840404eef9136206648188189ddb00e42f3848308813bae3ca83e482d305a43f045338b2e05cc29948478f2a211a774cdb911c5)) (q (ReplayFast.packedGroup 6 0x3bb274fc3051d321b6a725c66d06460c544974be78bf20c7c5f3488d888204ec2fc8e990e561dc41fd8041091a1144789849d1d722a3c440842108e211cc4808f2f111a1194224805500b213b4014870f1d523a94089879b0cda3a7a448c34710b301ac75a43d385ee0bd419f830b07a50ace15982ab04b51ce674c83010e721b6a220c3fb08a2123402085f3089622444798827111e240c42c888d1202231c44088651d3204ec789841f0bce00e422e845f014e110423b846b093a15fc7b587371b0a1b6c3ad876d1eee1ff43438e4a9eef0c0417d848d1eee174c2fd866b1ae624bc2088407054202f27bbc3ed1d32380c75f861500ca0a0431e8373026a062c2044f6b87f6114424680410be6112c446890111023c4c01c841f0bce1104235849d0b1a16142bf85571d3204ec053845d1dda22643418dc701d603c47b587790ec2087c7bb8f7985be1a427bbcd091a3213d43c18f6f863a345a7b5c19704313d3e2cd83f504011fd63fa87f90cf6103c07884d09e9711ac24e8f0f8a92122277ac67b0fe93b4e27a814c9d7311ac242854909390ab6156825a9b5f31dc63887c118f533de2808e68921317e43cd890897cf1e6c38848938c1e1a423b8c5850b161c3a3a1c2b70f451746308874289d701ac13c43fb8276123422883fb0d2e17e4275841f0bce029c2e88ea91a6613b418583250086112444988db108236bc228813b07f617e42e88ea909da123434b84eb083e179c0538d33064a010c224889311b62104191831f06161c9c78c865108ba117c78785351d2e35cc20887fc8ba304ec275841f07f617e478c86510bce126434185d1060a3c3c2ca87710c22119c02c8eb911df29f45f3812919ed1dc62f38ed28ba304ec34184eb083e0fec2fc8f190ca2187434b85e7014e3afc24c8dcd0ba216543b8861108ce016437088ee8ee31a5c38b8711064a14242a58f4e8ba304ec6e684eb083e0fec2fc8f190c3a1a5c2f380a71d7e1cac4108f0f0e221de418382e5063e3bb436a834108fa0a645a644eb82760fec2fc848d08a211842ef847909d63aa4276850100863bd422444eb87f604ec230872b08f2177c34b84510d0613ac73883050ee2174436d47718276177c23c868308a213ac738830507f6118439586970932125c787860b08ca015402c86d90eb61da43b886351c7e18647134f0f87f61cac769c6970db539c66e68e438ec218fa275c4790bbe13ac4654a8f84a23daa49fc02302c123be75c8b7e910b1d343bc48218bce1a5c3958d84903b15c43bc450f84aa095c23243fb8276126424b848d08a217cc74c83fb060a143c410811305ee0cfc1a383490696088c30c881d09de111c447890310b2025c0d38e42812f107c04b481d8bce2072410ce990276143c1fd83050be6126424b848d08a2010c27a844b1126236c42088f5104236bc185830d06860bca410c5e7060a3a6441087710db920862f3841f060a3a6436d86dd0a721da4738830d1ee5143e1fd83051d3204ec24c8497091a114423084790a1e044c17b833f068e0d241a582230c3220747bd81a71aa2018c547481d8f561b743b885668a1f177c7bb43fb8be604ec24684511b9a0fec23e850f1b2e20742778447111a240440b802d031e022404380eb01e6017c03181b70572037a40ec50f022604ec1fd847d110a179c6e68e990be61234228818f1ee2207427685350a72111c6c286db111a1d6c17d8901102e21940448ed306e603ac079815d07da087a40ec18f022611f46e68e990be624fc40b8821103a240443c88db11de23444358f0f0eb63534769830b1e960bec36d871b0e6e1bc63c186f09e97365c1b9816307de06da787c6dd1b0a0bec39b876107e20dca49fc18f005a365c23e8dcd0112021c07580f300c60ae45b1450f82760fec23e88851b9a17cc2468451008613d4225888d1126240446d881710ca226442088f50a1e37ec0448daf1a8a03cc185830d03520afc423450f8bce3a64016818f010e017c0318621029e0ae46b7830d1ee6361436d875b05ca0bac76943fb910a107c01c83fb022601221fdce99027622142f3841f014e17cc24c8497091a114402184f508962234449890111b62194463884111ea24fc2878daf061a010c0338daf0616107c77682bf1eda3dbc2338f0f0c3a0fea49fc4f5008600e42f3841f1b9a3a642f9845d08be110423b810f127e0c340a88f731b0a1b6c3ad82fb1a9a1be41dd83c706d524fe23b84f50086019c6e68e99057e37fc7b6893f0052012c54a87370db635cc2038f4a952b1d84341863a927f13d4033801f0232037c28880f9012602540c58a94910b04ec6e685f3091a11444428d5111022404446844b0012063c6b64885827611e42ef85f30932125c24684511eee00c421688811202223422384ed1992044c7bd85df08a211e42308031085a221447988cb00ce37343d58f79127d3dee2e8860b009201642324f7988f2177c3ad863d0c7e185430c8683057235bc3b5876506ae159a7bbc5f300863bd42254f758086043c6bc844a927f365c08984611d321b746c283010a72184439b853b08ca0fc40b1825100b206dc7a480490b3624fa7b9c71b0e6e1e0c3794f7182263c8a7b7c05500b6037a7b6c10f035206f40b681489ec718847b14f6b84a611927b4c8db10393d9e0c68f6581e602127b1c2b91add) (q (ReplayFast.packedGroup 6 0x3f0600480809f7f11542178fbd91ce14ba7ddc5d71add3ee6310814e9f6f113c6f180b69f6b206403f48899112233a7d9c4f11f630c946ea4faf8ec61afa0e9c5010d11072e0e9855903953eb639d86129f57088c30c86009f53088c30c8e1f1f4f3bcc4654e1f8c32387a7d2c86f11a13e8e20a8c469f43221c4748d2f11961d8c6a686c49f3f06dc0704f9d9d0a11327cdc30d035a05427ccc74d0ada1dda7cbcde31aa53e563bb8b04885311e422d84289f27173433c4f9180ce03827c7c8411b12113a7c6c4770a253e2e6c5844c8efb151429e871b09da1b043be844e9f0f123c2298f869f130afc07244eb8c4213aa44ac5570aba14423bec89511d51dd63be854f0ee93e1e23c8c7f0ec6325c2b884850ac21dea7c2c4811bce173421e4f838556361a7c0c687055e19ca765c67905aa19ba745c67b0d061e3c2914dfb857219ec3394dc589461e3c3888679055e1aa2005c48d08a204ec005880d0086044c0208009007a178401784e9085e222c6b488811bee11ec48381b702c2058c19284ed1efd241e0798eca91b30c94745480d8bc200bc274842f110237dc22584490bda16fc2f885f309da36a46fd880d00c618840308906901b1784274842f110237dc22585f31b5217042df85ed1116204c46c810d021e1c6c1928dc51019241e02f8063120d3dfe2f984469efb13b47bdc1b71a2d3dde28083251a2d1fd603080ed0fe93b6603080ed1db13dce19f826a9edb03b40e881af13193dae3c786708d43159c3508f3e9ea709f46c34f21856a35ba746c4ed088d002e230800a9cf705c473d400b82761784228848d001600c4274842f1102221c6fb88e91e4214046d48113064a3a347a985f91d4e39a43ae871b0d8d3d4e2f88d530896365c7454f278c2e1932790c4510276178401884e9085e34bc46588811bee002c24680431d0e11246df85bd0be213b46d48ea71d571d7469ac6831a693a9e3c784a30e1d38060b681329bf7178401884e9085e221c47482fd101a1b1438d875f1d4d369e02d81089b4717e43cd8be70a721a8a6bdc0b916a3368c1334a3b8be2185c480cde9089523ce2fc869f0f2e1c3a005c13b0bc2114424685f30d2a00c4274842f1d0e3a24444803d00160034020804309da203c03381130c2a23cc4808619120f0ae4481c3471add24062f0803109d210bc445881505fa04e40c58f2091e704ec2f086950be6114401884e9085e22242468e87001a185c40748e58446186440248db86b20be23fac1af016d11b602084f51b4d04ee228848d02760fec74c8041026a01843fa85f908da107c2f38eb5014e3afc30a8223050600b446d8f2702260c9417c8dd5067e13b41348d7b0891236e09d87f50bf211b475a861f1d320fec3958771093923666fb844b089217042768e01100111b609d87f50bf204d41fd804108a21234230846d089213b45a8488d8bce00646e447f58fea123422883fb008217cc2258df71132223c40c81351d3204ec23080ef083e179c053847d1bf6134426780890cf6164c2cb876d081e1fea3fac48d08a20fec02085f3089611b66fb8899111e20641fd81351d3204ec228848d01de11b420f85e7014e11f426884cf01121a0c2c9876d0e6e1fd2236c88f110611446a84441831e020209ac13b026a17e42208e9907f6118420f85e71d6a029c75f861f0ca2199424e85850afe3aa435186830b2a3aaa09ac46d0bce123422883fb0082110427784491bee226474c88d908ee37ec09a83050eda1b7209ac3fb11b211ac24e857f0b1a16142368039083e12342288041088213bc2248df71152225c422813b026a1844446846700aa236c6e08ddf10f2044a46dc2810dc228ec28f8b7c826b0fec46c846b093a15fc24684510882010427784491bee226423b8dfb08da04ec2f38e99083e029c01c888f1192219c6cc86db1b0a0bec3ad81351d7e181c33584671ace01541758dde826b0a0430c863d0c7604d433d87fd07da10240c5837291b311b478148c38bce372245ac33f0686393c1a3488d88a21c6c308852f08ce05bc02a856890f306c46a2446d88c2110674c83fb0276110439585f90ee222342f380391d6a12742368dc890ef21e443b486f90f221ba42ac87910a9004e45a801290a722d44294895916a22522e4c8db0b91202e46d880a9183236c46c480791e6201a456c8f3115920d647988349007240c40148b992062392441c9031105219e48188669067240c41948019202200245bc8b9116d218e48388628b9323042e4480f91861722009c80f0025201e40380129003200400946038c060afa718c0311c6136be6d787e09e333dcc3954eed9eda071245dc30b1175397e72f80669a5334a415c47ff850a1ffa5b1cd9716c539de3058e768b631d8c2d84d4b8bde352a289c2850a253ae63c08f528c97124c3254e5981e6396271bc5dd1c6d3a8e3c38ea29a63088c6984e4f8446393a729c0f11ca534b601c8d2c9a4f044c693462b883e18aa750c5ef1d41395e30c8e569cdb12b47364d45808635126e5c2a71b950996111826484d7088c13542678446099a09ac0650269367e0208d9e97cf36a45f349098c422422392c0650e490d4e08b83529d6b107c78c4ea98bf23aa2728c41f1ca134f61518d3c8877107c21d4439883e10e221fc41f087d10f620f843c88eb108423a4ea5883e) (ReplayFast.packedGroup 6 0x139471850af8f3619d407d86910c1a2f9a856c4531e25428e00f909186860c7c848509d82620bec36d50738be2123c84e88b0a0b70afc7cec67d02da123c3478a688b93010c02b90930c32088c03385f309ea3e740d48eed10823894460884b20b6428c071801f20e642b42ef85c90d261a54182834305ed42b603380e3002a010c6c4844d066205b42cd84b103f2061c100828f013941ce27a9072a147010c27a85f301f6427c2cc80390401416e14e82bf0f02416a849c2b50f453e7627a85f300ae019c11186191f3a039407082bf003e41ce3c0907320270d0c74dc3051d353e7627a85f30086019c07d909f057e03a400a85990401386e2ee8634901f172c2e685e50d2219ca2ccc4531f3a3c4a100c43f0b961734424867280af00b40c4880f00ae365c194903d038a424c30c828300c6080407580e52132038414e82bf0046099c70d885b10be36e42808d2f1c1a231c7f880871fe6179c23b843c840340f403181c50652365c03f8817103236e4426826704d20a7419f80e907c2008c1f68e1b040216642804057901e0624016810f008605b485590130352015c84480711e42413c1a2827301c6174c2e685d70c2a19f413e8015087e177c23f8639118e232c71288351dda35140a3813309da0c2c274872b1cd14226021810f005a088c30c828300c641e400988371082217c098814704d20bec185833f2111015e016810f008642ac0c480eb018242847e88f21068a09cc30b867d0b9a09f41438e11087e015c0855013805a42ac80990a2a1570a7415f82b50c2e088c854c28300c6004c42f8266a14700b485080711e420ad4827834504e603a42e686150cfa09f400a843f1c23177c23f8e110c71248e09988351035203e0c4802d0be6428c491903d038a088c30c828300c60394075807f102e38346dc8269067e3fec3498e990bba203a853c2830c3211f434186391cae42962ed843e924717cc8518189005a043c021816d09ea248c0728eed108220f483c883300e23c841a2813101c6175c17d801f05ed428e14e82bf056a1e0433e90758506018c83a492389ea010c08785f3031200b407590a100e23c8415a834504e6173413e89231dda21047b4808508ee11fc21c4923805a0624087804301d642840388fd10f020ad41a282731e4218542eb84f502da03a400f82f7060a0e544919072a143088c14180631002205c03f508387da420a84fc68309ea1e0430b848f0c8642766e78330a1370ca42808ee2a133005400b80e0a12f0d0c6d48ffaa12b1394295509382e6140468b50919b520be2847cd8f09a9423618f908b868642266d482f2a10f0d0c18e83e0a10b13b40b1508380c600b4111810f008613d483c8807100623d440d888f0662113425280810106061c13e834307ce0e743bf907f060942062768cc8a0f3088c016806320f141fe38e86950ddd41f62478f04a0f70c1474c86dc9d5b3ab47824ec39d8604c283cc10f0086202a83bc343060a0bca83ac61b0c8a38e671c8266a0e71c7434a85dd0dde172447a4ffb82263fea838c06701f20382837c74d10391b5636a84849f1306f47c4506d8afa0752835c5df118e232c6dc8d2f1c5e10b280cd01902a141a62b68778882f105c127841886cf185c2ef84790cfe35041b38638a0cf09f423b8e54a0cb0394496809c9fd318847f45063835207f2830c44f1b161bba6c6cd8d089d417e0de80e491f7177c7ea45ad88a6123c47d42bb8b0216b2156cdb505760ab282ec065054a191c41580be9e4301c41a28f20a0b719f43224e1b9b2e0ca470d505988f610aa82bc3f303ed41563ae866f19d61e5c34c50538e9a356a808c06101da4042828c04108ae12442244f838c420a1c7c14fd1868a3f42827c621056e36d2826c4ed089d412e27685429ea7185c33f88b10c720a747a950498616411e0d48150a08b11f433f875d0d1e33ac38c8cb8a087114c6aa5041868a0adc13a503f89f213f42b3503d9b2e01c415a903b838a03a281cc04309e2113281bc5e108aa138c74350078bc2401a81ac457105d40ce14e82a7068a09d2818c61b0c8e239446a502f8b9a10fa816c10513653ba677486c2a05700bc4035029857e03a27c9c5cb1f25409e3ca8674a04b019c811cd97038a0382810cb550c69406e200901aa03f13b40b3501d89fa164280dc4a30ff140662768540a02f0a746cb80e2a02b061c042501381d60392808c1af0169403e440900d800210b2792c4ed1e491bc638e86f0a017225c41480b8a0130ca46cb81c5005205ac03785050acd401e2718455085d401615480e8a00722242185001868e0bda7ffc0831ffb36ec1334ffb863a0be27e7c71f0d2a0bdc17c82fb06161b0c7e78da09ff3208c40b4ff78d4a073a7fac6791d960b027f9c5dd0eba19f431b4ff188aa35427f7c33f068e3fb60318619050609a27f5c66f0ce61dfc14e83da91f320a447c4fe9857219e27f3c477010d3c1e15c8f069fcb128c2d385429ad703ac05a48fd805e11ec6b588fc9fc7155c2ac835a9fc3219c1b74fdf80c618640438dbb04d13f762eb814e9fb706dc0b04fd99ad2222a7ebc1b9063a3f4c00e81609fab114c47e4fd386a23f4631082b71add3f3e45c88f09f9b35a44764fcb9b2e389a7e4ce0d10d93f1e0c680f308f6114c47e888b1ad20a140424fc586a235ba7e1c86108c5))))) (q (q (q (ReplayFast.packedGroup 6 0x37ae0b684e70b2e115c2788deb1a89118e2f986951cea211423150eb8bba039c8715089831206b40b69088a1d30d1c7b150e784461864031846310c209a2872c189005a05cc2738132a1c7069c0c4802d00ae3d9423e80f3102e20647068db9109a233c7f78f630c323f7c7ff863907560f0c0fe84b3098a2b1461f838f16cd37ae6f5852aa1c314047534f658312069c23e8f649ec701c47b14f2588fa02123ffc1631e4a05823b4c071057203a2073c0e70ed21ffc1f050758f0a19f483a50dd8e5615023ffd0dd01ce365c0db90710ed2177430b867f08fa0c946d4811305f21ffc7038feea1bf183434543e18d2e0c941f050dd8ed2039c24783251b52044c17c82f5068e025c1bf837d0506062454950d7849e042a3b4c05701ce1da486e85e71b2e06dc83887870be219fc83a90d6a1bb365c0db86950bba185c3c385f1091e385c46b8de11de6044c0069085089d43662f38438a1af10fc00c9000a19f044c7e550019d324002833c76d0bce41ea6ddcdbb010d1da602b80e7083e123c3b480390b92177434a81131a763f2a3b4c48f0f0e17c470b88dd1c1a228446b8de111aa19fc30b802d08fa062407990d509a6241c3b485930012004422784ed117a323e39b85428ed313bc22b85971932323c5628c910b0e229a322c4a30a85039e07384f109da433c3228fe500ae17c486780e709da13c424786450cfe185c3c2868f1c2e33b446a88c90ed2411471b8ff3007203e483347698e5620842a187690b3e1e92322c48f01ce13c427690cf008617c402b90d70b9617342e785e70c8a128c45d870f1d2e1dfc42088c11c2d191633f878507e6166c322875d12221f3286bc0570be2010c86780e709da13c4247816d021e432486a84a321ae385c46b88d51bb220d46cc8e97061636a486c8db4a1b70d2417c50d9805a06247f7813105f60bca86bc0430efe1c4c38b830b1d2e210446088b1053a0a8c0388902a1ab19fc3c2868f0b3633b465c8ce30b0215ac2d740e781ce015a322c67d0f0a185c46088cd0c8a431c7f950d38ace0d343118d6e81cf010c08785f1091e0cc444b88452196039c8394e0b821e382a868cf5d079a3512867c057219b1e1c27a90cb8be2123c1988dcf1c2d41d61519074a19311dc23e80390879431e13e8d3c82ab019c04b815501c140061829000a187185c151900385063ffa7ecc30b07c3044c18282f480af0f8402b81bd01f241c47c48fd91b2d015e1f080672006015c6cb81c501d20a7475e82bea06321047fec8872159015e02b8ffd20053af68568ebd11613ff6021816d0802114c85688811bee389486281a920460afc3ca8ffca04717c4247844aa0070f84033900320460f8401c8057218605b480180571fb206a481890c58086043c6a28149028e13b427a830b10ad40c64208d8921653f6602b80e5053a3f62801c3e10072424c03390031b2e0714074829d057e17c433f848f0b921774818869320b5400e1f0803900ae400c861c2bf216b1e54850cf93087d400e1f0848f0cfe05b407d8db50bca1a345344ffd86860f9a7ecd07309da13c48504db5807210fa1f0c057080236d41f081bd1fb240f415a83451b7a010c1f385f10f2213d42cc4fd9837a018c14186191fb23e24072829d1c7222c27ecc28300c611fc01680eb010639fe7ec90ac9adb3ff404343e19b6a00b402b84010312177c23f8d6d00e23c8481e82b5068a09cc2e685d70c2a043c0b6827d20060f840d48e7f1c6242d21f0c04301ca0f841f380eb06161e4404284f5102e38940a650038bbe1d6c3b6863d09d2400a6b6c0630506114c6b650878802421a700c10f1c01430623d8906a17f139485ac4e91e1136d60168db5207a07141418619217e10fc0e19099053a03ac85a50bf8b9e416a85ec29d210d416e1a18ffa9b6b00b40878db5008611f46de90bb01d603cc7c44db5821e00b482d81bd008642ac0e180e501d611f46da90bb8446018c14190b9900242de40b8082a16b11f47ff50b38be2010c247844b0662115c27690a189ea3d427ffc0631ffd248e01689230101416e087802d031205b402185f10c2e42ac82d8015002e00d407180eb21420d1413982870215416e021810f005a42ac82d80eb01ca06a421f85db0b9a179c790822300c64224409869508c539fe0d48043021e04cc73f8831061638947768d4509da13d442b505b805a42846dad02f1e41080684c81c301d60a747fe807e80af015c0de82011b2e40f4838905b0cfa36d4857c5df1cae232c6978fd4a0b706f4838802d00c60a0c15f8f89038603ac23e90a71f3b383c0414db5840240f41118057037a365c83885f10cfa36d40e1848f0c0536d602b81bd0402365c6da90708403015c0de83ff0402065c71ac0f9042d0806021810f00ae06f401690ab01ca03ac23e86830402114c85688831a5e226c46584d11cae123c6dec0711fa1080602b81bd0086043c01690ab0386039407f82011b6b123c82285c98bce10fa0e1c015002e03a202bc05700ce070c6cb81c501d21a0c15f848f0d1e324c22981c98226025a0e1c05721261864033810f008605b42e4905b1f3a1e6c6da86750b9a175c30f861d0cf642bc07280e3035207240e18015003e10fc2ef8e311c6a3bb40a384ed061636f271ac841119a42cc04f809d08ee38d2859c19b2163159c81f8f3c9c63) (ReplayFast.packedGroup 6 0xc42f084e9085e22046978e251b72232c30c8eab0f1e3a1c48689471e5313b47534e879b52044c1928b2b1fde0be24a3c40f1c4a088c018810f00862364031819701f224342d384a3043a4124388492d86160542486d0d1193d2366087804310011f3e047805701ae19f42fc8da90f9e0f8402181ad0bbe42b471888810e5638943718e9709da3ca23e7c05701ae023c33e90e90bf2114c6d480310bc213a421788811116220c6978e251ad222ac465907b1ebe3aac3c787cf09da3ecc75347cf8bf2398487086e38086382a33ec4530be2123c13583e10086408c1e9c88f110642b2135c0310bc213a47438e89007a010c276811311b1023e33e90e901ae177c2f990ad110236e47d586930d2a0c140478f7d0b32010c0898b2b1fde0bda047c3d30be6035c2ef867d21d242b44408fab0d2a1db41828693011e13bc371408f8be6035c2ef867d21d242b44408fab0d2a0c143498e2500ae39d408982f7067e0bd46cb90e300ce36e423c84530c321664004826b053a038c074815d128e320c04780488cfb0f4c06b80570f0e19f23d3c71b0a851b8e39b86d88cfb114c247867f125a1e9c3ee8c9287a717cc06b80570f0619f487483d31efa0fcc2ef90ad0d06166c44088831f56243437187ce87a719f487480d70be60f4c85686830b3234bc02188cb1cae2caa1e9c05707e619f406b85f30f0642241828e990bbe114c856847921c61a0c2cc859b1102220c033803d008621c444d811307a6135c14e80eb01c519f633e80d69fb30c347ec50898bbe00c427486950eba1c7435f88e311d23aec7868fab110e41fc874842f0886352a83dc06307793df627a8d97022606dc84248138d2a1e0c378907f06160c347be45d58baa204a64fc4e908aa327a3d3c453091e32623d0c7a70aae1e827fbc76d20f53d860338f609ebf019c30a86191ebd38d60d481ad1b2e03826f5c1a70bf211fc2ef8697215a1a0c69788cb1cae18fc03882b91f063d8c310875b0ce6361c348837d0bc61ca436b492d8c2e17c422990ad1d7a123c33f8881187e3aec1dc86428cfb19f4229848f0d1e324a489c5010a8512be15c86211b0d0ef601890c081af0ef401c80d70b9112962da863881cf37cc7ae40d781ae0ef40cb803900ce03e404e827d013e11dc07390e90c32072425784a5081e1cd62d38220894b035c1de81c901ce43a430c8067032e00e407c809f08ee027413e84a51b5212bc2ee828f09063e1420f875d0c7a231c6dc8735037e06d44898e3f2161244e2fc861d0f2e358c424866e8e6b035c1de81c901ce43a430c8067032e00e407c809f08ee027413e84a51b52088c83880e5003e24b417b8389042d12be2ee8043032e139c278816f08ae12bc2078e35035235144208e251b12233445484490c7212cc29544af8bba1d742ca87230c7a14a440888ce894b17740218619044617cc34a84f5117a3eac44788c7089e11342578638877b039c874822300ae00b403183bd0bce12941f0810f0086069c30c880710b609a434e843e894b0ef41828e9901ce43a406b8057034e129408981b705ee3fbc42f8db91c1a231c48987349a573c642a24735877a0c1474c805701ce43a4252811305ea035c0db85e70eda10fc36f87351a5512962f39079061a13d425288f51e321b6a252d079061a21047ae43bd81ce43a406b8057094a069c1de8d97022606dc1928160877b177430c8063005a088c087804320f220044038841118e216c134826707860ef46a2815109da3f943ae86830c6d129607390e900c6088c06b80570be61a542528d97022606dc84281a70c32177445e90e71de623c442d8267078a0ef437c4d2b806a00ec0e182af1a3d204e7fb866e894b018c0168223021e010c27a8813112e113419884a5096242ea595cd97036e41c2489c063005a11f404180eb2132429a0a3c61904d1035e06b85e71b6a035c07390e900ae051c84483e0828f039c87481a7031200b406b83051d32179c02b814702260bdc19f90c91fbd051e83c88411ce9035e02b80e721d2088c30c85dd21d607242318da90bf205b40d68043021e00e47c28deb146a035c1a58349207e3a9c2cd875d1cb21dcc0a3830b1baa1e642d7813d1655035e87581c900ae06b46f58a351226061c07390e9044618642ee84631b5217e40b6804300723e14033841f1a5639643c78ea709fa3e0471f903f0052061406b90a09f0318743b387589cb338944258841119a177434183f30b361d7431b863503fe09f423b8e589a5736a42fc816d035a043c0a38e0b061613b46ea82f90f321e5c71f4a358072120c21d4913a1d6072402b81ad1bd6039c87482230c3217742318da90bf205b4021810f00723e140338a350e2a1e3c75384ed09fa0524420883d10ba23344198f811c02244c695834b069240fc0cd8d2c9f03177430c843b087e11dc7458f930c6a0a7435e826b000604c2489c16d1c02001400182fb04d60bdc14e801f022e04f4074471582da06b4087868307e6166c3ae83271096214c7128913028e382c3e8830b09da1c5251acda90bf207240b681ad021e00e4033841f21da1e3c75384a309da13f4388814906460c54712884b146a00a4022843f0b9a3e046e84a3582da06b4033801f022e04f407080eb03ee0ebc51a50ed835a1a0c1f9859b0eba0c9c42588531c4a244c0a383c10f99)) (q (ReplayFast.packedGroup 6 0x36ee69790ac9a9b353423c89789a9b185c15480670cfe25e42ef8d4d00ae09f41408c19856a3c525b3c3851303179c6da4979870a179c1548db492ef0f641eb830b1db91cd618684f51a5517a6021830d1da512b63ad863a8553015c142802d08fa30642f48d9705520f6c7ef8071057218846af80e31b0e0b6414d824b02150aa62f48d97183211f401680570cfe36ec0388b6701c6038415481b707de0674079873512f2260c4bb897d095a1fcc4c04b6780ae11f40168c191b7619fc30b85e9050a0e1407580891c22205c706841f1d76233c31d875b02263f2c01d8a931d162084247845716cd3a2e2f88787091e385a549c2d9053517a623e8057050a00b41c28a931b02010c03882b90c42361c74580e3200e42b42298881111637dc6b48f651c2617e46ba86730bd2409e16d829aa00f00542e44e8b88fa03ac16c80890536206c11482271a5e42b421f4a9388fa015c14286170cfe2a4c2ef8d4d8c723a2c4634a939a9a03cc075805708fa00b460c8dbb00e20a141c285e7087e005401d909901c606d4154829b091e2a4c5b58ec38ae606926a6c67f0c2e11f402b8285005a0e140448e11103638342f38835119e2a5431d875b1d32353260ccc191f72306415a8fa1207a11f430b867f1d853e8607580f320bd3b0e0878057050a00b41c28e110112179c21f881b1c1a070c41a88cf037a18ec0b68e990eb63b0a60cc47d00ae0a1401683851fbe0cfc74c8d811ff52ace0c7818b16552a9e20b859b15663064621817d154d36061118d809e9f062c0b68f4e8e6b015c1f7818b0e693c1e07580f902da06b40fb884b1d1737dc2d6c5f10b5935360878d4d1d851cd620b87349b77351c031827f1b7537ee4858ebb20f93606031808711b2205a39ac6810e6a2af26a6cd8502de1cda4a3c10b01c51e9e08982f48e6b015c3458257082a123c55b4385928e177402b8763070a0bf46c0803901f23c1c7d08dcd07b637ec1b88d7106d6061c1f687a709ce1cd23d3c3851b0203e459580570ec6177478380391f420f6c6e682fd1bf635c41b8818706d60fb47458067013e11dc021810f200e0ae407281a91a9a231c4658e25105a35140a486c70b4e13b43d34d4d870a360407c80391f42015c17e87630bba2cac0878f0707b6019c6e68dfb06e2061c04f84771ae20dac1f68e8b200e0ae407281a90086353431f86c50cf6238c33a8e250f1e3df40a450079c3e231c4658db9106a38bc09b4e8b82de1cd26fdc0571b0200e47d08dcd0bba1d8c43588cd087610fc23b85cb0b9a18fc70f8dfa9a9b17742e186951a9a18dc74590c89f43015c1c287630bba360478382fd0c2e19fc7d08637118e234475d886f0be2123c4588e1707720f141b54fb386e20eac1b94fa18cfe185c02b83850ec617746c08f07165603e413e851308ee18d44638df71d7638942f8848f1162385c1988d3d0efe1e1c3c290d109da128c38b4f0781f206f47c480e50c2e19fc14e82b511620a0446a88c90c6d36062ee80570ec60e1417e802d031e11f41428f071f420f6c7ef83711abe21a4435810f106a3da44668139011218fc27380eb0d0612dc2d38d809f43015c1c287630bba3c1c142847d031e0bf430b863d118e234475d886f06e20dcc1d588b09e0f0a1423e81bd1e0e38344678e1f0c7e0ad47c3c67f07a13c1e142818f005a022404380eb001e002485580e49d0f20544764e138be63df42264d5f9b2e06dc3b44cf784fa09fc7834b5f86720c22553c56f03410e161c2894789d2178402b82fd215a11e47c38dcd1f411f3e2f0836d10d234bc41690070d8a1b1c34986950e3617e41928cf687b70cfc1a08f62828f0d040318146870b015c1ed83ef070a062c17e87630f9e37341b9886b1ed224367b281c88f9f062c17e848f0392067407987ce917701fc7e483688f9f0fbc5538ab712fa0b7419c841287eb114c21743db870a07141ed82bf01ca03ac6cb80e900ce40f402b861908fa384a100c06304010f6e1c2903d0c3617c402b818b05fa1d8c2ee82810cfe18dc46388d11f5621bc3498371067e3fea1c2c05705fa043c0b6838508a62d7a1c2c16d00ae062c17e87630bba0e146e683db07de06b41b9886510da38944298e750dc635140fd8da90bf213b42cd8ea687b7015c6e68dff057e0f6c1e8863687b705b4087818b1196234441a886f02620dcc01583f521690f4633d8683204d0e1602b82fd0bba1d8c0c5838507de06b430b804302da043c33f83db026200ac21d84770c6a231c4678df710a60f421edc831106637dc42683d1a04607ec26381f6870b0e1402b82fd0bba1d8c30b85f1008605b4087818b091e19fc1e888c7119637dc75d8835089e385c09884ed0efe00ac35185cb087d0f4631b8635050243242e6814e870b17c4021816d021e015c0c582fd09ea185c003888f091e113a003c833117a001c0984263806211546af426185ea0bcc00c8387070a027202ec033008a017206bc4552071023e27688ba80af023c6d480d70062015c33e90e904461f3c486830507c2043c02185df215a11e430c88811a5e389443888d91196017c031819701f23a1c13e826104c60fe404e89471b56426427681a91d520f441ed87af1a693a1e31c863d0d063a2c3ad87270dad251e1fc809d1b56411c84c490d8f9e015c06b808f0cfa43a42fc84531b52) (ReplayFast.packedGroup 6 0xc662e785cb1f260c6415b82bf0be6088c30c849120651b8601c843b1f6a1374089850d0a1216148278589205215f4276802300723eec30786e09f77413c2fc80230cea19bc2eb84910dc2184438883dd1f751b86032804309224144233889700b620a404f80a11db61b840cb505b8e4e1a0c34885950b523aca826c28104d140a6011801f20510c662e785cd0f360ab476585230d220c627dacfb50046044c01c843b2077123c02185f10c2e00e4228844b1bc2235c4588e17053a1dfc7e2cfc51b91234e45e88d29f8b172c2e685cf0bce40cc1118fc4a0671144225888f117a0c7c6ea85390e213ed608980231ede00e40b78d7720653dbe01c8f6f1f6a179421e50338cfe29c209ac1351da53eee62b87910ff90c6618c87910e5e1c427dac60f1edd3e1620482150b2a338a7b7c68d05b60b840504ed186160fa2742c60f0d1a09442334e6b8c3222f2709c5f31aaa111c2468d4c9bbb17cc3004d7789ce230a194c3290d121c4c3bf879b092a17c46a98de111ae34de30b8d36998f120c240856695a7331c626492780c235da048c0570d4e024242bc617092a01042f88223054a0a04844885b1b7236646f08ef3118e23542278e6b0c9a13b43768f508d4f114c8568e851aa507de1948856815b3ed44474091924e1e8c04881f715a606e405680391f0a015c64786a69613232c31a46a780d606e401c8113063a3b4478f83511dc6175c2e786a704f213fc709843c815b015c24a85f108ae367c4f08b091bc202b446b88b095a700e402b8495146a26043b1805701e240ec4ff81a10aca356a048c9270f46015c24a804103ee03ac0488101191e01ac569845713023dbc84d86170be2004445e831d111e41347714ad38cfe00e402b849500823774649843d0bca1a32048c92713021e8c0c58057092a07dc647806b0ec600e4089831d1da23c7c1a88d5b0bae09e40488ad29edf20ac14e8f1f06a23eea493c7a300ae07dc142892701de063c02b8061005a125402085f103ee25f403f819d102e06e46fb8f6e924f0a140c78061005a125402085f101d601fc40b8df71046249a7b7c31d089e13b468b4927889e34742768f6e8f47015c0fb905b124e1e8c07883ff0372065c10b47a380ae249c3d181f7214220aa493c05701de015c016905b092a17c40fb903307fe06e44938216a0b7015c0fb905b214e428602f8065068a0a348508278a14f015c82d87a301d620aa82dc05703ee429a493c187124d40ce02b802d092a17c40fb8189124f42ac152834500c2185c82d8113063a404c17885d70d261774819827d072a01fc4938601102d42ae0308617092a01042f880b9104a36dc40c88dd00fe02043188646a14f0184075810707fe06e485e882b892a0104458882b017142862eb905aa0f705cc83d50898c2e0194152828104cd41ee0c58133000a043417d831d05e9417e14182669a930d4435185d31a91098e2ef826286a736a41a950498be2191a817c5db0bce1d8c31e4ff98e56150a78ec061005a00fc0c480ed1db23fe40404e1186163c720fbc5ad03ed323e15282811c212d9e01f810f00c203bc64741f780ae07dc5b3829d054a0d4401c902f1a9140ee0c580f112f93b7627385c89d1700e421d4e138906026c0c28566894b12943234e118cfe185c249822300ca099c6dc8d99118e235432385b51c0a18e46d9c7631da536960358f1496cf07dc01c843b08ee22c476e88d711aa37844648e3721652a9e035828d01391e8e14e82a50f4507de33f861700ae124c01f810f005a0184077847d12f22a9c64781f716ce09f448e90b8991f00b41428089102e3834467863918ff16ec4004b6780ae043c01f84930c2e19fc016806101de2a9c23e897903ee09f46d282870106096440b868d12aa20020fbc1f72066005c8174aa7817222246db85c111ba191a4bcc617054a400a444c0b90dab201c41342a9821e139c6d941f7853a0a941a2827280af015c15481f7031e062c07c8f8907b62cac0218dcd00ce061c1c28ed31302177c8568453110234bc6fb8e251b72232c73280e301ca3a647098015035217e404f8d450e560d9c3c78f9319561b521b3c6831ce10aa6154805703ee0d9c36fc88921590aa602b81f7031e2d9a0fbc97905521b7c595805700ce31fc6a683ef07b6365c6e68385215a114c440888b154e36e442a886f1cca0da407180e91d32044c17d80eb03520bd40fb81fd02ba05cc2c98c8e9a9b365c15f903a8dbf3a2c02b8385055231fc6e68d4d1c220f6c021810f12f242b42298881111637dc7128db9102a21bc74c8e130bf235843958e6501ca06a436f83f1125b3a9c3c784ed125a1c4236fc36f06d21d6c3b082fb0f1e3e4c36f4e65853a399415c4d618062043c0b78d609d17015c1c282a918fe35341ed81ad07de3a2c4c090ad08a622045538e991c4a1b8c73a900789da3c1e2fc8ea69d1705b42cb8d451bea07ea708c0eb01f226040b683ef035a38426a6cc7f057e015c6e682a9070a3b4c1e889810bbe42b469788cb1bfe18e263fc2a91a9a365c0338c7f1d16038a63fc3851da60aa46a681c9091e114c562809318fd3a2e14e8ebd0391353615483851a9a3a2c00a85c90b5b42b474285ac9dbb3af42e44ed388f2179c8644e8b80ce0e14071829d1d7a26026a6cd4d0552015c07c897907de3c1a708c1f7109e))) (q (q (ReplayFast.packedGroup 6 0x4ec34a871b091a11442238d8911ea1bbc3bf8539139e25b459287e50ec629e2592c59b0016117c09d8a4b03ca2c9451549cf8b36128c2f9813b0d2a1c6c2468451088e362447a86ef0efe223c005845f0a7207840f989cf15522bf4592c58d019a127417485610a9a1dec6bf4aa98fca1fbc16e8109019a24ac5928b210c4e22f24e7c1f30b3627543f28763141907ae2cd8bdd12da280c0f989d50fca100450683c1139e07ac35e837906ea2aa25eec0f101e607c44928f5f117926864d08b7796ee12d40f88a6496ef166c4fb896d096607cc50487ef13a926860cb8b7713ee25b45018491025227041ca81a713412dde0cb84b501de333c532812917ba0e540d38b769ce7184429c8a1b1771371620a8da297731a0c3ae869119e629d46848d0b0eea1ed4635838d16df04a45f14a1b8b36101c29d85390c221c6c127873f0d061d745dc82db05aa0b7c1708221143634343ba8dc5032e0e1c30e847d0e3209d41418b6e9a1b34343da8c6c94371d743cb865b1b8a286c25a8cde9b8b15d43b94bb98eba34243ba840d18d61ed468587030f361e5c6068773076215d45dc82d30441101e29d8539080e37147944407880e1cda6e2ce730be2114424784471bc2235c29c859b0d02385c34787b50f0a101463544079ce617c4228848f088e378446b8d8911ea223c38d84a30d2a371437a86ef080e0c2c3bf88b10bba0a744728f5b86a20f8a794c6810d1e3402739c5f108a2123c2238de111ae362447a853b0a7218447948f5b0276002c739845f1ee61c6c6e284a30f0a34da6e2c6951b893dce33f871b1ee6128c34a86f50dde0c2c3bf900b0fde40bc0de8e23019e0fa2817c10b01e625b450381f313a9402e53a900b021603cc504500b861606f4771813f16413dce3458d0114ea166c69b81bd16421e0484d813f063e3032739c00b0276184429c8f290be2114424784471bc2235c44788c900ce19fc30b8e170d1a17744af8cf3117a201425186af1ce61e147b8847720753d6e3088539091e3a0a794c48f093e3a0e33f868d19b537163c386ee9a7f377c014846f091133460388e2701c60a7415c90730225315e735888e94db4144248804120151dbe20487950c323dcc1f245a18ede159a1cbc0f70072107c01440f782261684086839709e203dc853892d9082203e6c4905081ef044c01c839702de35dc27881191b921794745846701ee29b44b58a5d0a12130425585850afa33421cbc113008600e46e485e50bd6179c2e785cd0b96176c74584510b42008c086845f072e210441e8d89069e23348118715101e1d743b18e331ec206b41118c57091a37142f98e6a901f008c74584510072372408983971082362408685a10bb6172c2e685cf0bce0d3c4668715101e010c8118e25109629fc13e8dcd014202940cb80eb030e06b40b6892d03f2315c25984a70c69315e021844921823ca253fd0230c6e18f434184a9089611242f98f28901f010c81186190572203a496c0a1014a03ac07c818702da415a38ac043204606c424890eb089611242de84ed1d4e1d74341863704fa02847678e82872f3a2c22f8113008600e40118dc90bca17ac2f385cf0b9a172c2ed85a1125a0e5c3ae808f032e38cc05281b1092215de13e90a0811f010c74b8e75011e382a1cbc0430232045c2288023021a34fc1cb82ed068e315c71981ad02da39d470584ed1d4e438c6ea859b0a761e6409e8a2c872f010c228885918ae38cc74b8e0b061613b473a82f31c6605b42bb87150b36061c87180a5072e14ec53f4e33832e3d6a2bbcdc509463a9c3c78771092e14d47c0856703361dbc2bb4c57808606c424890eb1cba2d44413827d1bc202942248187032e13b438a8ea6925b3a2c22f8113008600e46e485e50bd6179c2e785cd0b96176c22885a1021a1d8c69f892d067e0f6c1a0849121d6359c71982b305e61ccc19c8e690e2214d43c7866d0cba315a496c5a11d16114401c8dc90bb6173408980430bce1d8c69f802305fa172c4968dcd1c760dc4432886b1bee36e44668e65101e40bc31b84a90cf61a0c22586710be61e3a407c0430b9e17342e585bd0c3211342258d8709da13d42468289101e3a9a71dc18703163d6a69fc67f0c2e408c4478de11192235c31b90c7116124b601180391b92179c17e8e8b0226173c2e685cb0bb611442d08491125a19fc7b7849f17be0bac616492d821a43ac0d88043004638ec44788671a7e128c4964e3b89221d8c011844b089216f42df84ed1d4e1a0c69f886510d221ac6dc882d119a393c36086370e3609f471d8e689a7f0fc43b18d7106da061c69f50ed96a23afa875c46d1be63552871c5f91cd12d7e1128b5ea17b125c85e50c180860c342f984f502a237cc22350bd91e638fa85cc563093942d62f69038a163016c084825308cd42ae15380baa14f06c401f816f029142865a8828c961f2ca458984b9161d42262e785cb21c1413e02b84970932118c2b3878f06963e027ddc2a120652d4630c82a100ca2d4472e45a19f6a16847dd879b0bf21a8a819c06504cd3eee08980431f6a00e427a85f31d161144226888f1186008c2ee869511ca3f4a6f3cdf71f560cc415b848d0cf11b8630f8de68b433ed408984dd0dc21e6c2d085108dc3137408980431f6a00e43708e8b08ba117c6e485e70bd60c642c285111b45) (ReplayFast.packedGroup 6 0x29cc107840483d707ac39b41f383c2124424684070a7214ec0368cf112b61c6c22881f30e6e128c2f9869507ba0e541ef8e6b21d10f7e53983df080b049456c43df81f203ac1ee88190be629cc0c38203163e08ec37a88f51b12113401e800100121da413f807e872b12445038221096e12ac66084050136065c6e68b7c83e701b429c853b03c21244308871b08a207cc395838b1c4603fc0fac6830d2234020f9c06d0a7214ec0f08491080e18440f2875d0d22340c17082db0eea08845be81a7032d0786203806d0a7614e4308871b08a2336409d81e103e607d40f284a283eb31a44ad85f30d2a111c4478d8911ea1bbc37a877f06160ed4735859c83e7114430885390a7601b42038cd9027607840f281eb8fca103c3b18d0283cb14e4036853b0d0634020f0ccd903ca3de40f041e58cf6256c251879d0be6340c223888f1bee22f444c86290999078632f8bb70cb6341463483b90f5e340c0f08a0705c21a420f0c0eb0442087c71185750b1a12742b0877280db14ec29c861108a201b40f0840703e60794128805500b2016c22f82211342151c24884b5094e388c49089d507e20f6c39b83df19a107960f9840703c201b429d8539072a079424884b5096603fc7118221141227544d083f10d0d07961ca861108ca107c0f9840703c201b429c845118aa07ac0fa8cdb0f7e079450d8cdf0c9e19542f386c90bb10e5630881f3080e0784036853908a20e542a3cc5503d6336c34881f58e6e07ac66d871b09461f543ce85f30d2a338466f84470ec636240fa88f50de907ae38d87c70e6e128c2f98695088e362447a86f503d61bba1cac61103e6101c0f0806d0a7614e42288491096a12cc253839518d629d467985470e6e1efc68486d116dd151e50480f91986151c3df87191a11151e50480f914ea1c6c251869507ba20640d3812501090e5625984b50922151c1ca80f90e6e1e741108a0d0ec626822a3c4a70966124434884058e361cdc25186950be617740d383dd1192239431f876321d10f762f9888f11e2113437a804306163dea0f9c40703c201b429c86110e3611442cd8b7707ba1cdc251873d00b6124425986950be607cc34387d50216177420288e5111e23c422686f5007a010c1858ec8880b188415c8fe90bf624ba0f9cc6b03e629d21efc5e10ec641ac70f43dd94ca07cc62a41e599c21ed462a41e180da14e4228840703ca0f7439b87d90fca1fbc33a83df0572101425a84b3141229d468480cb164207843b1840e880b088c2f98c57088d0f7e34a85f3092235544a98ccf19b6337c44786bb0c4e20121eec1e500da14e438d84510b360f7416f840505ba0e2c2488cdb099627da1eec6110676079439f85f3080e01b429c871b08a2151c02084911aaa333c6c488f507ba10543c18f1920c21a4c7ec43dd94ca166c1ee823b162e08140928ace87bb30141ef83dd0d2219d22a3c61103ca166c203806d0a721c6c228838b07fe3e2410780f9031e2b3c259869115b50e2e3c1838b073306dc798438b8be6010c186844d0597362c37941e58c2214e4203872b0946286c1658491094e12cc25a859b067607941c5839581f21a44504438b808600b40878da3082a42ec87441e58b360792165c53908a20b2c7a6844885971c6c30885390e56128c1f68a1b0f9507960db839480db14e430884510276101c03681e505960cec1c584a3143637121c5c33b091a1c6c2f9873f0d2a111c20487ef112e362441488f50dea1bbc185830d079a0f2c68b81b7037602ec24e84cb098211ac66142cb83ca01b4203813b091a14e438d84510716128c2f98695088e223c6c488f50dea1bbc1cc84cb0a8e07ae2bc83b5065a0b2c0f583fc8733128c2f986950e361bbc3bf86f506160e641da859d0df7088c735459d856e3d6a1cccc6b0f3a1d8c636438b8d0604ec0f2875f143614e430886910eea34220f2c06d080e04ec246853b0a72184438d845103ca03ac1c58221043e065c0d480ef1c4606dc021810f089243046fb84a31216286c1cc87028717079426084cb00da002c20f8407027614e4308840f067639cc39f865b0df6330c21980a683cb01b4005845f080e04ec246853b0a72184438d84510b3a286c0f283ed06760e2c1048395008611243e5cdf712161c0e341875d17721dfc3e543958e7e345c3818bb8871714e409d806d0c2214ec005840708be1144246859d143607941c5896d140604944bf438b8716083c1c989c114061af450641e583ca27541cc822083cb07940d4821b032e041406780c30732292c62f8b9102522f4c1ca837f00a2307412f827287331f1c3df887f0cb629d46798d0902520e645f1487f8f7e1ed467a8d0d14f604a41cc8be483cb07943e387b50f7e21fc593865b164121fe2c680cd093a15842a686910ee634220f2c1e51495167638d84a3081e17cc34a84471b1223d437a86ef03ea151e525823b03ca275211dc30b035204fc68b41f58af20ed411d81eb90f621fc45288b70f12151c2ce41e598be2bf41018125157501b6005845f080e04ec24685390e3611442cd84a30be61a54223888f1b1223d437a86ef03ea273c0f58a7903ca07840f9806d15f907962468a4b03ca28ac036c58d019a010424e810702123edc03680651f0529e620083cd155107d62cd81f103ea132c52587ef14e9273e2cd84a30be6)) (q (ReplayFast.packedGroup 6 0x227c7b4883310aa39f40aa80eb00b611a41cb802d0312042c87281f905a6179c0d481c301d2372402f8477120d0e5e308805b08d203ac2cb816f03c20774228806700720e5c23b848309ae1a0c33f842509ce41b453744258e4e00a426e850b0b1215f451681ad20510556068806d0e36114478588a91c4a39f42cb810f02de0784308806f03ba03042948f9100ce06a42c480e3029200040aa8039072e120c0ea850d14de190453e84e709ba0b54285905a82ab22ac41988af110e114423484e50856358402c8477117d0346308806d00de077406080d102a61094294846102a914a60b98597031203cc4b789650afa229a286c96f096e299a212c06d01a205cc228871b0b2e14c445484059bee41420a9c06d0c22054a100c40f043906ce141851282bb0194392876e81a301b40f0861100de0774060871b08a20574383850508ce118402c805b036641446fb88a901a2164c29484e7080e1c9a0d9c1b7127e0382068c7010e0e044c068816082bb01b4230850d0bce109403681e10c220774060845102ba044c18283070366170c10084671aaa016444780291b92366440c805f08ee09c47738dde84e300b40c780ef0101080608981b716560584016818f0402389c038900500b2347a100c34100c609fc134820110be37247068fe6836714340ae80c100da078421285e70d960c14089861103ba151c185816105f206ec0db81b3080a3ad43ab835b1d7e09c43c387a909260a9c5d844058c2201b403781dd0e3611442f684051aaa1244020855d112e41841ad88290796249c72845478226179c03681e10c220774060871b08a2151c2e985ed0dea119c47a824300b236247b485ff005237246aa844d00be11dc5958cf70002063c04345478226179c2a388f510ba23047b485790bde1e1c2bd8e51005a063c142847d1c2e021c044849300be03ac7cf457b9d42351c2498b2a8af33afc1408ee7028e2caa2a3c5f30de9144e23e8fde82bb1434212861100da01bc0ee85130ba23a642f386dd0eda1f8c3f2876b0eca1e9c0ab815d04360bdc726835b034a3942289c3371d321e9a286c06d0c221d04245c25508cd1096308806d03ba06e418e8f56880f179c6f88dc8880b141c38243df8916153421243958d061a440fac1f516e50b2633b850c83eb165403c86830d222dfa0f9c5490aaa12120f5c52911ce10aa0f4c29b08fa144c4cf41e78bba3eba0f2c6371f1a18d20f0c461083d077602a846681a306a4068804120a2124444b882903ba06e472e8e471bbd07762cb80f113f103460db81c50b2e00a403380d101e6271c4da83cb14290306037806d0c221c6c228813b0016119c20f825500aa01643a08707018212340ee882f1bda3c420eec1131e8e0582060c41f0b0a12742ad84730a12044c014406f80da184438d845100de164c060813b0016119c20f825500b21d040ee848d09ce14a44548df7105e3d120eec06f00da0304308846700b2002c2bf85930e361144828849d1bee11ac4548d770a51030603686110182054e02d8466818301b423080c08197374c34840c180de01b4308846704a2032c06081dd196e130c0a98cda83bb030453280cb00da1844233825100de1144219817303ba0784348868319b5078638d87e30fe21f5c3f6872719be315467085f30e8e0cbc1648447112e362441488f51d0619d40f083b5075e301437a8c2b0d260b9436e41e1853a0ff47c482b710f6010403288a5017e15ec3c441dd89ce333a060c0cb00da1844233805504aa090c037848f092212dc25581dd01821d143f684e719e503060f087f10fae1fb43938c6b14ea19d468581ef057e0eec1da8b21018230320f0c56b1be2075c2c1807920e1077612881531985032e036861108ce094403789f7091e124406589ed095228240a9c6910fd9032e4b6805500de01b42b58a0302e63e2427380cb0b5215542c1848920e1032e12a82430fe21f5c39389d5141e0ed41dd89c51322030619581b680df01b4308806f08ce016c06581dd096a0302065c06d0c22119c02d806f0b2a165c09d80c1099613040a9846b09ce33cc3ea87ef0196087c62f858d093a388c06e83b91765077e112829a83bb299428f8cce82a7297c28f8cbc819729ec28f8cf4818325b428f8a0280df33c4036806f09220302037c06d14e605cc5398cf1080a01b403780c199b2139c09d406f80da1844233805b140e01542308a73091a123c25b84ab1a023304219857300de05bc5b1406f84aa29cc4ae86530cba19642ec806f02de06da037c21f01c216443f7807300de1d14063406d80da14ec29c845103c20304020849101e211245038df700b60ba444c81091a02133c16c863116f903060f084070a7614e40368a730c220774503805b03ca31a40ef8b1f019a030406583f302da3532065c5390a7601b40ee8a0703c229cc308805b08ca079463481df163e030406580c5019a07a456c840702a60b843ea810b1f2600e40498dc882a72edc66c895d1a0219d4254879519820ec41d584351816054c61841e585ba042c0fa87e50fde340c680862f0c5a2df404a8cc083bb078429d853900da29cc07981dd03de079c58f8c6915b207ac68084c31982026c0f28b7d0fca18bc68141eb86761fbc16f816d1e91078629c853b00da33c430881e103e607ac1ca8a07096e340416f81f4872b) (q (ReplayFast.packedGroup 6 0x121c2e8862d070a19042678453007210fc01c841f07de019c1c283ed0c4e0e941d0809d05d6049a313c5cb039206b40478df50c4d1a7e2e685cb0072107c03383850052025c06d84631ed5190623b847901ee107c01c81271ca918b61f783ed01e206bc020862d0c2a02f441288231b32212c2bb86410742189c27582230c3219dc2fc8da921c119de2f988bc8c830fbc45a463188ee133a316c1af01e2041c31681d102f2158c24e818912f918b64c7849d08d611f44c64627830e05b40fc4615853a0a84310806b1d6d17460ae85d10b26169c2438627070a126c23585f10c52235c30a46299a5e37648568039039210f42e5808e8c4f03cc2f8867f08fa134c44c8ebb0c2b22c41dc8e168ba3169c2bdc2a7017a20a446f88b083bb11f4269415d8b4e11440ae81dd096f124c1538f97017911d62e585cf0e1d077629a853b02ba077423a857b0b4e1c4c18585f1091e114425b457b8fb61f7c3e9867f18ea31dc3598c6088eb169c228853502ba07742f8848f08ea12de25b8f3288eb168c2d3848708a214d40ae81dd08ea15ec2b1853b06160ecc38987d3103e04f40b68a2914661acc518457b8be2123c2bd80430896378446b85d1076a385a2e8c5f1091e12da2bdc1110d4112de021844b112e211474b447582ba14d40ee848f0a76121c2d385610f161a7c24d87170e2612dc23a83ef0ece14a61a58758896f123c3f583350eb20d2c20982d705a234f43b18bae88eb12dc3f3867f18b107760ae853b090e169c2d181dd0fb61f7c3e987a90ac21d4c3a8849b091e12dc1f785290d2a11d469d86b70d7633ba294c8590cfe11f42448cb888eb19fc66941dd82ba14d42d385a30f0e0774247847502223cc40e480f3033e06244c280cd15a911d600584e919ad07763c3869508a210920aec53508a2121c2d385a303ba11d42bd852902ba16442e884970222108c2b3834b0d4a3e020aec6150bc217cc34a815d21d1185622886150b23043c2c8461588be17cc6cb81c90c2a1a542ee8fab102e3d9230ac07105723e0c4a345ff9f5643a22e8c10d022616462f9804309ea11346f98f9a8af7077429a85290b4e11442bd447583ba14d422884870b4e168c3c784750af706bc07884910082355444b882901761fd472e829d1cbe188475b44758f1e1e343bf84748a1b11f44bd447588a21a5421281111b2e17cc87481130846159c210849700e6187c23a8029086a17840aec15d09bf3eac44044258be6010c27a830d1f161be20eec53b0a6a169c1f784250fbe1f4c2bd83db03ba06a40d68d170616136a0eec53b0b4e0fbc21287df0fa615ec1ed85d10a6a1e343c787db090e168c2bc859109be0d6c286862103b917466128c1b0d66308a26fc13d092e159c79f84df08451646088818309ea30722bdc4250fa61f7c2d383ef0a76121c0d7857911fe12442b1849d096d15e65818afb0d662c12285c10905a60b8433a44258b4e142c07883ef092210940058a8f0a8e369c4e944258b4e142c0d780f1090e168c22f8579084a09f41428763050201ac3108d8704f20aac0848ee5132915e61f787eb0ef612440d785610aca12740e88af8884b117c2d3850b01e20fbc2288593084a1fcc34387630212276a212c041092206bc07883ef16a218842bc884b084915e62488df71046355405d85f9053a19c2285c5a707de11441ed850b0fe637342a385790ec615ea2c4c2fd06d115ee17e836a8af321944358df71b723da446685dd0ec6399433a848d0af219c42eb86150c4209a40048a7e8af337dc2f685f9088e13d448645478a1e2a3c209450b8a6a169c1f7853b0b46142a298cc23183a1b94613450b8a1614a62fc8da91d4d142e285852907b6136c2988c230e9a1dea298c5310dca319c61386b905ca2f62298cc5f183a1ae41728bd28a531c4c5fd8bf70dca2fc2285c30b0a161c4a286c5f90fbe1f4c33384b709220f6c26d830b0a170c3440f44db89b6318c6328bef18361ad41728bd089b7136c63d8c2517f21ae41728bd689b71af43598bd518460b945fb44b798a6316c3598c5c884b062c0fe41dd8ce60a7422881dd06160c3408981671b2e03c42488d551bc602ea0eec67308a23fac43a88731bc217cc6aa86fb057105762288e2882ab0c140a9ce990db1034623e80fa8183136c283869680df0c2c388406d88a21c6c308806d00de03040ee80d102de05540a9850d04aa01640ae85930afa14c445488ab1bee389441984250a8e12dc23b82070af2142c828802d20e110966f887450a52101a0aec50d04a201b4068816f0c2213740a9815500da03440b7806f018211441648727084a05722bcc4e500623ef4215454782de151c294c4e50a51151e02c816f1aee14a2286c06d0c22119a212c4e712d612d4531415d82de1c6c298850d14de22a453e84e71c4a1fbc3ea87271c7a0574212452992d6298c2558a5c896f043c0b787ed0fe2085c0d48149007e109439384e712d629c425b8a628a1715f4087816f030e15bc09981310b52139c17d87e30bce1c9c692850a82bb36e4712810f007e05340a4830b035206c41f283e9067e0a740ae835089bb1654348868314f911a65208a4d07722a02212c1a9037a0c340a5439788ee37220e1c187031e103c10d415581a2043c036816f0c2201bc0ee80c10e3611442cb8f0b115222bc45588b31c4a) (ReplayFast.packedGroup 6 0x23c24385a3075e04843b180070122126c2b085631ab6068451240078c2e010c2d3816d021e062c05d82fd0be2023c22885350a76408c44780070f2211d2090c0430be2123c08b808f090e164c1e384511b9211dc09043c78122348421e43af83160bf401a8039007603cc0ce8a1f12ca435c184427b883e38fc2ec84370051052e25181d28223177c1fa40bb8b4e164c088848f04f6114c05d88991bee408c004814a84f717c424785a7022203cc04784870b26077404884510cfe11f42698d93113600040048819120d07ee44e8d2f1e2507be22985f1091e11e4090c67f1b25044608881178b26114c2478479215a19fc5a541118be2123c39b84870b46164c2f38039130219fc3158dc908a211dc2408d930082010c088408f811e045c2f38ff7011e045c2f384870b4e168c2c981ef03f6114429a8ea904f603c424881211aaa00e46fb8dc9113218c213dcea903f604ec22885e70e6e09ec3708591022304440638d850eca3cfa13dc1fb027611440c680f307b63aa41f78591005a365c6e68f6508fa3f7c7b4876910a2418a0fdc5e7130210e40908057092e1222090c0f307de124409041ef8b4e0fbc0478117090e07bc41087e70fd619fc24781dd18b107be0478117090e169c2d18593091e07740f784510a6a12dc13d8e671bc2235c0fd427b891e1e1c1f78043022207240c681a3156e1f7c56a41fb8f0e39e20f7c3ef1302015c0798121808204820eec5e70276057624d846b0871045e08b848f011e045c0ee848d0e6e169c2d1849100ae14d402b815d08a6164408883ef03160f6c2a381a1157e2aec55c8aaf14421bac0948aab05ca2a920eec48d1d5214d40f7411788a6169c2c9811701e211e45ab8f1283a31a5c6c2414b877a3bbc05d4117811e1cdc2d385a30b2611e47898881110637dc712889b0176133c266806701d619fc08b8ea90be639d4223814b07de05763b681548297365c43885df029604ec0718e35053a0ae47d586930dda044c4bb414b88f2015c24b8485187a32243ef86e51919045e27684470dc617cc280408f890e169c2d1815d075e023c274845308f2074464040bb81e611ec267408f82ba02ec1c281dd092e023c2d38593022e052c0fd827b03fb18743c687670d4a14a20fdc3db03160bf43b18dcd06d621b442981c9035a05b40fd414b82ba02ec1c281dd092e0ebc04785a70b46164c0798189091211f40d38f651ed221440fe814b0fbe15e40ce83c68af32b2c4bd83cf019e2a721e3c38f06f22dd41e38b4c82973d940d3847d031203cc55a8051033a0e6c0a5411782ba02ec1c281dd092e0ebc04785a70b46164c3f987e7022e03cc0c4848908fa3d9455a819d0295045e3f387f30fda107c0ae80bb070a023c2d380390d4202ec3f387f30fda023c24385a7039206b408b813d0af11a860338029009203640d685788d3f1784274803107e907762c985a7090e057404783af01760e1424d846b08e211cc2f886170cfe17740ee86430c8e34f41e2857b04fa062c17e876306d218a67d2863683bb235c46e8629114203cc0ee457b853a0a8c481434f8c860f2c32341ff81e6365205dc3af0b4e15ec2c985a7011e0ebc05d4121835e06343fa81fd069e214205dc1af01e201040ff80bb1046212c0fe8189023604840c586150c4e18b631088908c4f088c0328888817706bc07887f50176397472f85ff053a18846b7818b1b0e0cfc0fe876304fa3f8442641ff835e03c40ff884b109e208c41a87f5016e17fc007800303160bf409843af82ba0eba047c15d011e0ebe24681ef8922015a047c15d03de023c1d7847909d2114c64045ff81e206bc30a80ba875f0574745408f83de169c0ae84870b46074401c808e83a31214274856308d6015c0d781d11629023e23b81ef0b4e0fbc04785dd0fa61d9c3f3875b02ba164c24083af00ae03c42e88523087d174633f86170c6a2d5426943af890e1274243849b04f717740ae84870b4e168c7b08f5f0446189c71f869e83df169c04787d30fce057424385a303de11f407983ef07da00b423185d10bfe0ebc06680cf018609ec1c3839b04e60a0c7ef83ad15c10ebe23e89ef12f627cc33f838707360ebc0d3899a8bff03cc0d78107131a3db40bc897a8ba303cc02b810713d1118e07984890ac611ac0cf8057020e25f20f7c1890b4d023e2d383ef07da121c2c985d10c5a023c0798f65029711f42ee88171ad2228c269867b02961a542f985fe8297128c3c787f6811f164c2d3848702ba174431683ef1ec2088c1c2849707da168c2ee8f5f011e09f435080390c4e172c2e7846309461e3c844870f0fee1c440d684ed0cf60c2c21d84770c72231c4678e251142052c0f784d288c73d7c2ee8f610446118a350c5dd08a611e424286a10d2a17cc6ee900f12011a861f684a30f1e1fdc646865f07722e6a313c15d1b69023e2e885930b4e121c0ae862d07de17741c284970b46190404780eb0d4200e4313843e8d43114c24286b319162d94441862f1689189e7af85dd1ec2088c0338039013a0654313846388c60722313c5cf0b96128c3c790890e1e13e4827408f82ba164c2d384870ba218b41c2864107de3d7c2ee8f6104460fb43138899113a226c7128d2f0cee128c2fc878f0fee194435986a1011e4222359c4531ab91a862fc841f1ac5189e0ae85930b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef422885350a7608d423185dd0eba111423a80070d06164c2488317096e00e41cb4445877a14ec29a84451b52438a222c00708c61d742ee8041077a11443418593088a12de2488d93099a16f481044458e161e6c0d884630bba01041de823508a2001c34185f90b2611dc23c8039092237242e6844509aa226444d8df71046232472f80b7001e1c52222c479077a11dc0208235007237242e6849108ba117c3cd81b10efe001c231875d0d06164c07580f1088a242c3e683f1032e15dc051444586161e6c0d8877f0bf2208c2228e5d1c95118e02083bd046a14ec29a85f90d2e1c3c871877f0f360c2c2318477090f11e4781446388a2001c341859308c6124426644638276010444c8491088b21c441181b11cba18841fa83d907e222421facdcb1d9e183c76f423588a2001c341859308fa03bc26b889d113634bc4648d51092208d46c943bd800e1a0c020859309220ef423e806101de134c44c8823016e06c404743bd8922001c34185f90632260401c8db5087617341de9055055a21243cc8eca877b0c6401c843b090215fc24e43af8eba1dcc2b381911ba60cf656e8cfd024a2a0a18cc491062f001c2c982e988a607ee0fd8df8855b124434185f9146a260401c8db50eba10ec2e685eb0bca120424e90550d22093c1288ecb05b60b5415687971d9e1dcc5d742358b6a16f431a81a18eb61d74410411780b6142a047c79b0bf22f9c29b86a280df088c0328800800f023c00385a700de045c0d0823505d2332208ac1150f550ba62f98057091a010c27a85990662223c40c8f650a5226047dc869511c908d6047806f1ea106860478007022e01bc3ca85a70a76368c2288f7102bb17cc087816d008613d42268a7714f6225c3738dd6822f01bc04780070f2a121c2d3804102ba11dc23c847d007208d4228853b08be11746e484750be6176c2f385eb0d2a355418c888f022e239415b81a0846b05740fcc479017506862f285eb0b9a172c01c841f01ee023c0038795090e169c2d186711f261fcc343849d0ac611cc014804d008e096c18b82e9067a0f8c04f81a106fd07de41288e51b810576003806f011e169c2c983af1bee208c24881f708a6001c24883af104601042d3808f03f23b6c032815c83f30ef424883af104601042d380f1011e168c0fc8189020e249c2318d1d12f60a740ce908683f3164c2d3808f000e01bc1d78df710460ef424881f70f2a121c01c8529130207e43f68db5087608d429141f987ea074c22286951f5637020fbc04101e2133c451885503f235540fb41f981e205b40d58edb03f2017c032818b1fa10ef61d78df7011e001c2288d551b450ebe2d380f10b2622641d788991102169c078808f000e1e542c9849109a619ec25b8401077a1a7c39b876d0fed0ef62d380f1102e12142c98899000e01bc24884d3011e0ef433d89811b6a010407887950b96173c21b8ea7053a0adc05c82230c3219dc41244378b9610da25bc0f1102e121429488c71102370425b8e1e8a5317742ef8980896f1d8c8568980886f173433843bd80ca37021d7c451077901be04780070f2a121c2d3859309da14d429b83af017601bc07883f5102e226421b8485831200b47784437807210ec21f8481092203c4269867b093a148a1fac0411bee389473e81d3092217cc22740bb88ee11f4745406f8a6a015c2468007092e023c15f83af0f2a169c2d1859307ea01bc07984891eca10e46b485cb0b9a228c338867b09a501be0478007057e0ebc20f85370a6a13b43ca85a70072260421f85cb0b9a173c33887f300de0714024815707d101be2ee8e25021e05b402180bb00de05321fac5a7011e001c2768535075e0fd402b848d057e14dc3ca8593102e22647b2803900ce10fc2e585cd0ce219ec26980eb1e6e0cc42f98be687eb015c24682bf0f2a164c44788971bee206442288991eca00e4033843f0b961734338867b0fe6134c0758f37021e05b4021814d1dda3b421e3c4ed088e11242f980430a010ebe29b853509da001c04785a70b46164c23c83af078e015c24b806708a642b4242888114a637dc0b68e1303a50f1e23c80f11b76227422983bd8922133a1d7c4790b4e03cc1ef83af0082018408383bd123227ac4b3881b023a40aa1d7c0070b4e39fc7b241cd830e02720aeced91b81045e078849d0356158c238846b08e607346e4847509ea35542f989911256223c735810905b20adc6c340bb8d2a17cc27a8de6800f123c04785a70b26001c078849f012211446a98df7113219fc26a4007800e17c424781170176023c24385a70b46164c0ae84510a6a14ec1d78477078e03cc0c4802d099e226444d8df710323f0422543c78be2123c849867f0c2e088c2668d931136010c33b81d2875f11441d780f700ce40ec04b43af8be2123c1d78f210c4619fc23e85d70c4a364c0218f3e875f00b42f8822300c63dd4664415d8122126c2b1847108d63c8421d803500721bdc33f847d050603cc0cf897b15222b1c16d810a82433a2c0c4802d08fa0a0c6c04007822e023c2438121000e05740484007800e169c047859308a214d4247867f199203c48478d528243001c05d8117011e121c2d385a30bb6173c09080910a6a332442b8f1e82431d8c33f818b093615842b1846b08e61dec0d08ac915ba11f47b740078b4e05b40c581170176) (ReplayFast.packedGroup 6 0x1c3c47990e3062a0ab42d280f900360b1c1f883db0eee136c1068415055e039200dc067002a006c019803901c611943318f2e858f3d8411180670d061d742ee8f5f1f4e18aa156c45100d2010c0038593035a3a5c0b688411c4a221c4258e29064e00e40c58f5f1cb1084603480070be61e0c34a8211008613d4212830d1b1a08d6228848d00ad084634a80070f0601a42f98d9702260844378907f0616407a108c0690392178434a80070e3a23c445c84e90eba1afa0fdc5e108f23aac7388f5e833f1a7c01c417d8c4241020bbc11309f6108a097c3f30316105c544411d9d32140439586b4822f3774471410786823fea034c0070b2612441748117025e1244020800703f601a4030802d01de041c2d2817d0aca047448e89e112d2118c22c8176823b05f42b285610aba04bc003849103f601a4083859f0b4a03bc01680610082082c10a811d0422044c7bb85f3033e200c4008889111e205c14e844f09da421468b801d063a355c15090d2833f044c111893d1fae0d641d6893882fb001c097849103f601a4083859f01de00b4030804102fa082c10a811d033e084605b89290da9067e0168061092201040898f770be6067c276844f111e225c4018829044624f449383b71fad067e7bb81131a2e058c18e80471b06073c6c88674823b084408e8a23023e298a08ec211023a046c566417d825e001c24881fb00d2041c2d280ef005a018408b8041123a27844b4845902fa118c0bbc207042606944c789d3065e05dc213887d033e222408e89f4833f0edc16383f682fb04bc2d2800708c6084c0c9817d13a627341f8835f06c226fc4ff87770d9a3fea083c0ef020e06244be856f033e15642d7406983f6045c2488007146a2604341875d00d203c42d785570b021dcc67589ff05c2142c12c869080d3045c4c08a35007207ec370812f0922001c2cf82351b6a173c2f2806909f6138211ac11703f6167c0038db50c3a26043ae868309221794156871d046a1d246758cef0d22093c39f42358b96148c765869080d31d7434187730ace33ac0348191019507ee08b80410afe12742358e8b000e15fc24e847308e212442c98061005a03bc23e868309a6226444d88231032249c041829d04fa0a0c6c34117825e01040038535022e15fc005849d0276117c22e85610a9a11ac23985af046a068600380391b921dcc2f581a10416040468f8d168343001c3ae8683013e028410381971a2e0bf41ae8edf17d5045e22884910082001c2c981fb0d06045c23b8d930b6a17cc0d084b6822f001c0fd8041025e1244228853b022e171c31886a10d0600e422e85351b92173c2f386b50af21c740358ce91dbe028235ac32521c51a862c98061005a03bc48e896913ea27f4231811d0426200c4e9889b0f8613520fdc00708a2164c24881fa8c63124418b81170b8e12440208631046b114424880070b2611f434182350be6364a318c45d0422001c08086830d222b4466985c9824a29a22e3c491000e03c42d7856d0ade118c083805b02122a3c1708ea50d061d74675446392d227d4092897c822f14ec29a812f0922160c2cf858101e2045c4fb898f13fa28040d786e50f363ce21cbc5e10d7d04be2e3846308f600b409783971d3217842748431110237dc35a45c780820e5c09784630b8e173c21f801708c6043c1cb80410d6a1af444b8223108a11b47e945c7800e14d429d84f50d7a258438e8e9888c704bc2e783970082118c3508db50af237022d3c4510b45118e2ef85a7025e1a4c1cb80070b261e0c18686831d321c743ae86310f910f560c180a8825f04bc29d849107aa043c1cb85f309ea0cc44478897108a11b42d38dc10df626021eac3970d6e04bc24880ef00c20e5c0208827016e14dc38d85f309ea1ad435e8d890b8e249447a813f0de904be1cb8041025e0f5435c881b0d76172435e822308c63f4235ec02d00c2043c6bc86b48b9300b4030818f07b1118e1ea812f072e0104011801700ee38440168061021e001c2c985f309ea1ad4231888f1b12167c441880311ea124424e85bb0b8e1bd44a98fd50e3a14d42e446bb8d72209c1ea812f005a01840878397008209f435a888f100603bc248822306a234a431082748d730e5c35bcde10d6b17cc359c4f509220cc21eac397025e043c1ea81b100c2010441380ef092202da1ecc0ef00fd0f566ec846c825f043c1cb8041025e06c418686a100621acc1ea8dd920310f561cb830d0362001c3c1804110ea0f541f8862d04460194405884120310f561ec83d5053a0a8419f8d668d6711441cb812f021e43aa350c10f0d42114487546a1861a001c3c18593130214a434a871d0eba18c434187c88c63043c485890f1c4a20b473186bf02521b02315c6190c6a18dc23b827d0502065c05245a7872e01046e08031021e088c032862a825f043c1cb8041000e370411180650b4e04bc018862b9006223c821412f8446260401c843b0a52186434a871d0eba11dc3418635119620b435f86c1025e201a2d9c305032e0ffc2d945a780ca088c0878397008211442bc80311006223c2d1c5f309ea11322bcc4510446001c2c98039092217cc3418d551b26223c23b8e6b118515de01880128a8f017c0328fd0899f0fcc20b8f9488c703b40d5816d0312202473e444585a2106a1dec5f91b521c3a1cbc041000e)) (q (ReplayFast.packedGroup 6 0x125c2d2801b03f6179c244843883f701a429a8057011e17cc003859303f504be27f812e811f01a404785011e65084e28083988423176479784650865068e16e841a825f160c798408f80d2084c29a853700ae12340d18211060a04bc03483db011d04be09780690036069c109853500ae14dc24681a304220bec003808f07e2063c83c886b06d104be03482130a6a015c29b81a3092e13f47b18225025e0d641ab903e844b01a4109853500ae14dc24681a30422188403882b91b0e089400d90271211068e047806904763d8c19f801b055a084c29a8057092e001c0d1835906ae169481f42c7837a3bfa109c213003601a4003808f058e0c5e3af83f107b60bf40c7836d10d60c46466816683470fc43af81ad031a105c188856f034615940bc84ce86231d7c5608f99155d0b1e10982ad80d243a411dc01b00c6088c0348007005a236446381678d06069c0b34213800e1cac47986970bf21c3c2c0879b025e09ec109815d003601a486e813b151e08ec02a805b1bd610540c783f1055a081c29381a4855b11ec1ef8ab484771a5c232860b0db608ec6c2427b8e561a5c41086fd04771de418242138b5e001a097c0070aa216942b6856f027a06b4097815484231a5c18b86fc83f71234212416788fa17743ae863e82bb095c12a8069000e05740b384510a6a14ec23282bd04f63df438e838b14ee06f41888b230476303a0b3c15d0b4a092412b8255049e006c034800700ae123424b82ad057a059c276853703f617e46d486a90e221a0c23e86910eba12243cb8773199507ee2f9871d0d2a07ec1089061007a010c089831302c108463bf8783057e0c4420183e883f717cc0fd416780ae12342a0871b0e660cec19b85f31efa1a540b381fb837a06dc1868783008636320b3c5f31e62010c830877f0f060afc1f4415d84aa093c00d8069000e03cc085815d00ae15fc2d7856f0ad6059c229847b13bd059e079843b0dee14320aec24f04aa006c08580f304ae01a400385350a76119413d82bd0e3a282c27a8d9702cd006e003801b042614d429d815d08ba07ec127827b057a1c7410841fb803601a40ae81c902da084c22e80390a6a019c003832701f607ec2bf82c6864f1a0c3488a7509ea368c1f9841b149d07ee03381fb0b060b1e2d7856f0ad6027a0b3c1130626059a0fdc0e5057e11141f981ad144d0576109853b0a6a114400d8069000e07ec2d785830b023cc40ae83bc83f715b42b7850f151e07ec0c5841d1cdd07ee0aa81fb0d3d084e00d8069000e015c246857f0b5e0c5c51a42118eba1a0c3488d1500bb15b42d785570ee5006e02e853b0a6a01a407c85a500ce001c163801b02763a647c482110072179c74f8d8507e20f6c1098779110a23cc3a485308423114434185df08f23c4c69788cb1ce23d7c0aa875b1a69006e02e845100d2001c00d8e2903f734bc0c8c8cb0d0607ea00dc069042236a42fc805d0a7614d438780f91b46438c197801b064623cc163859f0b4a019c003845f08ba1b84341875d0bba0d8471f82230c56186421188c70ace36e40da819120ca0612108c05d0a7614d42288069000e17cc38e86951efa08441ee89611cd63ee2163c05d0a7614d40348007049e095c28786830d2209ec7be82bd0e3a341a15ec5e70e7109ee124825704aa093c6d486a921c5017603480f90b3e1694033800700ae0174246849704f6093c12b8249057a109c2fc8733058e0d7c01c809d013e1a0c294875d04fa11dc31f88c71bee0e140e48da90d52438c38884ed0f2e0cc471f903f064e436a1c2c1bd0806085a1afc27b084e1ccc15e806900ae12342298e29110237dc1e38540858f09ec15e8257049e01a407c8007032e1d7c3418dcd0eea1a446578b85142e026c25e8cca857b2604156c06900ae123418b427b80d2015c246827b05230c5c4c0427b884e023c156806900ae123421383170072001c34185f900ba03e42cf85a500ce0c9c0cb8e33013a0a44147827b057a14dc1af42bd9b521c4419183f684f736a420f85f9092e1e5c33080a704f6012c6e842ad80d2015c24684270a520c5c01c80070eba1a0c2fc82bd00ba03e42d280670b2611640e48043055a170c1638f61032e18ac04e88c7119a0a441478df71222113c276835f0efe1e5c32d87c90ee61ab467e435f9b521c3c6ea87310d510b1e003875d0d060d7c31483ae855b01a4003875d01f2019c15682c7070a0ed4109877507962e5a22cc08f084f01a402b848d01f2019c00385930be614a421280391302084434a8f37058e13d4198888f119202ec1b344258d06114c29042bd80d2015c15782bd091a017418b83f79ba236d21b0c621057224ba02ec0f900b90c9e3ae85bd0b6a0f6c6e6862906c10ab60348043042236a42fc80070b260c9c246835d055a0b1c1c283f10ebe0ebc3bf886510de37dc48a844f09da1c3c341871b0fa10ab62bf8007035a0ab42d78551146a04f4274845316150e16034821106ba001c16383af07e21d7c1c2435d86ba00e21d7c06907b6001c1af8360870b001c2c9886f122a1a0c3e6436185fa35c21afc0691b990d76229826a8427084c20a82d701390cbe2d28069092e15fc1088da90bf2019c00385350a76002c38788f321c642f420f803908be029c18a83231e7a1a0c1d78dd0864f08446d485f900d2001c1c285350a76) (ReplayFast.packedGroup 6 0x19fc07f80f9094211f4601848f180e11ac787849a8943183c3464463805a11f42ee86950be6118c30b848f0f0e116470b8f7d11ae23747798e0d0022241a231c1a721d202240c782fd0ec63da443583db06e111662ee86950be6185c24787871c2e235c6f08ef3001a113a221c28300c63eac85b44278886109a222c0070a7d110e02b848f01fa119c30786110cfe110666d8ce90a2a334a213c0ff01f203ac213800700ae14fc03684a309ea0e62213c05708a2123c097868109a2334c44c889b1bee20648118001001217240404425a06e010c79844239132226c6fb8819204600040048440883b02147e48372882f31746368443188d100e2c381cf0e010f761ee89d713b21eec4ed43dd87ba1f1c3df8a1687bb28443de8a1283ab075400343bd9b2e3e421dac1af035a01221d7c62104ea0a6c6b3438b8c1e19ca1b0c5f90f1e1a1c338435d853a0adc30c9032869b0a14767432f883e37446b143118bf218743cb8ff48523354451b8fee83df0cfc1a883430c324132068c61901a1050631082b30cf103461408e1f097e18da047c4c10a550176018880a803717bc3c382a71e4d001e06881ef00ba001c00d81411c562604246808f0bde164c21241a1825e33b20a0c01b011e17bc06881ef000e06840a0909f1655068600d80070d1e023c3c08681091e33b20a0c5810f3e153c2d7408f80ba03440f7801b000e1a042c9872b091e17c4047814100ae114421280390bce372423b84cd1c3222640218ebb165634dc86a877f1e7105060f7805d000e006c715872b0a82023e00d848f00ba034429a829080bb03440f7801b000e017427685350afa015c246808f0a0217c424d833108d6223c74588830d3d023e2f7878120fe023c47a405d8036001c340859300ba185c3ae8dfb0699017600d80070d02123c188805d00162a3c09784e919a504be307868a80bb006c24780070d021a3c3ae812f00ba33ac2bf849b0a9a16ba097c0d10bba006c003868f062214ec22881ef091e1a040978b2b12aa33a466980430d5a28ea097c59f0b4a001c068875d00361a3c188845d08be07bc2f8848f00ce1a0424d856108d61dcc0d0812f15060504684431183de034400d80070d02015c2bf849b0ac2153423585af01f21a3c3b9875d142e332c25e8cae825f03e4033820706ba027a068c12f03de03441c5412f83de034402b857f091a006c00386810b2611ec2f8849b08a60d846c9854d16a604bc44c80430b5e16dc75d909b0f0a190a097c47b0d022d4c26685b71d590346188829d03de006c003859308a214d4068861b05460ef47d08681091e17c426a88991bee3aec2258f05008604ba068c1ef0036001c1da81ef00e20c4414e801b000e1a3c06840e99df2361a068c31908a21a042c9848f0be2034401e847d1b25034607480e30b06082c2d7810b0ad6034465c431980aa016c071431180360c641d783dd065e11742478310865f006c003853b0a6a3ae422881ef0d1e1a0424785f10c920cbc5d688d7056a37843d08f5487bb0ebc1dec1ef0036001c1dac57f1c56126c2b0854d08d60e121d7c1ef00ae12341d783118036001c340859308a60d845a988990b6e3aec18843af83de0e2e02b857f0036126c235854d0ac2001c86c83858d021a3c23e877311890c6600d861b00c60c6482f436188f6114c266434d8f021c743e443198036218446f848f0623006c0038681209107be188806500360a9430d849303de03bc23e828312f200046bd41ef862207bc00d8c8f00ca0a9430d82230632001c34089810a521d74702827d069a03ac0788197014611dc31a88c706bf3aec458434d8036001c0f78529063226043ae84930b2602ec2e84311863207bc00d8493000e1a042c983110c2e1a3c3b0834d13021dd4675835f08d63a2a0a0c141165d0d36077847d050a134c5aa8a9486230c640f7801b000e1a04347834d21b21d7418883610afe12842a687730176332a1b0c0070eba006c347831903de124c340904519d628d43b943118926155c2a7855d0ac2188c250904506210d362b5834d0aae15742b0862309120c421a6c56b0036001c347831903de124c340834d091226043ae877319d60d7e2bf84a0869b155423580910f0a1e94676433b81d603bc14688e0865f1a046768eb117610ca6087857683df14ec29a84510036124c00386810b2617c40208d931aa611dc6fb8de11132235c26a864b01de22c4152806b03de40ec6a58328864f010405c4311869a2162156c16d14c107ee17d82fd2115069600f8efc825f0714691408f8f0217bc4608d3680d30ae403880e2803704bc0fd85a50b3e01a404781ff0036069400341ff89ea010c2f985a3046a0cc20d2c10f0086223c44b8867108a05743108f63057201c46c390e91f720d641ab833f04fa0fc40c787830bd2073c1b481a502522b5a0fdc08f00d204bc27a80430be6006c003859301e607ec246844f112e211442a816d1e9e39d477681ff21d20afc84141fb8036023c034812f09ea010c02b84510b46223c44b88451c16068e7dc815d8446018c016810f100504be047815d003601a400381131e4607ec0798189025e0fcc3c185af0a9e15bc0e78ac3034626120fdc06902263c8c04785f30036001c0fd823b90260c4447a4225836e365c2fa866b1a3e03fc06f41fb80d206dc798853500ae))) (q (q (ReplayFast.packedGroup 6 0x65c11040498ae634fa006c00d0cfe123c085804908f22a3c00584a119720f7c03385ad202e3af20dcc8c7119637dc6978115a01a408a063c0070e6e0ed2024c0490216123c2f8800d08a219fc30b80c70086408c44788971bee378443388c9108a226446b86471c2e0a7408a85e707f603940d481b900ce00e46e484771b8e364c0e081bd03e2166c86241c18bce00e46e484770c2e1e1c1dc8785078a1cac34b88210db61d6c26d82fb06d60db413e81cc8373123c33f85f10c2e114406380432046378446b8647053a0034085811507f6039470b888f1192219c024847d03da06f43c383b90f0a0f14410875b09b6063c142836e822b123c33f85f10c2e114406380432046378446b8647053a223c464810b0bba04540dc847d04e618e20dcc1150be2123c22880c70086408c6f088d71c2e1dfc44788c90092001c085800d0cfe185c03380392076069423b90931c6e136c1118e6b203504562f8848f08a2031c02190231bc2235c70b877f0cfe185c3238897108a223c4648049000e00341a782a30f0e1e1425181150072069474b8126834b17743b181e4824f065c55341158bba19fc30b847d03da18d43ad8763081e1fe2063c049021611446cb80c7022a072408981ed042606dc8428458822b042c7b840c78092042c247800d07f604541de80c703890456085800d08a207b417340c7822a179c01c8ea516560ef46e481c1038e11dc2408cc721aa031c3b28f088093042c247800d08a219fc0f084611d0a069415283fb05fe00e40dc8b2b077a01242cb81c701ee049c67141b9891e06e217fc10b054a0fec742848f0be20034228867f08fa07b466982e7008613c46c9806d0a3a33a2173c6171b2e06dc07280e1053a017c03888b1050638e2152c1a508c2042c00684510cfe185c1528d9705ce13b427781c902260c9427b81ed81e607b2173cd97091e17c42238df71bc222a446b8647053a0a8c03880df09ce39840db42a5834a123c22881b9905e13c444b90cb108a43420d2ce850216123c2f884510cfe06e409d82a51c2e1dfc0d2882f09e2223c03682e70b0a14242ad849a85cf17c430b895f11a50696247867f0be2185c228810b03720a94323829d1d0a07840068d97038a037c0d2801700e6019c24d847d0a92154c2ab8585091240242778cc2854b123c2f888d71bc2111c417908083733a14085848f0be20034228867f12aa06e414e86031162235c6f0882f204906e607281bd038a05c4534410b891e17c400684510cfe185c6a9849f112e378442288d70c8e0a74153810b1d0a27ec72480f1163235140dc410b891e19fc2f8861708a2354c6f088d70c8e0a941538e171bee226424f800d0216128454782e709a211dc23e806b1edd0b9e25082db054a0a9c14e80ef1b49042e003877f053a27ec72480ef01e22c640dc810b00da14e427a8d488217338c3bf8ce90f623bda006c4510cfe185c07582e7001a124c2f880411aa6127c6fb8de11132235c26884d50c8e385c23b847d08f20a7415382a50efe01ac01c8fc50b26016c8588f8508ce165430887fc818b06c4855400d8882001c1d182ff00e2031423b82e701d6114433f85f1091e0ac445884d11c2e0a7444c889b0efe37dc81183c7001a10d42138ce3207a166c08587870946025438b8d86886b185c09d800b117a107c21a8f4488830e8c17f8071018a11dc173805b01d6114433f85f1091e119c26886111132226c6fb88c9088e13b427784411e5a04ec2ee8f52897f01c460c43a3818a11dc07584510cfe237445083a285ff031417f84bf01d6227469784ce89b71d6c70d876c899f11dc228867f1e260ac40e444bf818a11dc07584510cfe0e8a1dac4010fc10bfe062847701d6114433f82ff0747123c26842ff80c60a0c44d88191af90b9e17084a084e709f413941d1919e38346be410b818a0f7c219847701d619fc30b810b05ce430c1518e151c1236e443085b50bba231c46f90750c763a4c393875b03a10b9e06283df086a107c867867f018a11dc07584510563123c02184d11b1e408a085c05b097e03141ef8435083e09f4142828300e20ed46c182b11c4e0b9c08583df068e044c08c8279061a174c2eb862505e6122418182ff0a92096c308845d0a1239a2173c071018a0d1c17382790c4a12242b9857107450ed61418ec6855b06240424273850a0a0c1a2807104e5031606284cf09b5031633f80fb01f2128406283b508f20ab47b843b5876a0314033841f1f6a3c6a1dac0c501f6128403380f901d6114433f803d1b2e0324811848f1bee32e444c847909aa165c81d40c581f6128403380f90cfe142c23c841f007203dc01480c501920ed42478b188a1703ec25080670cfe25442478cb90016032427dc03901ee00a226dc4a109b513860168ffe89b719fc23e894f01d6114430b85f1091e134465c8899113604ec06680cf1bee3aec46485dd117a2c4c5d2844b0c8618e41e78043050a425a267c0fb097f03fc075845103db11f433f85f1091e134444c889b1bee206422580010012241a085c67f02160b6417082d305ba2d245fa84bf01fe03ec23e8283180601c46c38625091215cc2b58aad03da304225fc493093e301a093ce41000d042e33f84a1126e016c2478c070016127c25f80cd02162bcc01c812701ee024c2358aad0936076c2bf8c10897f) (ReplayFast.packedGroup 6 0x1e1c0ee849b1b521dc20eec42108e2358a0e9c01108ae0744025800d0cfe329c3ee868d0fd232b430287631da63a8c64285851a410746008800d0cfe1a3c2ca8ca6838f00442ca8409081e115c02585f1091a003433f851f0a4a146c2238de111ae385c3c38c9b0e4e1f943f78763195d07160088457001a165c0b98a588373065c10041158312070a06dc27d05063b12069c971098e296a062c04b08d611cc7b7409183620522025c00d00ae024415380110be2367c6e788b08023003433f8617009602ec06d801101a61e8c15385f11162237446a8db71b3203146d48325022622d417c401180960034008849f0121006e0788114802317bc06d80bb0096124c33f86170036237446a8db71b32031400882230cee2d0a008c04b054e124c00d88dd1b6e02f405d80db022a0044030882a8023012c05d80db054e124c00d88dd1b6e02f408a86170cfe17bc06288d5083e00344c080390226377c6ce80110ced045607580ef022903161538493017a00fc0d880c5124e417407581158072049a06dc6a7009502ee00680db022a231c05d8d410ec61d840d2c737028b001c2a240bb81b6045446388170096003433f8617017605140a7c06104e1051629489810ec618d208ac04b054e0d7a05dc00d0175036e006809101a7127c02540c98ee2126a025c0c9022a0a1413e800d0be2012c02b81c501a601c46d4834704f219f431186250242126c2a4858509120e1406d4115801a17c402580c900ae0714069847d00e2123433f86170c72231c46881b91d7621bc3238e17053a36a4090811508e235bc0a7857b067e0ee40c78588822b003402b80c90be2012c0e280d308fa185c33f8639037236a4090848d118e37dc08a833109da233c706849b0a92155c244838501aa3f92090d0d90bce1cac2358ec0822b185c00680570192071423e867f0c72233c70685f10096034c10980d581e60ab2069c47d001a015c246867f0c2e034c13e8639118e37dc75d81ff1c2e1e1c7ee8f1e81a712fc866847d00e2003402b848d0cfe185c25f80d5022623544648639050a400422c846301e63df2064c04b00e200342f88057091a19fc30b852901a6032431c827d0242035446b8d2f1bc207fc0e48453022904860258617001a14a4069867f019218e413e84bf00ae048427685850a02126c83984711a7904860258617001a14a4069867f019218d402b81211c6e1d8c06d88908243001c0068ff881ab19fc30b86471c2e0a743c38f14819300342f8867f00ae123430b88c71d76191c14e80d30a52012c03880c903723a2c235849b0b1a037c04a80d51b0d036e2518f2c81ab17346da40c9801a17c402b848d1d76385c33f86170c8e37dc0258007007a365c06480d92046113c0ff84ed01aa1a3c32240d58efe0a7406d84c701aa264a06dc77f053a2ca406ac3cf1b85034e00681f8809700342f88057091a19fc30b80d3002a007401e8d97008a012c06480d50a52036c23b84790c8243247698f6f013e172c09088c71bee3aec22781ff0c8e385c27682a30efe1a8a090c27d000e185c31b8ff3034a1d6c147838f1ba21cf43f040db801a035429480d300ae03246cb8015044617c4003867f0c2e036c31c827d1caa11ac2d6849b1302161471b85430946315c0ff40db801a035429480d300ae03646cb803d003e17c4246867f0c2e231c0dc8df71d76260422781ff0c8e13b41518f5121220c7c347875d0eea30540a28b2e81ab034c006805701b603642f8848d0cfe185c23e828300c604840e282a30c72231c0e38ebb1b72385c134877f067e0c7c1f540d3801a015c33f861701a603ac0fc80d5050607440e2863883a3018c14181d0838b00342ee85df21b211ac244854903b9035600680d303f203ac07c80d5001a14a402b848d000e19fc347859b194e17443ae81da81ab034c07d800d0a520354151805703f203ac2f8848d0cfe185c0e986390c6a0784140875b09a2100444c81c51d761dfc70b41d3801a14a411185f10c2e231c300800d03f203541518529118e37dc0dc89810d2a128c85981d283c3034c07d800d0a520354151805703f2088c2f8848d0cfe185c31c863505021d6c20081c50efe1e4473c88d51cd6076e2298980838b001c3fc87fb0e761a3206ac00d00ae034c0fc80cf019a03ac11185f1091a19fc30b88b10242235c46e88d50a5203e441a88a11192134426986350b363bcc22980d4837b1cdc0aa40d58446260473584a30d621abc3558aeb0392076c39640d38446003402b848d0cfe185c069829d01aa07e409085291162235c46a88c90c720a0441a8d2f001a14a40fc85f10cfe185c77990ad0a5218e413e8635130200e435886af013a07240c3872d032d048630b828300c6099c6dc8861118e237c25240d3801a015c33f861701a6037c2c681f9024206f469090d90bba18e413e8283038300e472a41bd801a015c2c6849b08a611ac5cd82a30b5a0712090c00d01a6037c0fc81210bbe06e622981b88243231c75d800d00ae163424d88b108d60a8c0de81210389034e111800d00ae123433f861700be008c00b802508e6034c033847d050607048528639118e071c6dc826709360a8c2a485530aae40240e6c02d11b1071e141847d0c2e231c4678ebb1b7238346a58e791d4209a43bf833f07ce10047b384088383019c33f90ae8217)) (q (ReplayFast.packedGroup 6 0x3405985f9027e036c3ba87790d2e15b42ba857102ea1a440ea8415150e0ce437e8479158e32fc0928a6083ab31345ca847d026a372a0bac697001a17e41f8868304b2095c39485e3020a1054752847915a624ec0ba40db827e003405985f907e21d8434181d30d22193c32d860904ae036c20a8709128217620e9c3f1178231dc20a8419066a082460a83c9165d04fe00680b30bf21d84341813f038e1a445e081cb8ce20a8431041c78bf20fc43b08257082a31dc4a08b970c120a843108d62827f0fc43ba87790ada15c409f86910c1e183412b81c71da6105462587b1189d04fe00681d10ce902ce341800d0f0602cc06787750ef215c40e386910cea04fc66641c7819e15c43ba83f104b2095c08284151d4a11e462840cf87e21d843418c7d019e3462059c7610d0600340e785490b1e162c2c3877901661a4432780da81672cbc67580b31781036e1f88761001a096412b85f5020a105420b83f5172d00f600680db035600f43c181c70e921de42a481ce838f0fc434189dd019e28620d5c61d0c421de415083410aa20d6c4d6403d801a17e406d8775092200f43bc857103a227a423c8eb481b70fc43b08683142e276c067c69104ae105201ec5f90aae15843cb849d0cf10086006823f048609040678239003a013401080f10356042401e81cb1312261c18682a107960ec43108d6f132e262c1a384150f1d00f600680cf047200747e9800d019e08e400e803d009a124401080f10356036c00f80651db620946cc81c59b5207bc17c40db89ea17cc7db80c580ca3f4a010c00d019e08e4248804d003e007401080c51fa2088c30c80db09ea17cc19890130cee223a06dc00d019e08e401090a3018b008406d81a9001a033c11c8491009a00f400f8245048608fc0a080c50c420a8472e8b87038a20920a0c58d093a158c05440c5801a033c11c8491009a17ec122823f03a5008606d81a9001a033c11c8491009a00f401085fb048a08fc0a080c5038e074e33c86730b1e1a44054878f0abe13d418685111809071e2e685d70c420a0487640c58282003406782390922013401e823d045e091411f83d1018a0194149828116762d1c5bc829f0d221e5420483e300a207bc196885b07fa378443d88631d2a0c3a0a0c0db001a033c11c804d003a005411e8243047e163424e856308d602a47e98293028203bc08281e88283007400a80a10406029206dc00d019e08e400e81411fa60034067823901b6074400e81410c4235bc6c3804d0042007c2fd8241047a08fc0d881c70536077424e85570b16074c0f087631d6a07cc0ea41e195ea2bb41e58b3283bb00343108021003e158423581d303aa1d8c57a83091b59075609a813b1d6a114c58341d38ef6380c74c86d305e907462a4854d0939071e0d8828d06fa11f47a58dab15dd050600680cf04721244026803d003e0914121823f028206c41508e5d16a22b944128281038b0c346cc88b51a85050606d800d019e08e402685fb047a091411f88470d061a440a0867107d2187c30e83ff093a0a4c14087610a921de45c2414184461244006858b0f36127427a85f30ab611ac1988511111e330c735813f88fa04d206dc00d019e08e4248804d048a08fc06d8141108e0f443488c07163204fc534414183620a8457440db801a033c11c8491009a17ec120823d048a090c11f8621018a050433981b10d221f745748af907622bc2067c0cf0641034e5ac858d1dca35ba067c31b09220c8c2f984f50662225c42280cd821e11b2062c00d0c4217ec120823d048a090c11f81410ce61a443ca40c38b52001a039c27d050a3b32025c10f1e2620ec0a8401188fa11e427d400d80961234008800d0cfe17c424f845700e603ac06180cf03f2134444c889b1bee206422580010012031407c80830846036a062c0110be2012c246845700e603ac33f800d093e07e426888991bee111c27784ed1d76385c45882b1019a07142cb80c5093615fc6538b0d05c20f3c346860d0d1101ce0e2801108ae012c00680d300e6165c062849b0b1a15fc58689e503c6310a062c0110b2e012c006867f0aaa153423581d5190a329c23e847901890716008845700963cd40e840738022115c025849f0be2123400681c500e6164c2bf87db0fda126c23581c703ba112c2239039000213b427781b7084a11d421c41c78022115c025849f0be21234006867f1da6364c2668043113206dc6fb8e8d038d01ce0e2801108ae012c24f85f1091a00340e9849b0ab611ac03981e11da632140f284471906378428488d71b2e06dc74888b083cb13bc28c872719110786025801108ae127c2f881dd20721a6a0eec5dd0096127c0398471002219fc30b888f1bc2220c46488d70852031423e8aa11ea5074e025858d043d071e0088457001a3b4c61e8c8d160e320c1dd84ef09e21c9c34441c58022115c025800d0cfe279c0e28ca70982321c235849b0a92155c2c2858b0b1a122465187fd0ff6087427787270ef6065a0e2c01108ae012c006867f0afe126c23581f9190d034e00884570096003433f80d30afe126c2a6846b03aa16a420787eb0fe632bc6d98c8681a7004422b800d0cfe07140e88411081e10240e981c701a61024208801108ae17c4025848d001a19fc30b87ef0fba1a34304860503ba190c65988d70a32378422341dd8096) (q (ReplayFast.packedGroup 6 0x18f454c8477014601f405a426f8aa2060c0bc83a1073a1dcc182424985a201ec028800d05aa0b441698251048e094c12782b303e602ac03d82810506065c05181ab045107ce05583f303e60b4c16882d503ae08a20f9c3f303e608e62cd81d7172507ce16f817a81a70aec00340ab80f6003432d866d015607cc17180d3035f05ec20640d3801a034c0af80ab0cda01ec11f8761027e0d045a08b350e921de42a8835a81a701ec006866d0cb607cc17180ab0cc206bc069840d050a08e20d7c1a70471034e0d780ed130e266414180d283e702ac00686610cda196c03d81f30472069c1418d8700ee08f62c5849c84731a0c59f41f3820205ee341859b03ae2eea055c00d015607cc0bd815e83e702ac16e807b03e60a0c150805107e603fa0f9c07b01560b740f9800d0cc219b476641f387e20a1402841e18ec20a145c240ab801a196c03d8683038206ac05541c184a6094408d815f0542070423c846508a6321a08dc47d16e627bc07781a6815701ec006866d0cb60b8c330811b0156361c7a5807081571a0c14180ab134603cc206411b8d0601ec006866d0cb60b8c246815f0542019c055840d0b362dfc12f8c3306f20274174803881571d84140811b170901ee16c82db05ae07cc055807b051e1d8434189d918ee077408dc749103902ae0f982cf05ae0b6c055407b80f607cc16b82db05b2046c1ee82390d0631dc637875d098e078211cc2d900f607cc16b82db045108be2b0861f039e17e4339411b85b2046c14382a100f607cc16b82db001a089c114c68313b2316425a8c6e844f125c23e8683059a313208dc1f305ae0b6c08d87490ef215c423e86831899046e3b081f305ae0b6c114407b83e60b5c16d807b044e0a1a03dc1f305ae0b6c03d811b051e089e3b0822704531a0c63b42278e9241a208dc2cf05ae0b6c006825304a2040c15080ab8d062e5203dc619044607cc16782d705b209f43bf822700ca3eec150885b1b322e3c4d78873015e02ac1eb8ae706820a3c0768207153628fc03d811b100d089e003825304a2080e233805683e70b3c16d82d904fa0034129825107e60fc4143828f0c32018c0f982a107560edc134885b1bb2080c003810301ca35140db4103800e125c22b847d02061a0c2338c8684070fc40f983ab07e60b5c16d82d904060e6c110420384060e0c1104203840630cc3de8c3484071efc3e38c388403163c2c580e483e71a0c1f882870c3209f4147806304ce36e446382cf05b60b644db81f304062f0410087bf039e16045dd420384fa1d6c1cd863b00fa2a7a100c3f1050e186413e828f00c6099c6dc88c71cae0b6c1678bc10eba2084521816f07c107ce1f882cf05b60034127823f0ea61d3c3a48797171a2f041d4875d17120c1417b832b022507c6141819683db0fcc5a78b85075a1efc571820716fd07a63a483a083cb0fcc1f8819683c72fb467f81291509075e00381d70a9216aa0f0c13b18890776129825103c2313426084bd18de077462241e184a6094426584c90986312c61e81dd88ce001a0eacdf1000d06ae6fe8006831b3abc003417b854203ea0afc621047e093c128815e82eb1a0c20a8257066a1a44608415f84a63b820acc491064d0266856841e8043022c01e800d08fa05d414d82970496089c08280211362246c1db83b107720eac4c689c313e6272c0c182ed0f2609bc05481590051008604581750536092c082800d052e1884114824907de0fb40bd802101320632010c02103560cac0af815909223d2c10f89f709de001a0d5c3df083e00342fc8d6282f70f7c20f808b02ea0a6c1258105001a0a5c310822702f635bc01481ab05da063604581750536092c08289ab076e06320d5c62101330ec404c418d811605d414d824b020a0a141f783ed007a00344d583b9139206ac3c7417b87be107c04581750536092c0828227052e0fbc1f6802300ee05ec69f417588fa06341db849102e9074e0c78a98831b0a140e9408b8042003404582dd05b2063409f805107de04040e9c49108fa2cec7a58b38827f094c128824f050204fa0c6c08b05b20b74006825304a2093c01082a109221884497847d050a01441db817580c2010405b8825103209c2045c03d001a1a1c0c682e302ea09f41f7808b05420edc144862106c206ae248806108fa01042f98fb7016e13bc41280070442206480a417b820603d62b98220811700f40068687031a05d41718247136e022c144862108fa26c404cc18f12ea05ec761408b922e18640328341053234c44d6885f1fc636dc6ce808b136212a400880f51365022e48b809b011602644ba802906c60bac4d4418d807a008420882d7031a0a841408998831b094c128824f001a188449782771b0e11f4142818d003a008c012899f009225ca0bac9af05c60a84144847d13a23d2c24889d2807b0034341876107e200f4059817505c20b6c16f81ab133a0d344d741758d061d841f8803d016600340ba81ab13b226dc16b834d134505d61298251049e008400682dd05b22e5402882a1027f0a14310892e816702cc63b82dd142d02ce17082df13b500f61f887610d06003401e80b30c3a04fc0e986910c1218141268257082a25045cb85d905421d541d7413f87e200343a6874901b61a441268257075e105415083411715036e2b08557093a19d2059c3f10d06) (ReplayFast.packedGroup 6 0x5c16f82db00560fc4028cdcd00a100ae00b801500ce00340af861904a600ac03d8197019600e436f8d3480f7003400a80fb055e019c03d80e30932037c00b82db05be057c01283f30b36075c11c805118e6097c3c183cb183e2fcc045c183027a0c9203dc01705b60b7c00a80fb001a0abc012808d1b2e065c0b6859b03ae11a2015c01705b60b7c00a806701f60034157802504a609443ad875d0056015c0718451011a365c0cb846508ce1644410402b81f6126409d81db011600ac0ea81d700f5022e3d687bf189100ae65687af1885005e00682af0d06009433a8499002e00ac206859b03ae05ec6898783078a0f3c6198b2906f6060c688813d0eba0f82015c01705ae0034157801501f61a0c3b08dcd07b62e1459f8b4f110a15c40e04017802a03ec00682af0d060b8c14783f10ec20f6c61089d918ee41bc0ee40158d060094006808b055e005431080711b0e3e0c16d82d707e21d8433a822718ed0056006808b034e0abc23e8683004a186401580eb01e642bc055885b1b7237646f088c7152a059c31d840d0bce1d6c05882db0cea04ec21f8015002e037c0d481b71a8a07fc41040b188fa01443df87af17062dd403c80068157018c30c814704d2099c20683ab078a014416d8c788057018c006808b034e11f4341802b005e3e7472b402b8056003404581a7055e009405580b10cea10dc059843e8057018c30c800d0116069c23e802b0106205c6b48db911a209a40b3869c8167123423e868308a204ec2688b5502cd02c616f82db05c201441dc89a681571864006808b034e11f4270408b8082124404540a18c320a84801408b80c203bc045861905420a0c6bd408b81de0034155862101160a1c766407d8ec20fc4006815f0c320a8414083411f7636e4432836f030e092416b82cf171622145cb407b832e012614780a2804b0284059856f00fa012403d800d08fa00940d38a9116da049451c4025801a01ec0558025009201f405083a70d0611f405882e1016615bc077897b13d604944b340b381420e9c03e8049004a02ac03d800d0d0611f405882e10166069c077849113d102ce5b5899f096a2dc2058cdcb034e2dca050c0a1004a0a7403d800d0c4209d46c38071009203bc0458346814301f40248025053a02ac03d82a10506028407f820108fa2dac4cf84b501862dc2050c049050601f403d80d30b3611f45b8407d8092009414e80ab00f6003403e83f30b36075c05084890c3e11bc0588d8705be0a0c5ad40a180920f7c20f807d01e6075c2cd868301420fcc03d800d0a920e9c2b88573039e02cc3ae85e70d2e3afc1418189152d02c62aa822e814302c4024407d8092028403e80b18a9e158424440a18092009414e80ab00f6003417080ff0542372c3108d8700ee0e9c244407d80fa02840248025053a02ac03d800d01620b8c32a864f03560f7c20f813f04ee361c01180f51a7d04fe20f829d0542015c1008433039e358a058c04900f60b7c206868303c102860248025053a02ac03d807d01420b8c2068761050a2dec4d280b101ca08140e940a1803a0124012829d015601ec006864f07be361c1508057040210cc0e78d7480fb0124012829d00f600342b887730ef2103417183df0caa193c75a4049804a0a74055807b001a057c150806701f603940718201002a365c04680a103ca05e42b9813d032e07c4102876104e22d82012c0ab00f6003411f81f300fa0094024826f02021a0c0d581ed027e10340f482e3043a1954327858f039e08441d282730eba0c12139cbaf137612d45de42118ae21dcc34b8211122e26bc4da85d90f8a1b3c4dc42118d2e094c1288211126a2eac2ec84b10bce11945d04211896a131c4998211173909be006807b015607cc03e8025009208fc34181ab07be107c0f6813f0506069c206801b0c4209dc6c3801d004634fc1d385710ce60b844dd89af0f7e26d20f6cb3b167e2cf417084b513310126124868308fa07b402442498202028a0f6cb39174a0a0c17080a28093057c3108d8700e203bc23e8ba505c226c2012c07d03e601ec006823f04de057c31082751b0e01c40128249027e10341c380490c6618bc5d282e101de26c2024cb9703da2e9a012c6211b0e0094011801d04ee0122137c07d03e601ec006861903e2092423b857304de1d845a082718e921de2137c187032e018c0168d6c83e308fc09f81f0849301f4055807b16762ce40f68b3705ba12ac4cc41ed88fa079203ec07b001a094c128824f048e0acc157861900ca09241f8807d03da061c0f28283005a099c42f8e0d1ca601fa0f6c07d021a0944123800d04a6093c15982af00ca186411182d300f60fe4141826710b6044c01f802d100d07a63a981e880fb09241f88251048e0034129824f0566186415782d105a601ec03e8e4f1dce3eec19f828303ca028c1d080b58e921a6203ec249001a09441238253049e0acc0f9807d0506079416982d100f6028c0d5822080fb09241288247001a094c12782b3055e0b4416981f300fa217c7068065042e061c0f2802d07b101f612483f105aa0b440f9807b0b1e01f40e787530e920e8410381ed0f8e1ef45c0407d8b1e09241f88251048e0034129824f05660abc032861905a20b4c03d8797035236e4463885f1b6e36a413780a9064a0f8417c82f5008217743ae838106fe))))) (q (q (q (ReplayFast.packedGroup 6 0x74403d807d04ae183c01580a50152076c30a83f10ec21de47d140a9893e004403e860f014a3b4c12c86510cb6195c00a80ef1e9604144f9891b00790296015849f002201f412c865f0cb601ec0e8867b002a1d743b980a50c2a033c3c181c6814b03bc23e8f4b020a27c2015c49f002201f4306865f0cb601ec0e8802b0eba1dcc5e28bc70e461ec40038bbc8057127c008807d0c1e197c32d80151da600ac3c18ba317523d2c0ed402b8cbe194432b86970056115c229812103b501f600880150d2100ae498802a80ab114c40640498ab242e201ec78300571a5c42485d8802300ac01e801121b2114c01e802b00221a0c012ced3190d0046015868300920094008803d190e131c4f78015197e13a421d80551d1501260128011005600f473686830b2a12e4649807b0092151429e850108061e0c658404983620504587403d8d060094008859b00560034020803d015201f405287750092130423e8479094e18540cb8ad10072334c6e4812d023e04ac2e68bdf0c4e0e0442c404980561a0c01e8048814b00f4341802b014902a63ae80a58092024e23e848680fb33ac2538cca807b003434180250022166c015813b0eba074403d87731996130423e8a1700fa3464336803d0c2a2f0203ec7b518ee083c19e407b8aae158424e4049892232e2012c683000e00942d4856d00560054024807b0eba139c67e407b80f632fc23e84791d4901ee2728d771d4a015601a81048093012401581d700aa0cec00380250b5215bc5028983024a25c202ac007004a16a42b6856f0a9e075c01582a100aa01ec03e81d1014a03bc051809304fa18643ae84511f763a9442d84790bbe34bc704842c814b12444fd40939d1611e422d8c8680fb332c50b84ab03a233aa03dc20b067a0a8403d8015058208c403e8b1d145e0494545407d8f5e1ee40d883b31a2e305c2018c1280ab005401581d7000e00942d4856f0092015455e8c61024a293a02ac2a100aa01ee54f8bb5024a290a02ac215058a0b04118805506ee046c0514055841a085402a807b16260efc601407b88fa028c1c4847901ee0bc202acc2f156204945234049800e00942d4856d0ade15442a7802b002a0fc4341805505420d041ad8b8d0092308202ac1d70ec231dc665821508fa11e40358039013d009600385810afe0092024c2c104821052008c0110d0601ea008c683002100ce00a8415072100460158cc508fa00340158cc512c60054019866d0cca344c02482c1046208cc608805508e60042024c02b00d6331423c813500721d746888775051a21641c380a4806700ac6628bbb0c2a1d8409a87751a2100ae015846b047a1a0c02480330056063424684771a261e0c2fc8093053a01f4077806109a6226441181588127072c5dd407d8d0600ac0c6804908d61e0c02a8c11006600543328231058201f419281b1165216341ea407d802a21641f8817518dd01561e6807d1651014e6d48fb0809300ac235823d0b3600cc015818d08d6014c14e82a10c4219c42fc878303a212742c685850d062cc40d88d1709120122029c6830b2a00cc02980db17861e0c3d687b117822efc2b887730e55014e015846b00fa014c3d887ad0f6a1e0c019802b0cca165400a8f7703622c045978b2d0e6610541bd838d07222bdc1e08af304621bfc16082f7004609e2029c0330056166c0c6846b002a12742c68585166206c468b8231058201240778a191b0615a2024c0150092086410f8839009f10540cb4049802a025404984eb04360cd420a83468067127c015c00d0d0600ac02480150922338c2cd803300aa013c3a981cf0b1e161c0b28cdb015203bc4fd810500a60bb484240a994d2005418982e517be048c56881e5032e105462c4055836213d458c8cdb0b1e22540e7404f8be601042cd877f002a013c58c858f039e1d3c3a48ceb0f7e1edc62c8ce904122a1c4fd80ef098e1854733811312ee21dc44b404f985a00541e183ad077e2eb462c8c070cc60cd411884150582044c80088590d2a1bc447c8926806701242488ce30b2a00ac2fc8dcb175a198c01985f920aa047201bcda9064a044c17c4033805612442fc8dcb175a198c3cc89570092338c00a81b1163202a42a88563030606040bf804f0052122401b80330072358c6d482f90d52114c73b404f8466013c029805513f6131c649402b809200ac341849119c633b42ca87830f5a1ec42fc8ceb19d219bc2b8872b0c3a1dca03dc49119c5012600381d5035600962c1857d004a00ae3c28681092633b2012c675002a124400b85f90cde1a0c2eb86211632375416081b10641005e3c184ef19c100561288253004a1a0c00a8017005601ec1f981e50202012405780ab0162001c248845708ce324a058c49119c61ed467640ab87da02aa057c01500f60fcc080802b03ca01241f6800d02be005c15082d501560fb412982510442001c248845708ce2e7203dc015005600340af80170542009403d82df05aa0b8411c8b99032e1e0c02485f9195602bc2488b8e815f08e40c6821d00fb163424e407b8d0601ec5ca82d313b203c40cb804900fa02ae0c6822080fb1a0c4ec8c59045202bc0ea8583160101ee16881ae8057003400a815f002e0194150861904461a0c1f8876105020d047028fbb0bba177c6dc8ea510ca231c1b78a95031611dc03e4017801a) (ReplayFast.packedGroup 6 0x170c83e805b1faa019c07c80df021e411a02dce991d6a179c310861d0dfa36140ae83051d4a1de202cc30b0be6009400b801100b2055c190805b091a01ec228813b078e362c409407b802e016427f830b0642055c02d800d091a00942f9801100f6198433381cf0ea61d3c7b1807d08a6107c75a80a70d2a204c2ed88e511e101f627685f3004a005c0038011078e362447a88131a5501ee03d830b00b2055c276832100b612343c18017000e01f465883c7195a1f04165407d80f6005c0068025002217cc3c1800701160b947b1807d04460d041828813011b39ac478408b800e022c5f48a81025233e2045c4c503c501f661d84c5186d01ee02c830b0642055c02d800d002200940db85f30f06195c32d86510cbe01ec229809704763ad203dc01517462c444a583c3109230a417785d880b71e0c008801500ae016c34087a1091e068202dc02500222cac02b801709fe00f400a8d5f00b60cfc1ed8683112642bc22f845d04b60c0c17b85d70ba9016e01280111abe2cac276805b0b72170c031868308fa069c703826880b700940088b2b1abe17cc3c186f911ea23c442e81a71c8a239202cc011004a0e6201ec025002200f46cb81b71eae0c4c01ec5f3004a005c00881ff111e362444188f5102642b415e402b8226365c7ed4025802a009401582570d2100ae0088015083600ac02b8893004900ae2cd8017000e0fcc01580250022126432d865f18e608e43c183cb078a0f3c5f98c1f01162bfa015c0250b360fcc00b8007002200543c2812f0d16015c12b841b18e6162c79540258b360fcc00b8007002a1a0c637841b0672001c4774017802200542ca8017091a015c3418025112600ac0eb817114f900ae00a8011002e123402b88930022003402c81a7007a005400b848d00ae00ac02b82b90c4219cc2fa846680b300f40068011002e123402b80590572188423386070715016600880f900ce00943418017091a015c02c805b0c1e01ec070808d032e05bc1408a3c80f7004400b848d00ae016c30780f9004a1a0c2ca81bf00f6028c0ea8eb280b7004401e8017091a080a02cc011007a005c246805700b209742334059802203e401e8025002e123434180570b2a065c101860f1d66016424680570c1e05bc4b88217095606fc0ea8a6080b303e4033820d213213c471981d502de15f453a403d804a00540088017091a1a0c00680570b2a092c12c804500b2016c3488079007a019c83881bf00f6027c0ea816f09b901ee10381e5040a31ba01ec00d034e0a5401e407980ae0ae40388318807b11f41ca40258d06003400b848d00220054012824b04b21a4401e8d5f165611f40d3829503e900f600a82590d22004400b848d00ae016c12a83f303ae106c11440258022005c2468057007a0094233403d802a004400b848d001a015c6af8b2b034e00ae233847d0d061654126860f052a2dcc03c8b7e804b004400b848d00ae183c12b86830b2a00541f981d7083631ba00bc015002e009401587230b2a115c03d803d014a1a4403e40a58c1e01f63418d0e80f71654008805700f61a0c653407b8e4632a4306865b0cbe1d146568ba1066e0f2c5ff402b8e46115c2ca8681005632a486f8ca680571a043918595007a04bc68740258b2a115c00b8015004a1a0c3488ca70276338a012c01708ae165400885e3004a1ca430686110f0613bc6538057129232b465086810b160304053402588ae1654012872119ca04ec65440258bc6115c2ca86970bee009402b89490c2617643288471019100962ca813b0c1e1a0c67140178022005403d802500ae11842f3801708ce1844303802b0e421a5c03e85a90ada361203ec5810afa1c3a00bc011002a01ec012805708c2075c121804501fa01642038581037e15f407280e1002e008c038869702c60b0c27885f900da1c3a012c457002a06342bf813b0b52153c2a5856d00fa009434b85e30e52361203ec783039e13bc2838ca4804b1a0c348802480f7115c03d803d00ae3cd403e403d8c2200f203ec57f0b5215b403e84e30eba327203ec18d087610e474580350bca1a44081407b8e46115c015857f0b5215b403d84e7193501ee391807b04b21a0c348875d1a2901ee3918de509ce1a0c67d402b80ae118401584670c1e1a0c674402b92b229ac015807b08fa32ea03dc1d519aa15f428b8cdc8057075c07e804500ce3e4427d81bf03a9004600a801100561a4201ec48b0e8900ae01e804109220044307860d00f6115c003802b0f0617cc38e869520964182015c07b08ae001c22980110c1a183c12b824504b200f40158491002a029403e810507ed029603d8457000e114c008860f048a00f4015849101de131c51a800d0eba339c3b987750622006a03ec9f913fa1ec425c87b7140227a405a89fe80f700ac008860f0c1a095c01e8491002a3254391800719221edc3e28c97187e10541c9838d158a2f6c0918a54807b00ac2488011002a01ec006869100fa096430780a50cba194c0548945007a3262054c015005601ec008869104b2183c052800d0ca6124403e84531d6902962488b9d03b603bc816407d8bf2196432a8783176101ee00880150d220a9c150862100561244008801504b217d4304807b01de041448f8e0280f700443078257054e00ac248801503b618541f88415187d00ae0088015093e)) (q (ReplayFast.packedGroup 6 0x61c02c81c300ee0e840dd85a0803702340068491008202d42ee86950be6044c6fb8db910463eac821844f116a006c316862100c2249c05b829d035235bc00e908480eb020c040827d030e0e7202cc061002234e403a827d1ade020c14e881710464044207819300b103260768484815702d42ee86950be602341a388b5044602aa05ac07302260c1480980110e6e02ce3b6815280e702cc00880b5011a044c00680cf00e618b40648e9b09de186411180110d2a1c7c2ee80b1081e065c06981171ab1034e1d0839f04fa0bec7748fba8193003404680bf115101ce04680b3005a0284006862101de11f403084ef0192206c0418073053a29b2064c08d001a0322067c00d011a22d4065c85b0193378405340a188fa03bc05040c191c602fe6fb80a681670234089831d20263b5c34a84e70e3e177436188e309de1012058c1730b2e14b2002c17300090236006808c815f3a6418287370dad02360468f71002202bc04685f31ee2004405880bf039102c634a85f321d202c434f408d801a03040e490e900c613bc0d3847d005a3dc400881130be60234059833f1fde3f7c42f81870312383420781b7010603ac10b408d8be6186411186931d32177433b808d21ce23c41e08e1c818303046cb811308b6032434a871f1c5222044418f0d115614cc0db85f30ffd03260898e99060a0bdc7b880110eda116c01880c102aa1c6c23c829109de07ac2c98597036e030e07c81b881833dc400880c1016b139405a40c19ee200440578f71002213a40e485f3017f02fc00380eb01e6103c34d40bf805a1a5423e85dd0886118a05ac4e720cd02ce17b830509ce17747e740b18bc2137a057c76d03790236111808d1b4102ae30c8fc2814f010424884571aaa36fc22484ed014e014c008879a8153186403282230226366433b8027064a0712053c4ed09de17e43c78052814b0a1479240a38bba1d8c23e8fa881371a9446d409786d20dbc17d875b0dad022e13e82830c4209e2002c189000901f600386e88067177401684e9006501ee3ae85dd0d8a1b04273871b0e3a001c489405b89da053202cc007043608840d48d6a80a3125405f404f8bf23afa01ec02f006711fc218402b850a390a013c61905023eea012c325002d007e74c830106261e9a00bcda90f4d005600683da8023005c008802b004a001c00a805b01f2009c027803307e20c5400f841501b2015c4498228803f00cc1f8804f003e0044012805b01f2019c01e80170056001c00a8315082a08840c3810f05fa016420f84fb01360034028405980621a7c274888b102a04e2019c01f0022016c0158033033e00e4697867d032100ce02d802b1b52009400880f9002e001c0cb82210816009c0da81bf003e019c04e809f024e0ddc1c4803308ee186400686830eba177417b86350232232c697869f198e18743cb8758809f0044012805b01f200ac00b8007009e065c1108da900b20dd41bb83f905e9016617c82f307120fe2027c01f0022009402d80f9002e00f4003801507e21d7c027841500b21dd45fc8c7113b62944263814300da311a02cc01f002e001c00a804f082a0bf43af83f10eea2f5c6d78309049a1a42027c01f0ebe0fc40158017000e005412b8733009e1dd43488dae809f005c0158733004e009419c8205003e1d7c008802500b603e400b800705fa013c5e48aa3179a29144de8059024a13042b88c00809f007c17e875f07e20044012805b01f2019c01e802b1b5636a4179801907f20cfc04f827d08ee0dac43588cd00f5009e00f8011004a016c07c8067007a005c0158007009e087c10c873310720fb42058339030e06643af82fd00b236b46d58da905e6009c19f836d10d221ac69788cd0d3e13ec23b807b801a1a0c2ee8e7080b31d7c5e58bc9179a1ec43bb8749179d007e008802500b603e40158017000e1a5c02c804f043e01f441c8339003e0bd202cc05b0056005c008802501f2019c02c80dd01b201ea02cc6830056016c00685f9002e1cac34b8011004a03e4003801500ae224c02c87110a461ecc36d8d8504520ccc20a838c80b3016c04580a30022015c00b802b09f2114401281b5001a016407c8007002a1e5c386856703323a94110850f082a025c7b040a38022015c00a889308a200ac00685f90c3e1b8433786730e1a0ae404bc5df08f200ac00b872b0d2e004401280f900ce3c4c69788cb1c420c1413081548117005c015872b088901f6015805b001a17e400b872b0d2e004401280f900ce001c02780e101be20e4336871080f71cac00380e30276151202dc00d00b6005c008802b002a1a0c23e81a700f642bc2ef88fb21d234bc465836680f71a0c2fc872b0d2e001c20f88210bce3ad43a585450dfa3afc13d8893060a0c1c149857116e5016e006801102ce231c01e805b21d2088c03181cc80b7004418b4059800e1e640df8499203900f600b801100560094109402b804a004402c802b0be600f43c18025002e004400a804309ea0c340ff888f112e36246f08883108a23d446b88131e321be474c85b90b86043c83e81510352013c0ae8fd5057201c43108d8721d2077c37e404f804a005c0038011002a03e410f804f043101662f9803d0f06009400b80110616076402c804309ea07fc195888f112e36246f08231046e220c42288f511ae204c78c86f90b72) (ReplayFast.packedGroup 6 0x724007800b00121154272817314ad003e00e8009000a072400f84e50036015c5958f4302e60fbc2098a48800b014c00d818f000a3a64007827f0a260cfc083400f801e007420f81131f9600ec0028e991e3e01c40048d97003600341428035057218840db8d871526037a007c0051d32006c0c7800900a600746cb811309ca11ec22d842b111635a400782fb1d3a009417a831d050a021c04280d500be018c07581b701c2037c09d82b904da1e1c0138b68801f0024272845b00a611ec215888b102a35a400d818f0272003c6b2400580360a1400484e700360bf40c78053003a365c08980370272001400781b702c20c9434a8020806f0024273801b031e205441a88ed10d2006c17e80090ec617741b886c7067e1c7c01b4035831e05cc1f7819d143a288416b829a8013006c026818f003a011c0d38053003e0f6c02482fd001200d402c82131abe17cc34a80a2806b365c02f80631abe01e415c80690c4203a2004c01b009a063c00e8047034e007c1ed804905fa12340048035008e013400e801b034e063c029805500e621ac7b48087097a01fa039c01d003601340c78047034e007c1ed804905fa1d8c1b84055808e0124026801d0036069c0c7848d00a6007c1ed82fd00aa01641098f7d1efe223c40c847d010d01661f780f3117501560238049009a007400d81a7031e1234004801f07b60bf401ac03507de0da44358f691ec900d620f801d1b2e044c02f8029007600d4023804d00c6188415c8f63036e058406f832106260bbc11280ff1cb500262f0805508a6002447e404d8092014c00e81c909d2178402c82131efa2cac2f9848d00990166024801d039213a400d804700a6007c1ed82fd03160fbc3b187ce80a7007401680310391012600e81131e46011c74c801d003600441ed87371b9a012402b807300a601dc1f780590bbe42b47e388811116019c6dc886f1cca025c18c85e308c901de039801b003a37345958d5f005a3f7a039c01d1566006a02cc01b03163a6400e81c90bce03547e4809680a711dc049404d88a63a22024c13b00b1011e05d801a8057113c11a844c804f162c780401f9ee20076013801f001a007485688811bee410c053814a804f007c23c85df003a0c7400d87610d0601042298491215a12dc44085950b3637dc1e38ee2803f011c341800d003a006c00f80270bba37040c780ef08fa0294707802a808f003400e831d00361e5400f802706a2188415b859d1a4e2d7c13a4027803e177400d876305fa1244020800d003a0194054888f014e009c01b8ffb1aaa17cc34a85cf08a243247d440278c32006c140833f03de36e443288c706e2387c31b818b0976399c84d401f801a007400d8e990bce3fec78f806503de216c42f8de11c1a029c08e8d5508a2355c6da401d80360074030818f003e0bf407780a5102e3da4411886b050a1d8c7d981588043177423e82850ec6021c7e686c4803f0074030802d0036063c00f847b01de020440b8df7001a011c053811c803f003400f801b003a063c0168061050a03bc05680a6803f179c20f8e99003600740c7802d001a004400387371b0a1bf43ad82fb050a004407780a108fa10740108ebf07da196433487fc803b0034008801b022600740248e99003e1cdc023898108be117422886fd1aaa223c6cc802702be39440268d72808f0f4c821401f801a007c13180bf1101007e024801f1d32003400d8113083e00e42f380a7111e3664013815f1ca23afc023804d0bea014a024c01d001a006c34a80490e3e139c06081e680931244020801d0be6001c34a801b05fa1d8c2ee80490ef901ae2fa86850bca3eb2024c5dd00361d8c0068491000e007434a82fd022611446aa888f110622e405480991c52067c360806b02be00a422f845d0e36013402481d1090637242e785eb1ba2347c17a853f0672056c0398575013e042410d4073981231741d98b1a8093003400d801d08a2355444780a9110638a422f845d00e6067c0358113013200a402682fd0d2a1d8c2ee88b90d821c6c0bb815f112e20a400380110ef6012403d86e108d637242e785eb1ba2347c17a833902d10126006815f0922001c00d82fd009201dc1ab8be10b9e359c2758dc9053a2d7c5468095017a0882039c15f02260d64039809a80f7001c2b384ff0a7d01de089835705f201ce275828b1a3d016600881a480a7096c6b9828b045900760068011003636a419280170bf21e3c17d8d330e221c6c39784a3061208ac27387630bba1b1c47188e91b72221c0138263083e013a00dc00d00360f842fc909700221e3c029850109ce140c28284ed1b520c943888037002e0dd41c0834906960074036845700ae07e424b856700b21fec32f8c4117fa0ec45cf40598ad6320200ec01b0bf2425c008878f00a6140401b8347067e032c727401b822602342f980b50d2a1774006801b102e007402c8061005a11f4077890708863f5a02cc01d063a02d40898ed70686006c471808d001a124402085dd0d2a17cc6e081f70446019430c88e51202223c228844f00f613b420087951dc60f8c078829d0171007603980b5003605dc40b808d001a12442ee86950be6001c00880ab03fa0074316861500ca239441281590bfe03ac207810a803b00440068041000e0184016847d01de0284483808301021884207827d0116))) (q (q (ReplayFast.packedGroup 6 0x11f4016810f2175006e23e800d01de018400c80070c4200cc40b8eb5000a11f4030803f021e0f7c01785c50036250c4a684c5015900ce016808301120332011c005005a043c56f80328037088c7e880232001006600280190e3e1a5405a800500321c7c34a803d09e617746ff800d08ae3ee478882231bba22a200cc005007a05bc0878019009a17a200cc005003200f474c8343060a0bcc185801a809b37cc0ff4019800a00f42798e99001a37fc7dc82bf1b9a115c00c804d0bce00e402181ff111e225c6fb88c9108a22a47ae8eed0616014c04b809308ee01b409d8d851f0e12b2029c005007a115c15f84f31b363984423404d800a00f422b84f309ca00c40264019800a05bc087802d08fa063c03180590172021c02985e70032206c049883500da4272029c005005a05bc0878133106e20547b488b3010e023c03f404d80a603e400284550062139427985f30592035c23089e3111e37dc44188a90856130402640539cc220fc0294059800a063c0658b5d1ac100f600284f302de043c01e830d125a398a01ec005007e13cc0b7810f00ba114401e86950e3e139c29788a91156389478688b91cfa05340a4830b035201641a183ff07ca1dfc70e85b50bde1afc3ae80d4807b0014279805d00da00f474c80cf060a1bf201ec00509e600fc0b7810f007a0c2c064403d800a13cc02e806d007a003401f8dc10502019411180cf0bce3a64228816f021e01a419f81ef10b636e46ec8de1115a219473e8149216a06a475a80b11b0a1b6c3ad82fb06e204ac40340b1800a13cc2958d9b0b261e5442386531ded01a600284f300ba01b401e800d1b820a0430c80cf0bce3a6409d82f901ee11dc6c2875b00d2210442e88cd00eb027c7c3863a80d30014006805d08a200fc279816f021e39f40a480d3035222bc6d880d4807b001401f810f005a018401e847d050a179c0a788171ad223447ac875b01810176002803f09e605bc08780690d2a1c7c27380cf001a177402c834300ba01d4185814d107a389445c88a90d861afc05882fb032e16c203ac0050686139c01f816f021e01d417d86c311c623ac71288111cfa052429683ff03521654775407585e6173c6da405d800a00342a385dd021e00b423e80ef00ba248c17d81870b6201d47e686be80b300142ee800d09ce05bc3b181e700b223a44758dc1119a2044068852c80d3001401f84f302de043c03480c9925a053203ac02d01de03241ff807480d3033c034898081ab1e5448240d3800a13cc4074069800a033c74c830b1da600fc0309077000a05bc05c80690032024a067c005001a00fc087803104c600f4440806f1b8102e6002802d021e063c1428087102e206c6dc8835026207bc74e4069800a179c01684f302de043c0c7828502663a044188837061636e47b48e9903de021c17c8477003210f202ec005021e02e409b403d800a018401f816f021e1394034830d1cc62104443805d0b7600f2034c00509ca0184016803f09e605bc08780690bbe00f4440888b1c4a3c3401788151cfa05340a485c11ac204dc1a8830b0352063c17d82f307fe3a641f2877f1c3901a600284e500c200b401f84f302de043c111815d00de01a441e883111c60bec73e814d1ac20c2c0c3818f06860ffc179839f0d263a643ad871f072d033613e817c801f0dc41b58187001d032e01684e520b10206276830b0101031e016803f00c2043c060cc7f0c7a1714400404180821244227405980c203bc0b784e7021e00b417e818f055201644918815097222cc29640bf83520faa05ec82f09e237ba039c5f100160cc425184ed00e502ee18583ea8173205447686c2816b17cc18684f50dea23d447b8d89108603340ff40af800e1cd2056c47d16cd014e029907a802f06b400b40ab831e38ea054c00d1ec9029e01f8e7a814b00fc76d40a385063f7a050c76d015d027e1ae82be81371db4063406b88ba01aa04cc31900ad025e2728d768127139476e40918c2e3d7a046cda91a35022e02486a2810301246ea407b809234ca03cc0490e2101de024870e80e701243894069805a13940178831026d00be017880080b314bc41f813680ab010c002404980920044006879a80a7062c700404d82de4252024c00d0f1d011e0208090807713a42f080370d8e1c6c5f34037863e07ea01ac10d2121009e003875b0eba1e4480d40259bc220b422785bf0d81007e6f4844e8037039c00d401d805a0184403401b83fe001200bc1a9036203e410c400f87da086a005c5f109e2010c19884950055002619f82690689001600d801d00a6002400281c909ca115400f80110016091c1278f4100ae12340078da9064a005c1848727004217c401a801d000a002c02981c90012003c79940218bf21e3c388400f9e82015c246845509ca0082005c01d001200140e4845509ca014c007848d001600862f984ef004d002e012801d000a008407c8d9700ce06dc06f81c9001e002c246800908aa007c00884e502260c940b584ed006e19b43358d33193e2ff41e68b0a806f36a414e80110be2186c161826b088e17f43938de10e22235c79d4025803a001401080f91b2e019c0db80df053a0724007848d0012115400f84e500a6044c15c85f1004a0c940b5803589da009e2ef8e88804b17c427787871efe3a246f085b711ae1932010c01d000a) (ReplayFast.packedGroup 6 0x401c0204003800a0054018802f0022128c08780030032209a017c00500020054018803f001e00dc248802f0bba009c00685f90e8618646d18be7004b022c0fc871b094613b43418025161100be0078031000e00b4077802e801f0004182800e806300142788031125a21e2018c001002a0014278816f021e0c7c1a1892d000a000400b803f014e05241ff8f168037000400a8305001e004439380b2801f000400a908c80030034000803107b6373400d804d0ec6177417e8045008e019c01c800f108220f446688671c3e0dc423b80aa801f00540028017008a011c30c804d05fa17743b18001002200ec251800d1b5200841858f0709da043c021800700620f6c6e68e9702a203e40d4800f10ca21ac6dc88cd04ca387c31b80d1079e130c50a4045802a0004008803b094600346d4802106460c54018801b083e17e43108f6300e20ae402783611b0e0bb42f5832f05360114728404d802a005c00080110076128c0068da900420c8c00d806b0062107c2f3804f0dfa011c4c0813b08be35cc15786870ce900ee00a8005002e0034000803107b6006c2fc810f02de36a422b803b008e00e40268763008613c4028803d21a201b4614905319690146002804d05fa00ec006800100620f6c420883d10ba20cc71782a8809b00540028017006200ec0238067001a00041ed8dcd0bf2004403d830b1eba210442e8d891cca007c246804980ae19d404c8de4808f0034000803107b6063c01681b28077005c00a8005001a00c422b8da902de043c00d85f90c423fa475a848d0086139c4178033817a225c38d8845007900c600a8005001a00040d8803f0062124400884a3021e36a4783802109da0c2c0a888411b12112422881448063001400a810f02de36a401888411b12124400f4031800a005400685f90002398c0408046803f40d4002401b800a005400d801f08a611e400080110946010c003800d1b9a177c85688811a5e37dc4658da900663c1c2de84ed0899007e002801b08aa00346e685df021e00c40b784e5085e22044458d2f1bee20544658d61026e0d9423c8d4f01ad006e00a8005000206c401f800d0022043c00d84a3003e36a4783802109da0c2c0a88841110e1a7a00fc005002a0004008810f036200fc00685f91d5201ec276830b2062054200dc005000206c42ef8e308033001400a8495002237646f08d5300e61144185801e800700140218061054e06c40284001802a00640068049006e17743b18dc117ce0a0438d803b00360004001804c8077005400b800d0bf2022c5f38da906a6012400c803b0072368c25184fd09f210ec6da8775198e17341aa8758809b005400280170bf2022c2768be70e360c7c2ee8037021e05bc27386c711c638946dc8149013e07bc05f4049802a00ec00685f90032179c5f3808b09da01b46da403b802a0034024876300763ff44744049802a001401885df001a17e45f3808b0e361cac276816f09ca3efa01ec015000a01e403b830b00b500ce00b863d0c721d6c77a4019802a00140168285001a006401b876317ce1c6c019822300c6236423e8e2c806700546d4831f06a213647e9401b800a139c00d82a88033001400a800d031e1a5c5f3872b003220dc4438ff1083e179c83c804e803300140b7802d021e04c417d801880373a1c3634019802a0c7c34b808d05ea0cfc1a880a308ee11fc446401780920056002810f0032001c00d803d08a200cc008830d008613d40ff8591111e225c6cc8867108a05440d4800d009a03e400b821f0372061c1f680151b9a0dbc732876302760392026c005001a219c40c815d08fa069c08a82b921d2021407580e5043e04ec1f682fd0ec60dca019c005003617cc0ff888f001a00cc37d8fb88067001401984f5008617cc2cc80390036003415f803d00da019c0ff8897108a3bb46fb8899111e232422880190276179c0728f871eb2372407580f90eb611dc04a84d7095e166c30c80a1050218ea01ec005003200f4026869500fa02d2026c005007a006c0ff8d8911ea0064057403d800a006c2f98033008613d40ff8599111e260437d803c8067001400d800d008607fc0d1888e8037001400d803f021e13d424885f31f1e11b200fc005036200fc80c401b801a006c02f80c48037001401985dd0d2a006c01f803d0446186427a84910be6007a01ec00d1b8100ce002801b007e006401982230c3200f4228813b00a6179c01c85a709ea12446e4888f1bee01b423b8d99119222647ac875b00b209f4140804d09a2394c8094059801a01d2029c005021e00c456f8f12807b001401986190446006c01f8019021e26042948ed300620ca440388cf104e00f402685b309220292026c67b0d06026a01ec00500362604018810f006600fc03788810222088c19488cf10be3b4c2948619001a0a0470f8e210c72027c74c875b0f2a19ec21b90be806700346e0801b8032001c01680ef003600be006847d0066177403086190506020c6b4802f11a218f431c875b0eba19ec3ca8efa8067001423e80ef00c200fc15b8033102e35a441188d1005e05f41a2827d0922031c78e80b70eba0ffc0d48ed4805f00146b488d1102e1d8c14280c6803700140778061007e003400d847d005e00cc40b8df70b4d006e002800d01de018401f847d005e00cc00d88170bda37dc359402f800a)) (q (ReplayFast.packedGroup 4 0x240028003000e00040058da900420c2c78384ed0032114c02581a9035a030a00cc0010006003402a801b21d2088c0318022802f004400a800b0945001e00380118036001400a800d0006004400b800b0002043c0b784e7008613c422b8da921d2186400c848d00ae01b401e88411c4a23344548e610a56103c2c984b3094e136c3fc401980360054002801102de139c2788da90086115c08780330891004600680150bf1003e0028223021e010c01690a880170044004c015001a002c6d180050002000c00a800f0bba002c0138037001a17e400480910086015c2468025002a00345f34009802a001400080170006010c01a802d001a36f415f81a704461864031801311b2217c40b800901520b1a005c0050006005c0058067008613c400682bf003a123400f8897108a3d74776830b00320faa00ec01700060122005c015000a000c0008017006a00b402184f1003a002c0158dbd057e069c2de85c100c641e4009884110be3d7477680090175007600080050006005c2788043111e225c0ae8845068a0ad47ae8eed0175006600083428007000400a8005007e043c018802f002206c42518491000600346d4862d1e0e008472e84ed0616376a001c005002a124401781b1002200c4087803f00c203bc00180b7104e378400e85c11b52) (q (ReplayFast.packedGroup 3 0x13f427c830b003201ac00780670072004c228845f1d1e001c74b88411b120f1c24686e10036027469680fb0ace38fc1a48d428037001400b800900aa002c0068001002a004400c800f002611446d48f0700420c2c0038e97108236241e3848d0dc207f40ca819b207d001e00580030002001c007840f01f2042a009c00b002a0044006800100060064007803900ce107c6d48f0709f213f40fe8057146a125c2b38e3f032a0d2401480d90309003e00080030016005400b800d0022015400280091b5200841858f0709da43a430c8223021e00b4007907900c62104009815110be0f0c7f640198022005400b800d00aa) (ReplayFast.packedGroup 0 0x17001601540048005002200340018015000236a40fe8f070042)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h25 h35 h40 h54 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u54 Z2734 54)
  have u89 := (R Z5879 u25 25)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z803,Z4882,Z803,Z803⟩,⟨Z1636,(R Z5618 u106 106),Z1636,Z1636⟩,(R u20 Z2646 20)⟩,⟨⟨Z269,Z3632,Z269,Z269⟩,⟨(R u54 Z1085 54),(R Z5050 u76 76),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z1957,(R Z5754 u106 106),Z1957,Z1957⟩,(R u40 Z2848 40)⟩,⟨⟨Z393,Z3866,Z393,Z393⟩,⟨(R u89 Z1318 89),Z5264,(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨Z2225,Z5853,Z2225,Z2225⟩,Z3031⟩,⟨⟨(R u109 Z659 109),Z4763,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1533,Z5410,Z1533,Z1533⟩,(R u109 Z2411 109),Z3216⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u76 76),(R Z4910 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z296,Z3694,Z296,Z296⟩,⟨Z1143,Z5101,Z1143,Z1143⟩,⟨(R Z2027 u104 104),Z5774,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u10 Z470 10),Z4028,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u89 Z1381 89),Z5299,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2257,Z5877,Z2257,Z2257⟩,Z3058⟩,⟨⟨(R Z720 u74 74),Z4793,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1550,Z5468,Z1550,Z1550⟩,Z2468,Z3259⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3427,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1009 84),(R Z4961 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1763 u106 106),(R Z5710 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2787⟩,⟨⟨Z328,Z3771,Z328,Z328⟩,⟨Z1176,Z5146,Z1176,Z1176⟩,⟨(R u40 Z2045 40),Z5802,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2968⟩,⟨⟨Z519,Z4548,Z519,Z519⟩,⟨Z1449,Z5325,Z1449,Z1449⟩,(R (R Z2292 u76 76) u106 106),Z3102⟩,⟨⟨Z761,Z4820,Z761,Z761⟩,⟨Z1566,Z5504,Z1566,Z1566⟩,(R u49 Z2498 49),Z3281⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3525,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1026,(R Z5025 u76 76),Z1026,Z1026⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5734 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z2827⟩,⟨⟨Z348,Z3830,Z348,Z348⟩,⟨(R u84 Z1227 84),Z5199,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2133 u106 106),Z5827,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2999⟩,⟨⟨(R Z559 u76 76),Z4681,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1504,Z5371,Z1504,Z1504⟩,(R u109 Z2325 109),(R u54 Z3173 54)⟩,⟨⟨Z784,Z4860,Z784,Z784⟩,⟨Z1600,Z5564,Z1600,Z1600⟩,(R u49 Z2530 49),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,Z4890,Z811,Z811⟩,⟨Z1642,Z5630,Z1642,Z1642⟩,(R u84 Z2667 84)⟩,⟨⟨Z273,Z3639,Z273,Z273⟩,⟨Z1105,Z5062,Z1105,Z1105⟩,⟨(R (R Z1974 u104 104) u118 118),Z5758,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z2887 u104 104) u118 118)⟩,⟨⟨(R Z404 u104 104),Z3885,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1340 u74 74),Z5269,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2237 u99 99),Z5858,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3037⟩,⟨⟨(R u10 Z682 10),Z4771,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1537,Z5439,Z1537,Z1537⟩,(R u109 Z2421 109),Z3235⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3386,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z922 84),(R (R Z4930 u76 76) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1733 u33 33),Z5671,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u54 Z2742 54)⟩,⟨⟨Z300,Z3725,Z300,Z300⟩,⟨Z1158,Z5109,Z1158,Z1158⟩,⟨(R u40 Z2033 40),Z5780,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2946⟩,⟨⟨(R u10 Z475 10),Z4221,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1386,Z5303,Z1386,Z1386⟩,⟨Z2263,Z5882,Z2263,Z2263⟩,Z3080⟩,⟨⟨Z724,Z4799,Z724,Z724⟩,⟨Z1554,Z5480,Z1554,Z1554⟩,(R Z2482 u104 104),Z3263⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1013 84),(R (R Z5005 u76 76) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5716,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,Z2811⟩,⟨⟨Z333,Z3811,Z333,Z333⟩,⟨(R u20 Z1199 20),Z5163,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u40 Z2049 40),Z5811,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2973⟩,⟨⟨Z534,Z4572,Z534,Z534⟩,⟨(R u89 Z1479 89),Z5348,(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u109 Z2313 109),(R u109 Z3134 109)⟩,⟨⟨Z770,Z4837,Z770,Z770⟩,⟨Z1570,Z5516,Z1570,Z1570⟩,(R u49 (R Z2505 u33 33) 49),Z3285⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3601,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1048,(R Z5032 u76 76),Z1048,Z1048⟩,⟨(R Z1870 u104 104),Z5738,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2831⟩,⟨⟨Z352,Z3847,Z352,Z352⟩,⟨(R u89 Z1265 89),Z5214,(R u89 Z1265 89),(R u89 Z1265 89)⟩,⟨(R u10 Z2156 10),Z5832,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3007⟩,⟨⟨(R Z563 u76 76),(R Z4743 u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1521,Z5381,Z1521,Z1521⟩,(R u45 Z2335 45),Z3191⟩,⟨⟨Z789,Z4868,Z789,Z789⟩,⟨Z1604,Z5580,Z1604,Z1604⟩,(R u113 Z2557 113),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3326,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z818,Z4894,Z818,Z818⟩,⟨Z1652,Z5643,Z1652,Z1652⟩,(R u84 Z2674 84)⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,⟨Z1119,Z5079,Z1119,Z1119⟩,⟨(R u40 (R u35 Z1984 35) 40),Z5763,(R u40 (R u35 Z1984 35) 40),(R u40 (R u35 Z1984 35) 40)⟩,(R (R Z2892 u104 104) u118 118)⟩,⟨⟨(R u65 Z443 65),Z3890,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1368 89),Z5276,(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨(R Z2241 u99 99),Z5864,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3047⟩,⟨⟨Z699,Z4778,Z699,Z699⟩,⟨Z1541,Z5458,Z1541,Z1541⟩,Z2433,Z3244⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3412,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u84 Z967 84),(R Z4934 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1737 u33 33),Z5693,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u54 Z2750 54)⟩,⟨⟨Z310,Z3730,Z310,Z310⟩,⟨Z1167,Z5134,Z1167,Z1167⟩,⟨(R u40 Z2037 40),Z5785,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z2953⟩,⟨⟨(R u10 Z480 10),Z4332,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u20 Z1414 20),Z5309,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2267,Z5889,Z2267,Z2267⟩,Z3086⟩,⟨⟨Z741,Z4804,Z741,Z741⟩,⟨Z1558,Z5487,Z1558,Z1558⟩,(R Z2486 u104 104),Z3270⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R u84 Z1017 84),(R Z5010 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,Z2816⟩,⟨⟨Z340,Z3817,Z340,Z340⟩,⟨(R u84 Z1213 84),Z5168,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 Z2053 40),(R Z5818 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2985⟩,⟨⟨Z538,Z4608,Z538,Z538⟩,⟨(R u89 Z1484 89),Z5363,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u109 Z2317 109),(R u109 Z3145 109)⟩,⟨⟨Z774,Z4850,Z774,Z774⟩,⟨Z1574,(R Z5535 u106 106),Z1574,Z1574⟩,(R u113 Z2509 113),Z3290⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3606,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,(R (R Z5038 u76 76) u106 106),Z1064,Z1064⟩,⟨(R u109 Z1911 109),Z5745,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2835⟩,⟨⟨(R u40 Z362 40),Z3852,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u89 (R Z1282 u81 81) 89),Z5239,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨(R u35 Z2198 35),(R Z5838 u106 106),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3021⟩,⟨⟨Z572,(R Z4747 u76 76),Z572,Z572⟩,⟨Z1525,Z5385,Z1525,Z1525⟩,(R u109 Z2363 109),Z3203⟩,⟨⟨Z795,Z4874,Z795,Z795⟩,⟨Z1610,Z5602,Z1610,Z1610⟩,(R u49 (R u35 Z2587 35) 49),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u76 76),Z4900,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1656,Z5653,Z1656,Z1656⟩,(R u54 (R u49 Z2688 49) 54)⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨(R Z1127 u118 118),Z5086,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2023,Z5767,Z2023,Z2023⟩,(R u113 Z2924 113)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4013,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1374,Z5288,Z1374,Z1374⟩,⟨Z2248,Z5871,Z2248,Z2248⟩,Z3051⟩,⟨⟨Z712,Z4784,Z712,Z712⟩,⟨Z1545,Z5463,Z1545,Z1545⟩,Z2454,Z3254⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u81 81),(R Z4943 u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1759 u106 106),Z5703,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u54 Z2757 54)⟩,⟨⟨Z323,Z3763,Z323,Z323⟩,⟨Z1171,(R Z5141 u106 106),Z1171,Z1171⟩,⟨(R u40 Z2041 40),Z5792,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2962⟩,⟨⟨(R u10 Z484 10),Z4481,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u84 Z1431 84),Z5318,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2276,Z3094⟩,⟨⟨Z756,Z4810,Z756,Z756⟩,⟨Z1562,Z5495,Z1562,Z1562⟩,(R u49 Z2492 49),Z3277⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3519,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),(R Z5016 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5728,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,Z2820⟩,⟨⟨Z344,Z3822,Z344,Z344⟩,⟨(R u84 Z1220 84),Z5178,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u45 Z2084 45),Z5823,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2995 u106 106)⟩,⟨⟨Z555,Z4640,Z555,Z555⟩,⟨(R u89 Z1491 89),Z5367,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u109 Z2321 109),Z3153⟩,⟨⟨Z778,Z4855,Z778,Z778⟩,⟨Z1578,Z5541,Z1578,Z1578⟩,(R u113 (R Z2521 u81 81) 113),Z3297⟩⟩,⟨⟨⟨Z247,Z3613,Z247,Z247⟩,⟨(R Z1074 u81 81),(R Z5045 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5749,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,Z2839⟩,⟨⟨Z381,Z3857,Z381,Z381⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5260,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z2218,(R Z5846 u106 106),Z2218,Z2218⟩,Z3025⟩,⟨⟨(R u109 Z648 109),Z4758,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1529,Z5393,Z1529,Z1529⟩,(R u45 Z2385 45),(R Z3208 u118 118)⟩,⟨⟨Z799,Z4878,Z799,Z799⟩,⟨Z1629,Z5606,Z1629,Z1629⟩,(R u113 Z2612 113),Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z805,(R Z4883 u106 106),Z805,Z805⟩,⟨Z1638,Z5621,Z1638,Z1638⟩,(R u20 Z2648 20)⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨(R u54 Z1086 54),(R Z5052 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1968,Z5755,Z1968,Z1968⟩,(R u54 (R u40 Z2854 40) 54)⟩,⟨⟨(R Z401 u104 104),Z3868,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u89 Z1319 89),Z5265,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z2231,Z5855,Z2231,Z2231⟩,Z3032⟩,⟨⟨(R u109 Z660 109),Z4764,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1534,Z5411,Z1534,Z1534⟩,(R u109 Z2412 109),Z3218⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2725 113)⟩,⟨⟨Z297,Z3696,Z297,Z297⟩,⟨Z1144,Z5102,Z1144,Z1144⟩,⟨(R (R Z2028 u99 99) u104 104),Z5775,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R u10 Z471 10),(R Z4049 u76 76),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1382 89),Z5300,(R u89 Z1382 89),(R u89 Z1382 89)⟩,⟨Z2258,Z5878,Z2258,Z2258⟩,Z3064⟩,⟨⟨Z721,Z4795,Z721,Z721⟩,⟨Z1551,Z5472,Z1551,Z1551⟩,Z2473,Z3260⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3428,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1010 84),(R Z4962 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u35 Z1770 35),Z5712,(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2808⟩,⟨⟨Z330,Z3773,Z330,Z330⟩,⟨Z1177,Z5147,Z1177,Z1177⟩,⟨(R u40 Z2046 40),Z5803,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2970⟩,⟨⟨Z522,Z4553,Z522,Z522⟩,⟨(R u89 Z1474 89),Z5329,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R Z2293 u76 76),Z3103⟩,⟨⟨Z764,Z4829,Z764,Z764⟩,⟨Z1567,Z5505,Z1567,Z1567⟩,(R u49 Z2499 49),Z3282⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R (R Z5029 u76 76) u106 106),Z1031,Z1031⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5735 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2828⟩,⟨⟨Z349,Z3842,Z349,Z349⟩,⟨Z1232,Z5204,Z1232,Z1232⟩,⟨Z2150,Z5828,Z2150,Z2150⟩,Z3002⟩,⟨⟨(R Z560 u76 76),Z4696,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1512,Z5372,Z1512,Z1512⟩,(R u109 Z2326 109),(R u54 Z3176 54)⟩,⟨⟨Z785,Z4862,Z785,Z785⟩,⟨Z1601,Z5573,Z1601,Z1601⟩,(R u113 Z2550 113),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z812,Z4891,Z812,Z812⟩,⟨Z1644,Z5638,Z1644,Z1644⟩,(R u84 Z2670 84)⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨Z1108,Z5069,Z1108,Z1108⟩,⟨(R (R Z1976 u104 104) u118 118),Z5759,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z2888 u118 118)⟩,⟨⟨(R Z405 u104 104),Z3887,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1341,(R Z5270 u106 106),Z1341,Z1341⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,Z3038⟩,⟨⟨(R u10 Z683 10),Z4773,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1538,Z5443,Z1538,Z1538⟩,(R u109 Z2422 109),Z3238⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R u84 Z924 84),(R Z4931 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1734 u33 33),Z5681,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u54 Z2745 54)⟩,⟨⟨Z307,Z3726,Z307,Z307⟩,⟨Z1159,Z5116,Z1159,Z1159⟩,⟨(R u40 Z2034 40),Z5781,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2947⟩,⟨⟨(R u10 Z477 10),Z4229,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨Z1392,Z5305,Z1392,Z1392⟩,⟨Z2264,Z5885,Z2264,Z2264⟩,Z3081⟩,⟨⟨Z729,Z4800,Z729,Z729⟩,⟨Z1555,Z5483,Z1555,Z1555⟩,(R Z2483 u104 104),Z3264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1014 84),(R Z5006 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5720,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,Z2812⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨(R u20 Z1200 20),Z5164,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u40 Z2050 40),Z5812,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2976⟩,⟨⟨Z535,Z4588,Z535,Z535⟩,⟨(R u89 Z1480 89),Z5352,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u109 Z2314 109),(R u109 Z3139 109)⟩,⟨⟨Z771,Z4840,Z771,Z771⟩,⟨Z1571,Z5518,Z1571,Z1571⟩,(R u113 Z2506 113),Z3286⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3602,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1049,(R Z5033 u76 76),Z1049,Z1049⟩,⟨(R u109 Z1899 109),Z5739,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2832⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨(R u89 Z1267 89),Z5219,(R u89 Z1267 89),(R u89 Z1267 89)⟩,⟨Z2157,Z5833,Z2157,Z2157⟩,Z3009⟩,⟨⟨Z564,(R (R Z4744 u76 76) u106 106),Z564,Z564⟩,⟨Z1522,Z5382,Z1522,Z1522⟩,(R u109 Z2357 109),Z3196⟩,⟨⟨Z790,(R Z4869 u106 106),Z790,Z790⟩,⟨Z1605,Z5582,Z1605,Z1605⟩,(R u113 Z2558 113),Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3327,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z819,Z4896,Z819,Z819⟩,⟨Z1653,Z5647,Z1653,Z1653⟩,Z2675⟩,⟨⟨Z288,Z3647,Z288,Z288⟩,⟨(R Z1124 u118 118),Z5080,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u40 Z1987 40),Z5764,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2893⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3891,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1370 89),Z5281,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,Z3048⟩,⟨⟨Z700,Z4780,Z700,Z700⟩,⟨Z1542,Z5459,Z1542,Z1542⟩,Z2435,Z3245⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z968 84),(R Z4935 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,Z5698,Z1750,Z1750⟩,(R u54 Z2754 54)⟩,⟨⟨Z320,Z3732,Z320,Z320⟩,⟨Z1168,Z5138,Z1168,Z1168⟩,⟨(R u40 Z2038 40),Z5787,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2958⟩,⟨⟨(R u10 Z481 10),Z4340,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u84 Z1422 84),Z5312,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2268,Z5890,Z2268,Z2268⟩,Z3088⟩,⟨⟨Z751,Z4805,Z751,Z751⟩,⟨Z1559,(R Z5488 u106 106),Z1559,Z1559⟩,(R Z2487 u104 104),Z3271⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3473,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1018 84),(R Z5012 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5725 u106 106),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,Z2817⟩,⟨⟨Z341,Z3818,Z341,Z341⟩,⟨(R u84 Z1214 84),Z5170,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u40 Z2054 40),(R Z5819 u106 106),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2990⟩,⟨⟨Z550,Z4625,Z550,Z550⟩,⟨(R u89 Z1485 89),Z5364,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u109 Z2318 109),(R u109 Z3147 109)⟩,⟨⟨Z775,Z4851,Z775,Z775⟩,⟨Z1575,Z5536,Z1575,Z1575⟩,(R u113 Z2511 113),Z3293⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1070 u81 81),(R Z5042 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u109 Z1912 109),Z5746,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2836⟩,⟨⟨(R u40 Z368 40),Z3854,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u89 (R Z1283 u81 81) 89),Z5243,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z2199,(R Z5839 u106 106),Z2199,Z2199⟩,Z3022⟩,⟨⟨(R u10 Z578 10),Z4752,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1526,Z5386,Z1526,Z1526⟩,(R u109 Z2364 109),(R Z3205 u118 118)⟩,⟨⟨Z796,Z4875,Z796,Z796⟩,⟨Z1616,Z5603,Z1616,Z1616⟩,(R u49 (R u35 Z2589 35) 49),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u76 76),Z4901,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1657,(R Z5656 u106 106),Z1657,Z1657⟩,(R u49 Z2694 49)⟩,⟨⟨Z293,Z3690,Z293,Z293⟩,⟨(R Z1128 u118 118),Z5091,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5771 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u10 Z460 10),Z4016,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u89 Z1378 89),Z5290,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2249,Z5873,Z2249,Z2249⟩,Z3052⟩,⟨⟨Z717,Z4787,Z717,Z717⟩,⟨Z1546,Z5464,Z1546,Z1546⟩,(R u40 Z2455 40),Z3255⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1000 20),(R Z4946 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1760 u106 106),Z5704,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u54 Z2758 54)⟩,⟨⟨Z324,Z3765,Z324,Z324⟩,⟨Z1173,Z5142,Z1173,Z1173⟩,⟨(R u40 Z2042 40),Z5793,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2963⟩,⟨⟨(R u10 Z485 10),Z4520,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u84 Z1438 84),Z5319,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2285,Z3095⟩,⟨⟨Z757,Z4811,Z757,Z757⟩,⟨Z1563,Z5499,Z1563,Z1563⟩,(R u49 Z2494 49),Z3278⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3521,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1022 84),(R Z5017 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u40 Z1829 40),Z5729,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2821⟩,⟨⟨Z345,Z3823,Z345,Z345⟩,⟨(R u84 Z1221 84),Z5179,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u109 Z2121 109),Z5824,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2996 u106 106)⟩,⟨⟨Z556,Z4673,Z556,Z556⟩,⟨Z1497,Z5368,Z1497,Z1497⟩,(R u109 Z2322 109),Z3158⟩,⟨⟨Z781,Z4857,Z781,Z781⟩,⟨Z1579,Z5543,Z1579,Z1579⟩,Z2522,Z3298⟩⟩,⟨⟨⟨Z258,Z3614,Z258,Z258⟩,⟨(R Z1075 u81 81),(R Z5046 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z1937 40),Z5750,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2840⟩,⟨⟨Z382,Z3858,Z382,Z382⟩,⟨Z1288,(R Z5261 u106 106),Z1288,Z1288⟩,⟨Z2219,(R Z5847 u106 106),Z2219,Z2219⟩,Z3026⟩,⟨⟨(R u109 Z653 109),Z4759,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1530,Z5395,Z1530,Z1530⟩,(R u45 Z2398 45),(R Z3209 u118 118)⟩,⟨⟨Z800,Z4879,Z800,Z800⟩,⟨Z1630,Z5607,Z1630,Z1630⟩,(R u113 Z2614 113),Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,(R Z4885 u106 106),Z806,Z806⟩,⟨Z1640,Z5626,Z1640,Z1640⟩,(R u84 Z2661 84)⟩,⟨⟨Z271,Z3635,Z271,Z271⟩,⟨(R u54 Z1096 54),(R Z5053 u76 76),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5756,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z2871⟩,⟨⟨(R Z402 u104 104),Z3880,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u89 Z1321 89),Z5266,(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z2234,Z5856,Z2234,Z2234⟩,Z3033⟩,⟨⟨Z665,Z4767,Z665,Z665⟩,⟨Z1535,Z5413,Z1535,Z1535⟩,(R u109 Z2419 109),Z3220⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z920 84),(R Z4919 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,(R u113 Z2726 113)⟩,⟨⟨Z298,Z3713,Z298,Z298⟩,⟨Z1145,Z5104,Z1145,Z1145⟩,⟨(R u40 Z2031 40),Z5778,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R u10 Z472 10),(R Z4097 u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1383 89),Z5301,(R u89 Z1383 89),(R u89 Z1383 89)⟩,⟨Z2261,Z5880,Z2261,Z2261⟩,Z3078⟩,⟨⟨(R Z722 u74 74),Z4797,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,Z5477,Z1552,Z1552⟩,Z2474,Z3261⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3430,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1011 84),(R Z4966 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u35 Z1773 35),Z5713,(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2809⟩,⟨⟨Z331,Z3774,Z331,Z331⟩,⟨Z1179,Z5149,Z1179,Z1179⟩,⟨(R u40 Z2047 40),Z5807,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2971⟩,⟨⟨Z531,Z4560,Z531,Z531⟩,⟨Z1475,Z5341,Z1475,Z1475⟩,(R (R Z2294 u76 76) u106 106),Z3104⟩,⟨⟨Z767,Z4832,Z767,Z767⟩,⟨Z1568,Z5506,Z1568,Z1568⟩,(R u49 Z2501 49),Z3283⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3598,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1045,(R Z5030 u76 76),Z1045,Z1045⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5736 u106 106),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2829⟩,⟨⟨Z350,Z3843,Z350,Z350⟩,⟨(R u89 Z1262 89),Z5209,(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨(R u10 Z2151 10),Z5829,(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z3005⟩,⟨⟨(R Z561 u76 76),(R Z4733 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1519,Z5373,Z1519,Z1519⟩,(R u109 Z2327 109),Z3185⟩,⟨⟨Z787,Z4863,Z787,Z787⟩,⟨Z1602,Z5576,Z1602,Z1602⟩,(R u113 Z2551 113),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3324,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z813,Z4892,Z813,Z813⟩,⟨Z1646,Z5639,Z1646,Z1646⟩,(R u84 Z2672 84)⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,⟨Z1110,Z5072,Z1110,Z1110⟩,⟨Z1977,Z5760,Z1977,Z1977⟩,(R (R Z2889 u104 104) u118 118)⟩,⟨⟨Z406,Z3888,Z406,Z406⟩,⟨Z1360,Z5272,Z1360,Z1360⟩,⟨(R Z2239 u99 99),Z5862,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3044⟩,⟨⟨Z685,Z4775,Z685,Z685⟩,⟨Z1539,Z5450,Z1539,Z1539⟩,(R u109 Z2423 109),Z3239⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3390,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z934 u81 81),(R Z4932 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),Z5683,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u54 Z2748 54)⟩,⟨⟨Z308,Z3727,Z308,Z308⟩,⟨Z1164,Z5123,Z1164,Z1164⟩,⟨(R u40 Z2035 40),Z5782,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2949⟩,⟨⟨(R u10 Z478 10),Z4269,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u20 Z1399 20),Z5307,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2265,Z5887,Z2265,Z2265⟩,Z3084⟩,⟨⟨Z730,Z4801,Z730,Z730⟩,⟨Z1556,Z5484,Z1556,Z1556⟩,Z2484,Z3267⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1015 84),(R Z5007 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5721,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,Z2813⟩,⟨⟨Z335,Z3814,Z335,Z335⟩,⟨(R u20 Z1201 20),(R Z5165 u106 106),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u40 Z2051 40),Z5813,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2979⟩,⟨⟨Z536,Z4601,Z536,Z536⟩,⟨Z1481,Z5354,Z1481,Z1481⟩,(R u109 Z2315 109),(R u109 Z3141 109)⟩,⟨⟨Z772,Z4841,Z772,Z772⟩,⟨Z1572,Z5519,Z1572,Z1572⟩,(R u113 Z2507 113),Z3288⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3603,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1051,(R (R Z5036 u76 76) u106 106),Z1051,Z1051⟩,⟨(R u109 Z1905 109),Z5741,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2833⟩,⟨⟨Z355,Z3849,Z355,Z355⟩,⟨(R u89 Z1273 89),Z5220,(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,Z3011⟩,⟨⟨(R u10 Z566 10),(R Z4745 u76 76),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1523,(R Z5383 u106 106),Z1523,Z1523⟩,(R u109 Z2358 109),Z3197⟩,⟨⟨Z793,Z4870,Z793,Z793⟩,⟨Z1606,Z5583,Z1606,Z1606⟩,Z2575,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,Z4897,Z823,Z823⟩,⟨Z1654,Z5648,Z1654,Z1654⟩,Z2681⟩,⟨⟨Z289,Z3649,Z289,Z289⟩,⟨(R Z1125 u118 118),Z5082,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u35 Z1996 35),Z5765,(R u35 Z1996 35),(R u35 Z1996 35)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z447 65),Z3892,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1371 89),(R Z5285 u106 106),(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2245,Z5869,Z2245,Z2245⟩,Z3049⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨Z1543,Z5460,Z1543,Z1543⟩,(R u40 Z2452 40),Z3246⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),(R Z4936 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1751,Z5700,Z1751,Z1751⟩,(R u54 Z2755 54)⟩,⟨⟨Z321,Z3756,Z321,Z321⟩,⟨Z1169,Z5139,Z1169,Z1169⟩,⟨(R u40 Z2039 40),Z5788,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2959⟩,⟨⟨(R u10 Z482 10),Z4352,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u84 Z1425 84),Z5315,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2273,Z3089⟩,⟨⟨Z752,Z4808,Z752,Z752⟩,⟨Z1560,(R Z5490 u106 106),Z1560,Z1560⟩,(R u49 Z2490 49),Z3274⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3475,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1019 84),(R Z5013 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u35 Z1820 35),Z5726,(R u35 Z1820 35),(R u35 Z1820 35)⟩,Z2818⟩,⟨⟨Z342,Z3820,Z342,Z342⟩,⟨(R u84 Z1215 84),Z5171,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u40 Z2055 40),(R Z5820 u106 106),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z2993 u106 106)⟩,⟨⟨Z551,Z4633,Z551,Z551⟩,⟨(R u89 Z1486 89),Z5365,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u109 Z2319 109),(R u109 Z3150 109)⟩,⟨⟨Z776,Z4853,Z776,Z776⟩,⟨Z1576,Z5539,Z1576,Z1576⟩,(R u113 Z2512 113),Z3295⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3609,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u81 81),(R Z5043 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1920,Z5747,Z1920,Z1920⟩,Z2837⟩,⟨⟨Z374,Z3855,Z374,Z374⟩,⟨(R u89 (R Z1285 u81 81) 89),Z5245,(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨(R u35 Z2209 35),(R Z5842 u106 106),(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3023⟩,⟨⟨(R u10 Z581 10),Z4753,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨Z1527,Z5389,Z1527,Z1527⟩,(R u109 Z2365 109),(R Z3206 u118 118)⟩,⟨⟨Z797,(R Z4876 u106 106),Z797,Z797⟩,⟨Z1622,Z5604,Z1622,Z1622⟩,(R u113 Z2602 113),Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3376,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z827,(R Z4905 u76 76),Z827,Z827⟩,⟨Z1658,Z5657,Z1658,Z1658⟩,(R u113 Z2718 113)⟩,⟨⟨Z294,Z3691,Z294,Z294⟩,⟨Z1129,Z5093,Z1129,Z1129⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5772 u106 106),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u10 Z463 10),Z4017,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u89 Z1379 89),(R Z5294 u106 106),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2254,Z5874,Z2254,Z2254⟩,Z3053⟩,⟨⟨(R Z718 u74 74),Z4788,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1547,Z5465,Z1547,Z1547⟩,Z2458,Z3257⟩⟩,⟨⟨⟨Z88,Z3424,Z88,Z88⟩,⟨(R u84 Z1007 84),(R Z4948 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1761,Z5708,Z1761,Z1761⟩,(R u54 Z2759 54)⟩,⟨⟨Z325,Z3767,Z325,Z325⟩,⟨Z1174,Z5144,Z1174,Z1174⟩,⟨(R u40 Z2043 40),(R Z5796 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2965⟩,⟨⟨Z512,Z4521,Z512,Z512⟩,⟨(R Z1443 u76 76),Z5322,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R Z2290 u76 76) u106 106),Z3097⟩,⟨⟨Z758,Z4813,Z758,Z758⟩,⟨Z1564,Z5501,Z1564,Z1564⟩,(R u49 Z2495 49),Z3279⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3522,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1023,(R (R Z5022 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1858,Z5730,Z1858,Z1858⟩,Z2822⟩,⟨⟨Z346,Z3824,Z346,Z346⟩,⟨(R u84 Z1225 84),Z5188,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z2122 109),Z5825,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2997 u106 106)⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨Z1500,Z5369,Z1500,Z1500⟩,(R u109 Z2323 109),(R u54 Z3169 54)⟩,⟨⟨Z782,Z4858,Z782,Z782⟩,⟨Z1584,Z5560,Z1584,Z1584⟩,(R u54 (R u49 Z2527 49) 54),Z3299⟩⟩,⟨⟨⟨Z262,Z3616,Z262,Z262⟩,⟨Z1076,(R Z5047 u76 76),Z1076,Z1076⟩,⟨(R u54 (R u40 Z1940 40) 54),Z5752,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,(R u54 Z2842 54)⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨(R u10 Z1307 10),Z5262,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2221,(R Z5848 u106 106),Z2221,Z2221⟩,Z3028⟩,⟨⟨(R u109 Z654 109),Z4760,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1531,Z5403,Z1531,Z1531⟩,(R u109 Z2409 109),(R Z3210 u118 118)⟩,⟨⟨Z801,Z4880,Z801,Z801⟩,⟨Z1631,(R Z5610 u106 106),Z1631,Z1631⟩,(R u113 Z2616 113),Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z807,Z4889,Z807,Z807⟩,⟨Z1641,Z5628,Z1641,Z1641⟩,(R u84 Z2664 84)⟩,⟨⟨Z272,Z3637,Z272,Z272⟩,⟨Z1104,Z5058,Z1104,Z1104⟩,⟨(R (R Z1973 u104 104) u118 118),Z5757,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z2875⟩,⟨⟨(R Z403 u104 104),Z3881,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u89 Z1323 89),Z5268,(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨(R Z2236 u99 99),Z5857,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3035⟩,⟨⟨Z671,Z4769,Z671,Z671⟩,⟨Z1536,Z5435,Z1536,Z1536⟩,(R u109 Z2420 109),Z3229⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),(R Z4926 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1723,Z5662,Z1723,Z1723⟩,(R u54 Z2736 54)⟩,⟨⟨Z299,Z3722,Z299,Z299⟩,⟨Z1149,Z5107,Z1149,Z1149⟩,⟨(R u40 Z2032 40),Z5779,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R u10 Z474 10),Z4157,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1384,Z5302,Z1384,Z1384⟩,⟨Z2262,Z5881,Z2262,Z2262⟩,Z3079⟩,⟨⟨(R Z723 u74 74),Z4798,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,Z2480,Z3262⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1012 84),(R Z4998 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5715,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,Z2810⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,⟨(R u20 Z1187 20),Z5161,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u40 Z2048 40),Z5808,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2972⟩,⟨⟨Z533,Z4568,Z533,Z533⟩,⟨(R u89 Z1478 89),Z5344,(R u89 Z1478 89),(R u89 Z1478 89)⟩,(R u45 Z2300 45),(R u45 Z3108 45)⟩,⟨⟨Z768,Z4833,Z768,Z768⟩,⟨Z1569,Z5508,Z1569,Z1569⟩,(R u49 Z2503 49),Z3284⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3599,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1046,(R Z5031 u76 76),Z1046,Z1046⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5737 u106 106),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2830⟩,⟨⟨Z351,Z3845,Z351,Z351⟩,⟨(R u89 Z1264 89),Z5211,(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨(R u10 Z2152 10),Z5830,(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z3006⟩,⟨⟨(R Z562 u76 76),(R Z4742 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1520,Z5374,Z1520,Z1520⟩,(R u109 Z2328 109),Z3188⟩,⟨⟨Z788,Z4864,Z788,Z788⟩,⟨Z1603,Z5577,Z1603,Z1603⟩,(R u113 Z2556 113),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z817,Z4893,Z817,Z817⟩,⟨Z1648,Z5640,Z1648,Z1648⟩,(R u84 Z2673 84)⟩,⟨⟨Z286,Z3644,Z286,Z286⟩,⟨Z1116,Z5077,Z1116,Z1116⟩,⟨(R u40 (R u35 Z1983 35) 40),Z5762,(R u40 (R u35 Z1983 35) 40),(R u40 (R u35 Z1983 35) 40)⟩,(R (R Z2890 u104 104) u118 118)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3889,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1363 u25 25),Z5273,(R Z1363 u25 25),(R Z1363 u25 25)⟩,⟨(R Z2240 u99 99),Z5863,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3046⟩,⟨⟨(R u10 Z688 10),Z4776,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1540,Z5456,Z1540,Z1540⟩,(R u109 Z2424 109),Z3242⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z4933 u76 76),Z936,Z936⟩,⟨(R Z1736 u33 33),(R Z5689 u106 106),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u54 Z2749 54)⟩,⟨⟨Z309,Z3729,Z309,Z309⟩,⟨Z1165,Z5127,Z1165,Z1165⟩,⟨(R u40 Z2036 40),Z5784,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2952⟩,⟨⟨(R u10 Z479 10),Z4272,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u20 Z1411 20),Z5308,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2266,Z5888,Z2266,Z2266⟩,Z3085⟩,⟨⟨Z732,Z4802,Z732,Z732⟩,⟨Z1557,Z5486,Z1557,Z1557⟩,(R Z2485 u104 104),Z3268⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3471,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1016 84),(R Z5008 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5722,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2815⟩,⟨⟨Z336,Z3816,Z336,Z336⟩,⟨(R u84 Z1209 84),Z5166,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u40 Z2052 40),(R Z5817 u106 106),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2983⟩,⟨⟨Z537,Z4605,Z537,Z537⟩,⟨Z1482,Z5359,Z1482,Z1482⟩,(R u109 Z2316 109),(R u109 Z3143 109)⟩,⟨⟨Z773,Z4843,Z773,Z773⟩,⟨Z1573,Z5520,Z1573,Z1573⟩,(R u113 Z2508 113),Z3289⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3604,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1057,(R (R Z5037 u76 76) u106 106),Z1057,Z1057⟩,⟨(R u109 Z1906 109),Z5743,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2834⟩,⟨⟨(R u40 Z357 40),Z3850,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u89 Z1274 89),Z5238,(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨(R u35 Z2197 35),Z5835,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3020⟩,⟨⟨(R u10 Z569 10),(R Z4746 u76 76),(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1524,Z5384,Z1524,Z1524⟩,(R u109 Z2359 109),Z3200⟩,⟨⟨Z794,Z4872,Z794,Z794⟩,⟨Z1609,(R Z5601 u106 106),Z1609,Z1609⟩,(R u49 Z2586 49),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u76 76),Z4899,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1655,Z5649,Z1655,Z1655⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨Z291,Z3651,Z291,Z291⟩,⟨(R Z1126 u118 118),Z5083,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2019,Z5766,Z2019,Z2019⟩,(R u113 Z2921 113)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3992,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1373,Z5286,Z1373,Z1373⟩,⟨Z2246,Z5870,Z2246,Z2246⟩,Z3050⟩,⟨⟨Z711,Z4783,Z711,Z711⟩,⟨Z1544,Z5462,Z1544,Z1544⟩,(R u40 Z2453 40),Z3248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z971 84),(R Z4941 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1757,Z5701,Z1757,Z1757⟩,(R u54 Z2756 54)⟩,⟨⟨Z322,Z3762,Z322,Z322⟩,⟨Z1170,Z5140,Z1170,Z1170⟩,⟨(R u40 Z2040 40),Z5790,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2960⟩,⟨⟨(R u10 Z483 10),Z4456,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u84 Z1429 84),Z5316,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2274,Z3090⟩,⟨⟨Z755,Z4809,Z755,Z755⟩,⟨Z1561,Z5494,Z1561,Z1561⟩,(R u49 Z2491 49),Z3276⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3517,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1020 84),(R (R Z5014 u76 76) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u40 (R u35 Z1823 35) 40),Z5727,(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,Z2819⟩,⟨⟨Z343,Z3821,Z343,Z343⟩,⟨(R u84 Z1219 84),(R Z5177 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u40 Z2056 40),(R Z5822 u106 106),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2994⟩,⟨⟨Z554,Z4636,Z554,Z554⟩,⟨(R u89 Z1490 89),(R Z5366 u106 106),(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u109 Z2320 109),(R u109 Z3151 109)⟩,⟨⟨Z777,Z4854,Z777,Z777⟩,⟨Z1577,Z5540,Z1577,Z1577⟩,(R u113 Z2515 113),Z3296⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3612,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1072 u81 81),(R Z5044 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,Z2838⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R u89 (R Z1286 u81 81) 89),Z5254,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨Z2212,(R Z5843 u106 106),Z2212,Z2212⟩,Z3024⟩,⟨⟨Z590,Z4757,Z590,Z590⟩,⟨Z1528,Z5391,Z1528,Z1528⟩,(R Z2381 u106 106),Z3207⟩,⟨⟨Z798,Z4877,Z798,Z798⟩,⟨Z1627,Z5605,Z1627,Z1627⟩,(R u113 Z2603 113),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z828 u76 76),(R Z4907 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2719 113)⟩,⟨⟨Z295,Z3692,Z295,Z295⟩,⟨Z1132,Z5098,Z1132,Z1132⟩,⟨(R (R Z2026 u99 99) u104 104),(R Z5773 u106 106),(R (R Z2026 u99 99) u104 104),(R (R Z2026 u99 99) u104 104)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u10 Z466 10),Z4020,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u89 Z1380 89),Z5298,(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨Z2255,Z5876,Z2255,Z2255⟩,Z3055⟩,⟨⟨(R Z719 u74 74),Z4790,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1549,(R Z5466 u106 106),Z1549,Z1549⟩,Z2467,Z3258⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3425,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1008 84),(R Z4955 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1762 u106 106),Z5709,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u54 Z2760 54)⟩,⟨⟨Z326,Z3769,Z326,Z326⟩,⟨Z1175,Z5145,Z1175,Z1175⟩,⟨(R u40 Z2044 40),(R Z5798 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2967⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨Z1447,Z5323,Z1447,Z1447⟩,(R (R Z2291 u76 76) u106 106),Z3100⟩,⟨⟨Z759,Z4818,Z759,Z759⟩,⟨Z1565,Z5503,Z1565,Z1565⟩,(R u49 Z2496 49),Z3280⟩⟩,⟨⟨⟨Z194,Z3524,Z194,Z194⟩,⟨Z1025,(R Z5023 u76 76),Z1025,Z1025⟩,⟨Z1859,(R Z5732 u106 106),Z1859,Z1859⟩,Z2823⟩,⟨⟨Z347,Z3825,Z347,Z347⟩,⟨(R u84 Z1226 84),Z5197,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u109 Z2128 109),Z5826,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2998 u106 106)⟩,⟨⟨Z558,Z4677,Z558,Z558⟩,⟨Z1501,Z5370,Z1501,Z1501⟩,(R u109 Z2324 109),Z3171⟩,⟨⟨Z783,Z4859,Z783,Z783⟩,⟨Z1586,Z5562,Z1586,Z1586⟩,(R u54 (R u49 Z2528 49) 54),Z3300⟩⟩,⟨⟨⟨Z268,Z3618,Z268,Z268⟩,⟨Z1084,(R Z5049 u76 76),Z1084,Z1084⟩,⟨(R u54 Z1943 54),Z5753,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u54 (R u40 Z2843 40) 54)⟩,⟨⟨Z387,Z3863,Z387,Z387⟩,⟨(R u89 Z1315 89),Z5263,(R u89 Z1315 89),(R u89 Z1315 89)⟩,⟨Z2222,(R Z5849 u106 106),Z2222,Z2222⟩,Z3029⟩,⟨⟨(R u109 Z657 109),Z4762,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1532,Z5408,Z1532,Z1532⟩,(R u109 Z2410 109),Z3211⟩,⟨⟨Z802,Z4881,Z802,Z802⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,(R Z2626 u99 99),Z3316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529911 ok529911)
