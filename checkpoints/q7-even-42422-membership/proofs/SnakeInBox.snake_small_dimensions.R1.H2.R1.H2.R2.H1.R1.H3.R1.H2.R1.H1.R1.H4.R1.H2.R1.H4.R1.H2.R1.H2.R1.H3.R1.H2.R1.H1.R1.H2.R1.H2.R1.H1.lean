import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310257855) (lf 57349) (lf 57349)) (node (lf 53328528777233) (lf 8264961079325340647440) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956091) (lf 9298239976024551850036) (lf 69823350956091) (lf 69823350956091)) (lf 133056612319460)) (node (node (lf 81000834017453136398098442) (lf 3350935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 128655344124042) (lf 1135012667535654936) (lf 128655344124042) (lf 128655344124042)) (node (lf 9445602264933327044768) (lf 9372081002112122585152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590605)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 133602810945683) (lf 9297933719155262193694) (lf 133602810945683) (lf 133602810945683)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (lf 16577880275)) (node (node (lf 12550627467) (lf 113259361624080) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 9298023798844391161900) (lf 16711622839) (lf 16711622839)) (lf 1826971) (lf 136905775325369))) (node (node (node (lf 80273610948740) (lf 70927023743073) (lf 80273610948740) (lf 80273610948740)) (node (lf 123708011454621) (lf 927853683088654352) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216607263) (lf 963883582169464886) (lf 69823216607263) (lf 69823216607263)) (lf 16577798375)) (node (node (lf 1171471) (lf 3227925) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 1080987063388209176) (lf 130304812884133) (lf 130304812884133)) (node (lf 179227241136134) (lf 9150548940839411433544) (lf 179227241136134) (lf 179227241136134)) (lf 13503584176538450182190)) (node (node (lf 83417800140907063963435012) (lf 3162467) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 9297978755151535980574) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986683991) (lf 2015350) (lf 7986683991) (lf 7986683991)) (lf 139104664461493)) (node (node (lf 103914654638221) (lf 1080987063388209187) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276699) (lf 9297978763947629002798) (lf 105015911276699) (lf 105015911276699)) (lf 16980353229) (lf 17114816699))) (node (node (node (lf 9597689991) (lf 141304359002337) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 8855446040869469945872) (lf 12282355879) (lf 12282355879)) (node (lf 7084410014100092207262) (lf 9298077849736501100602) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1925227)) (node (node (lf 113811198713999) (lf 3244321) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040583343) (lf 9297942725255005323292) (lf 16040583343) (lf 16040583343)) (node (lf 15906480331) (lf 8855401037858544992332) (lf 15906480331) (lf 15906480331)) (lf 140203773255855)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 963883580558852126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108007568553951382) (lf 136905775538391)) (node (node (lf 86441664369572614550798358) (lf 9371648630159615164432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95507501207548606221221916) (lf 9150593962542034059310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8657838169) (lf 141304224653533))) (node (node (node (lf 1155211) (lf 9482770506747171700928) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 918821190502694936) (lf 1450121) (lf 1450121)) (node (lf 106115691421881) (lf 9371864829330008408128) (lf 106115691421881) (lf 106115691421881)) (lf 68727060930637)) (node (node (lf 1140973581) (lf 3326269) (lf 1140973581) (lf 1140973581)) (node (lf 12953460881) (lf 9298023790048298139676) (lf 12953460881) (lf 12953460881)) (node (lf 5167980561) (lf 1144037464479875168) (lf 5167980561) (lf 5167980561)) (lf 141303419363505)) (node (node (lf 963870386419851398) (lf 3342711) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617327796375) (lf 7527055302971760164908) (lf 100617327796375) (lf 100617327796375)) (lf 16711885015) (lf 9372063017957968232630)) (node (node (lf 122608365592719) (lf 8855211853688846254096) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 8265006135112823734324) (lf 106115557138605) (lf 106115557138605)) (lf 876645) (lf 69826975227967)))) (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 90119) (lf 90119)) (node (lf 87046200935750735069642768) (lf 8264979093723850162192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356146207) (lf 8264979114614571089974) (lf 35738356146207) (lf 35738356146207)) (lf 16443580645)) (node (node (lf 112709673787525) (lf 3244301) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685025453) (lf 1080973869248479256) (lf 12685025453) (lf 12685025453)) (node (lf 13758963845) (lf 8855355999663247949896) (lf 13758963845) (lf 13758963845)) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (node (lf 837769598330101906) (lf 6715425577628246376478) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1728661) (lf 1146892) (lf 1728661) (lf 1728661)) (lf 2007157)) (node (node (lf 18143888187405) (lf 113260166930460) (lf 18143888187405) (lf 18143888187405)) (node (lf 1116998273120780468) (lf 8855355984270085161004) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 2056395) (lf 141303956054201))) (node (node (node (lf 10000343173) (lf 70926889590881) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079196) (lf 9150503874056812068880) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96114251527134608856825886) (lf 8855446061760190873654) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1108016365787996326)) (node (node (lf 81604190059559036492267526) (lf 3162391) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1144046255204073496) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 9298167929425630068808) (lf 15638143177) (lf 15638143177)) (lf 140203907735783)) (node (node (lf 10182836931262867980292) (lf 3309923) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460787) (lf 8265006123018195828766) (lf 134702859460787) (lf 134702859460787)) (lf 7986667543) (lf 66528440377431)) (node (node (lf 6936696433977169445004) (lf 113259361533968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12550824091) (lf 9298023799943902789678) (lf 12550824091) (lf 12550824091)) (lf 15101321431) (lf 68727732084845))) (node (node (node (lf 11208417415) (lf 141304358904001) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 9150666003643397701648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588483047582) (lf 9371954898024021098554) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906726091)) (node (node (lf 96217938911367) (lf 3457327) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 927840489754230812) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480269) (lf 9372026965513663807564) (lf 15906480269) (lf 15906480269)) (lf 9372026984762365821102)) (node (node (lf 84023517546408279848181766) (lf 3178869) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161715) (lf 9150548917749667250206) (lf 65425170161715) (lf 65425170161715)) (lf 48934106505241) (lf 140204444672183)) (node (node (lf 88521357582479) (lf 7084261372214724771856) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714816837451367415836) (lf 9298239972726016966702) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123710025179297) (lf 139104664527037))) (node (node (node (lf 13624270987) (lf 9482761497348356702400) (lf 13624270987) (lf 13624270987)) (node (lf 1908873) (lf 1080950779503951896) (lf 1908873) (lf 1908873)) (node (lf 141300197744825) (lf 1135020368680943680) (lf 141300197744825) (lf 141300197744825)) (lf 110016824881924623630630988)) (node (node (lf 88520417992845) (lf 3277119) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 7584096329) (lf 1135043459364651128) (lf 7584096329) (lf 7584096329)) (lf 1085498367919587504)) (node (node (lf 48930482233367) (lf 3219847) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (lf 15101272265) (lf 2039929)) (node (node (lf 8191210140627843104910) (lf 7084333429808762830864) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 9298059832039456702516) (lf 139101174472861) (lf 139101174472861)) (lf 942183) (lf 141304358985967)))) (node (node (node (node (lf 286731) (lf 2105473) (lf 286731) (lf 286731)) (node (lf 87046201075363972785569808) (lf 8855301925681393827856) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 34638576148511) (lf 9371810780636921724982) (lf 34638576148511) (lf 34638576148511)) (lf 15906676901)) (node (node (lf 112710479093893) (lf 3162383) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218149) (lf 123159127523352) (lf 15906218149) (lf 15906218149)) (node (lf 1679493) (lf 963883583377424456) (lf 1679493) (lf 1679493)) (lf 9298240007367613317292)) (node (node (lf 14161207443) (lf 3178841) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620322962) (lf 8264952079822667284510) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2007257) (lf 1310752) (lf 2007257) (lf 2007257)) (lf 13724936103172250681396)) (node (node (lf 85837127663781805736280076) (lf 113262583087139) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819341499) (lf 1117005968829251628) (lf 12819341499) (lf 12819341499)) (lf 8389369885) (lf 9187586568371679461560))) (node (node (node (lf 1155205) (lf 70926621089889) (lf 1155205) (lf 1155205)) (node (lf 417827) (lf 1008919575893114896) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 9298239977124063477814) (lf 106115691405471) (lf 106115691405471)) (lf 15638257865)) (node (node (lf 9961448981879765196806) (lf 3293463) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879702671) (lf 9371657643955939688476) (lf 11879702671) (lf 11879702671)) (node (lf 15772262603) (lf 9298276015816687157320) (lf 15772262603) (lf 15772262603)) (lf 140203907735727)) (node (node (lf 12147990677) (lf 3244397) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447573) (lf 927851485004890142) (lf 103916265447573) (lf 103916265447573)) (lf 122610110881943) (lf 69826975031351)) (node (node (lf 8117414155484147122316) (lf 6346382602065745772560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026781) (lf 9371846805035894243374) (lf 35738222026781) (lf 35738222026781)) (lf 14967038159) (lf 68727329366109))) (node (node (node (lf 9731907717) (lf 141304224751809) (lf 9731907717) (lf 9731907717)) (node (lf 1515687) (lf 9372062961325334003728) (lf 1515687) (lf 1515687)) (node (lf 70922862583869) (lf 927851487286591552) (lf 70922862583869) (lf 70922862583869)) (lf 1958123)) (node (node (lf 6420178585566483398790) (lf 3277107) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362477585) (lf 9371756723147742019612) (lf 4362477585) (lf 4362477585)) (node (lf 130856783569098) (lf 1008923978100375638) (lf 130856783569098) (lf 130856783569098)) (lf 70926084202605)) (node (node (lf 118209782145171) (lf 3309941) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 9371954882630858309662) (lf 101717107957911) (lf 101717107957911)) (lf 12691900407449987498056) (lf 140204310421719)) (node (node (lf 122606352326799) (lf 8264852992934283558928) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 9372080992216517935150) (lf 106115557187741) (lf 106115557187741)) (lf 141302345474209) (lf 9445872513900345000124))) (node (node (node (lf 24740152582155) (lf 3219847) (lf 24740152582155) (lf 24740152582155)) (node (lf 12550774923) (lf 1008905279020367896) (lf 12550774923) (lf 12550774923)) (node (lf 106115557105825) (lf 9150593972437638709312) (lf 106115557105825) (lf 106115557105825)) (lf 110016824881924623227781164)) (node (node (lf 88520417976457) (lf 3473729) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 1135020366265024540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271053890715720) (lf 9150593984532266614870) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 1990771)) (node (node (lf 10671595675) (lf 3539327) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925158) (lf 7527109346167288709164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1117015867454570696) (lf 70926621122649)) (node (node (lf 18144022470681) (lf 8855220860888101011472) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697964) (lf 1008919578309034036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 942115) (lf 141304358953151)))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 927851484065366032) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216705567) (lf 9371846809433940754486) (lf 69823216705567) (lf 69823216705567)) (lf 7986864231)) (node (node (lf 7527046280383705464964) (lf 3293455) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 139651802185752) (lf 103915728511117) (lf 103915728511117)) (node (lf 179227241136200) (lf 1135020369217814600) (lf 179227241136200) (lf 179227241136200)) (lf 110621361578709332567834670)) (node (node (lf 1220629) (lf 3293529) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 927841589400092702) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810581) (lf 1769560) (lf 1810581) (lf 1810581)) (lf 16712114419)) (node (node (lf 86322065875085) (lf 131955220676643) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393267) (lf 9372080991117006307372) (lf 138001394393267) (lf 138001394393267)) (lf 15101304989) (lf 17114833147))) (node (node (node (lf 1105927) (lf 116061638510497148659695680) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 1144027564714475536) (lf 15369347237) (lf 15369347237)) (node (lf 105015911309487) (lf 8265006138411358617658) (lf 105015911309487) (lf 105015911309487)) (lf 16712081641)) (node (node (lf 96216999387271) (lf 3490077) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226791) (lf 927836091707654172) (lf 12819226791) (lf 12819226791)) (node (lf 15772246155) (lf 1080977173957705804) (lf 15772246155) (lf 15772246155)) (lf 131407411798191)) (node (node (lf 47830836387863) (lf 3162479) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 9298059819944828796958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917878962176150) (lf 113038991888536552793096246)) (node (node (lf 34636831121431) (lf 7526974222785304559632) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311917) (lf 1080977171944439854) (lf 68723839311917) (lf 68723839311917)) (lf 14966972575) (lf 139105067245805))) (node (node (node (lf 1138699) (lf 141303956250849) (lf 1138699) (lf 1138699)) (node (lf 1515685) (lf 113260166873112) (lf 1515685) (lf 1515685)) (node (lf 96718788228421268288241712) (lf 8265060184905422045248) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68727060930667)) (node (node (lf 7600842271574581174406) (lf 3195197) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 9150422815860589019164) (lf 16174686383) (lf 16174686383)) (node (lf 130856783569038) (lf 1144031966921736278) (lf 130856783569038) (lf 130856783569038)) (lf 132507192107241)) (node (node (lf 819742003734659206) (lf 3228023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 9298275992726942973982) (lf 135802102669463) (lf 135802102669463)) (lf 103972048137830297584074776) (lf 140204310192311)) (node (node (lf 105014032031887) (lf 6862963493724590800912) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 9371765743541136310324) (lf 139100906021045) (lf 139100906021045)) (lf 1153045214564941984) (lf 2089087))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259734666) (lf 1135007169977434136) (lf 102266259734666) (lf 102266259734666)) (node (lf 7121298999747529801888) (lf 9298239982621621616704) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057823917)) (node (node (lf 792713258540826760) (lf 3162439) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 100617462112403) (lf 9371954881531346681884) (lf 100617462112403) (lf 100617462112403)) (node (lf 1513271053890682896) (lf 9298240000213807661152) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 16577896691)) (node (node (lf 10671579283) (lf 3277185) (lf 10671579283) (lf 10671579283)) (node (lf 4362543129) (lf 7896071249239915102252) (lf 4362543129) (lf 4362543129)) (lf 1810587) (lf 136905775554777)) (node (node (lf 53328528793625) (lf 927840488948924432) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 8855401024664405458996) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 140204578889919))))) (node (node (node (node (node (lf 90117) (lf 140203773386943) (lf 90117) (lf 90117)) (node (lf 53328528744465) (lf 9297978747454954586128) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356211759) (lf 9372026952319524274228) (lf 35738356211759) (lf 35738356211759)) (lf 1876069)) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1144019866924613656) (lf 1417261) (lf 1417261)) (node (lf 9445602263833815416992) (lf 927853686846750792) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 130307497500845)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 102816619585683) (lf 7527055295275178770462) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777875) (lf 9298276037806919712880) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 6862900449933387776138) (lf 1080943082922598416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 9371810775139363586092) (lf 12953526453) (lf 12953526453)) (lf 1728715) (lf 141303956283609))) (node (node (node (lf 1089541) (lf 70927023743041) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 7896125277042280857616) (lf 123708011454609) (lf 123708011454609)) (node (lf 96111964126363120197550110) (lf 1008919578443251766) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16577847527)) (node (node (lf 25839664226315) (lf 3277077) (lf 25839664226315) (lf 25839664226315)) (node (lf 130303739076749) (lf 1117015860944044056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (lf 140203907735787)) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702591025331) (lf 8264979101420431556638) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401623) (lf 2097280) (lf 5973401623) (lf 5973401623)) (lf 16980549813)) (node (node (lf 121506840682637) (lf 702640708586242064) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001528610995) (lf 9371783754641110941742) (lf 138001528610995) (lf 138001528610995)) (lf 14832738461) (lf 16846315707))) (node (node (node (lf 10134560903) (lf 141304358969585) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 9150593946049359642640) (lf 11745419399) (lf 11745419399)) (node (lf 9371810785588751548590) (lf 1008919578711687226) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7449976939)) (node (node (lf 96217938911371) (lf 3277089) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040452239) (lf 9371729701549977747484) (lf 16040452239) (lf 16040452239)) (node (lf 13758980237) (lf 8855446073854818779212) (lf 13758980237) (lf 13758980237)) (lf 9372026984762366017742)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1008919576832639006) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 136905775538359)) (node (node (lf 88521357615255) (lf 6420178585559972954128) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919687724) (lf 9298167915131978907694) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 6510288929) (lf 141304224653501))) (node (node (node (lf 13624254603) (lf 9482770506747171569856) (lf 13624254603) (lf 13624254603)) (node (lf 1908913) (lf 113260301107224) (lf 1908913) (lf 1908913)) (node (lf 106115691421857) (lf 1008919579114340416) (lf 106115691421857) (lf 106115691421857)) (lf 62129722466349)) (node (node (lf 2214731791) (lf 3162431) (lf 2214731791) (lf 2214731791)) (node (lf 16174817457) (lf 9371810766343270563868) (lf 16174817457) (lf 16174817457)) (node (lf 7584096333) (lf 1117024662808625264) (lf 7584096333) (lf 7584096333)) (lf 141303419347177)) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 927837192293040172) (lf 135801968418983) (lf 135801968418983)) (lf 123709622509769) (lf 9150697582724241866934)) (node (node (lf 7010483411371519295630) (lf 9297933711458680799248) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 9150449850652492824628) (lf 139101174472885) (lf 139101174472885)) (lf 942181) (lf 115457138711704186634747998)))) (node (node (node (node (lf 155655) (lf 9445881521099197104318) (lf 155655) (lf 155655)) (node (lf 87046201075363972919820312) (lf 7527136352371890192400) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823350956079) (lf 8265006136212335362102) (lf 69823350956079) (lf 69823350956079)) (lf 1908965)) (node (node (lf 95118293082253) (lf 3260685) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 113263388491800) (lf 11879686285) (lf 11879686285)) (node (lf 1876169) (lf 9150503904843137646664) (lf 1876169) (lf 1876169)) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 3260753) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620331187) (lf 7527082316872943042590) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1810649) (lf 1163278) (lf 1810649) (lf 1810649)) (lf 68727597867061)) (node (node (lf 33537319477269) (lf 113260301148190) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 9298077842039919706156) (lf 1531963) (lf 1531963)) (lf 1663131) (lf 9445854497302812360920))) (node (node (node (lf 1122437) (lf 70926889525345) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624773776) (lf 9298077826646756917264) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608588390430) (lf 9150593966940080570422) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8121032777)) (node (node (lf 9961376916589078724614) (lf 3211543) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61027123585039) (lf 1144050653250650136) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564270217) (lf 9371954905720602493000) (lf 14564270217) (lf 14564270217)) (lf 132507192058063)) (node (node (lf 10182836931263069331460) (lf 3342691) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 8855301933377975222302) (lf 99517816152213) (lf 99517816152213)) (lf 135804250415315) (lf 69827109511255)) (node (node (lf 8117288054694580748428) (lf 963849490866044944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16845856947) (lf 9371810776238875213870) (lf 16845856947) (lf 16845856947)) (lf 15101321423) (lf 70926889558125))) (node (node (node (lf 747680011046158471) (lf 141304358772929) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 466993) (lf 9298239956233342550032) (lf 466993) (lf 466993)) (node (lf 9371806279240076607646) (lf 9372026955618059157562) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1941739)) (node (node (lf 113810124955783) (lf 3162419) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715618958) (lf 8264952078723155656732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097464460) (lf 9298276018015710412876) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9372026984762097385646)) (node (node (lf 84023517546408279781031942) (lf 3195253) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633258007) (lf 8855446048566051340318) (lf 65424633258007) (lf 65424633258007)) (lf 66526426882073) (lf 136905775440087)) (node (node (lf 105014166282391) (lf 7379409277394614468624) (lf 105014166282391) (lf 105014166282391)) (node (lf 95509714830349899516968988) (lf 9372026949020989390894) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 141302345490593) (lf 139104127525053))) (node (node (node (lf 1269899) (lf 3162371) (lf 1269899) (lf 1269899)) (node (lf 8560118009300832780424) (lf 864785690750451736) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115691323553) (lf 1144027567935701056) (lf 106115691323553) (lf 106115691323553)) (lf 110016824881924623630630956)) (node (node (lf 97316511015053) (lf 3326271) (lf 97316511015053) (lf 97316511015053)) (node (lf 32439284441139) (lf 9371864809538799108124) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510157841) (lf 1144050658619408504) (lf 6510157841) (lf 6510157841)) (lf 1153054011731837104)) (node (node (lf 48932092846103) (lf 3359103) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505322647) (lf 9297969755648862617644) (lf 135802505322647) (lf 135802505322647)) (lf 16711950553) (lf 70926621139061)) (node (node (lf 8191210140627843072142) (lf 7527055287578597376016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103915996946589) (lf 927853685504573492) (lf 103915996946589) (lf 103915996946589)) (lf 843811) (lf 141304358985919)))) (node (node (node (node (lf 9518673074317735018500) (lf 70927023841401) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 88521357631633) (lf 9150449830861283524624) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823216705591) (lf 927851486615502902) (lf 69823216705591) (lf 69823216705591)) (lf 2007269)) (node (node (lf 112711552966797) (lf 3211535) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992653) (lf 131955220676632) (lf 12684992653) (lf 12684992653)) (node (lf 15369609349) (lf 1008919579651211336) (lf 15369609349) (lf 15369609349)) (lf 1957999)) (node (node (lf 12013756563) (lf 3211609) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 9150395795362336374814) (lf 1482805) (lf 1482805)) (node (lf 1777813) (lf 1458226) (lf 1777813) (lf 1777813)) (lf 13724918087124272316468)) (node (node (lf 85837127663781805736230924) (lf 113263120023587) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001528627387) (lf 8855446056262632734764) (lf 138001528627387) (lf 138001528627387)) (lf 1843421) (lf 9445854497302006923448))) (node (node (node (lf 11074183301) (lf 70926621089857) (lf 11074183301) (lf 11074183301)) (node (lf 3557138469) (lf 1080977169931173904) (lf 3557138469) (lf 3557138469)) (node (lf 106115691372719) (lf 9372026953419035902006) (lf 106115691372719) (lf 106115691372719)) (lf 16175145189)) (node (node (lf 9961448981879698046982) (lf 3326231) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040468655) (lf 6641602571436743295004) (lf 16040468655) (lf 16040468655)) (node (lf 13758980235) (lf 9372062992111659581512) (lf 13758980235) (lf 13758980235)) (lf 132507191861423)) (node (node (lf 810733704834072708) (lf 3260781) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996881045) (lf 8265042151815214858270) (lf 103915996881045) (lf 103915996881045)) (lf 135804250415255) (lf 113039213253971786519593046)) (node (node (lf 8117414157133615890572) (lf 6420169578360718196752) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311931) (lf 927853685101920302) (lf 68723839311931) (lf 68723839311931)) (lf 17114587351) (lf 68727329366077))) (node (node (node (lf 13490004101) (lf 141304224686305) (lf 13490004101) (lf 13490004101)) (node (lf 1368201) (lf 774704900767711256) (lf 1368201) (lf 1368201)) (node (lf 70922862583841) (lf 8265042170506912530496) (lf 70922862583841) (lf 70922862583841)) (lf 2056427)) (node (node (lf 7600770206283894702214) (lf 3309875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 7084387479601361141788) (lf 11879702701) (lf 11879702701)) (node (lf 122059683872910) (lf 1080981572138434646) (lf 122059683872910) (lf 122059683872910)) (lf 7584211053)) (node (node (lf 118208171532423) (lf 3342709) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 9150666011339979096094) (lf 135802102669491) (lf 135802102669491)) (lf 12691792317210438467608) (lf 140204310421687)) (node (node (lf 122608365609119) (lf 8855148803294062952464) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 8264961099116549947444) (lf 139101174472891) (lf 139101174472891)) (lf 141302345441441) (lf 9445872513899808129212))) (node (node (node (lf 42333143932939) (lf 3227907) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550791307) (lf 1080962874132037656) (lf 12550791307) (lf 12550791307)) (node (lf 141300197728417) (lf 9298167925027583557696) (lf 141300197728417) (lf 141300197728417)) (lf 132507057873101)) (node (node (lf 97317584773261) (lf 3506497) (lf 97317584773261) (lf 97317584773261)) (node (lf 92487031319405306755432466) (lf 1144027565519781916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1513262256455483408) (lf 9371954913417183887446) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 7986913395)) (node (node (lf 10537361555) (lf 3178881) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827037) (lf 113643749955258445145505848)) (node (node (lf 18144022470673) (lf 9150368766067990708240) (lf 18144022470673) (lf 18144022470673)) (node (lf 9298023808194401697948) (lf 1080977172347093044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13060808272824844976162) (lf 141304358887647)))) (node (node (node (node (lf 1138823) (lf 70927023808625) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 7896107262643771342864) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638307647519) (lf 7896125297933001785398) (lf 34638307647519) (lf 34638307647519)) (lf 909415)) (node (node (lf 7527046286980976582794) (lf 3326223) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 1008923970718318616) (lf 130304812916909) (lf 130304812916909)) (node (lf 179226167279622) (lf 1144027568472571976) (lf 179226167279622) (lf 179226167279622)) (lf 13503521126143666995246)) (node (node (lf 15944596496403) (lf 3342681) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412501) (lf 7896026205547059920926) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007189) (lf 1933420) (lf 2007189) (lf 2007189)) (lf 16980582645)) (node (node (lf 103914386186381) (lf 136353267253283) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107355) (lf 6715425586424339398702) (lf 12685107355) (lf 12685107355)) (lf 1810637) (lf 16980599027))) (node (node (node (lf 1543626759) (lf 116061638510497148122693696) (lf 1543626759) (lf 1543626759)) (node (lf 15369412773) (lf 8265105194513416765456) (lf 15369412773) (lf 15369412773)) (node (lf 105015911243935) (lf 927851486883938362) (lf 105015911243935) (lf 105015911243935)) (lf 16175145161)) (node (node (lf 113809185431687) (lf 3490079) (lf 113809185431687) (lf 113809185431687)) (node (lf 11745419407) (lf 6862972507520915324956) (lf 11745419407) (lf 11745419407)) (node (lf 1053955576194228362) (lf 1117005970976735308) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140203773452495)) (node (node (lf 47832447000599) (lf 3211631) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 927853684028178462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076798002144061571222) (lf 113039213253971785714155574)) (node (node (lf 34636831121423) (lf 927827294809194512) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 1135020367472984110) (lf 68723839311901) (lf 68723839311901)) (lf 17114587295) (lf 139105067180221))) (node (node (node (lf 1006739467) (lf 141303956250817) (lf 1006739467) (lf 1006739467)) (node (lf 1351817) (lf 963856087935844376) (lf 1351817) (lf 1351817)) (node (lf 96718788228421268288241696) (lf 8855355995265201438784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68726792478797)) (node (node (lf 7600842271574514024582) (lf 3244349) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460909) (lf 7527136358968959959068) (lf 12953460909) (lf 12953460909)) (node (lf 1071978770998050958) (lf 1080987069696573536) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141303419363565)) (node (node (lf 963857191810515078) (lf 3252619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642841255) (lf 9372062969021915398174) (lf 105015642841255) (lf 105015642841255)) (lf 12691900407449987383320) (lf 135805189939383)) (node (node (lf 105014031999119) (lf 7084324422609508073488) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399599773) (lf 927843789899776052) (lf 103916399599773) (lf 103916399599773)) (lf 1153045214564909216) (lf 70927023792239))) (node (node (node (lf 80999653353768227677749252) (lf 3293443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128655344124076) (lf 1008908577555300376) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545776) (lf 9372026958916594040896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104396091597)) (node (node (lf 792721505079378060) (lf 3211591) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 133602945179827) (lf 9298239962830412316700) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761491) (lf 9372026976508780085344) (lf 1761491) (lf 1761491)) (lf 16846332147)) (node (node (lf 10671579275) (lf 3309953) (lf 10671579275) (lf 10671579275)) (node (lf 8120639513) (lf 8265006130714777223212) (lf 8120639513) (lf 8120639513)) (lf 1827027) (lf 141303956299993)) (node (node (lf 35736342749201) (lf 8264952072126085890064) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356244535) (lf 9150548929844295155764) (lf 35738356244535) (lf 35738356244535)) (lf 1925351) (lf 140204578824383))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 9371765723749927010320) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356211743) (lf 9372062981116543303732) (lf 35738356211743) (lf 35738356211743)) (lf 7852630117)) (node (node (lf 81000834017453136398098436) (lf 3178765) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59927477723149) (lf 113263120023576) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679561) (lf 7896125307828606435400) (lf 1679561) (lf 1679561)) (lf 139104127393965)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 927837191353516062) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443449555) (lf 9372063014101892137072) (lf 16443449555) (lf 16443449555)) (lf 16846315699)) (node (node (lf 1286173) (lf 85764256006168) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 927851485944414252) (lf 16711622837) (lf 16711622837)) (lf 2056403) (lf 141303956283577))) (node (node (node (lf 1409392645) (lf 70927023611969) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649808) (lf 8265060158517142978576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96114251527134608856891438) (lf 1080977172481310774) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16040911015)) (node (node (lf 25840603766799) (lf 3293461) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884109) (lf 1144037459110920216) (lf 130304812884109) (lf 130304812884109)) (node (lf 729161) (lf 8855446071655795523656) (lf 729161) (lf 729161)) (lf 132507192090831)) (node (node (lf 10182836931263069331474) (lf 3228003) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103915996995749) (lf 8855274911780210950174) (lf 103915996995749) (lf 103915996995749)) (lf 65426915254295) (lf 9298276040563618513076)) (node (node (lf 103914386137229) (lf 711647907975200784) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325083) (lf 927847088032055342) (lf 12819325083) (lf 12819325083)) (lf 16980353181) (lf 9372081034555501134010))) (node (node (node (lf 10134610055) (lf 141304358969537) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 9298167898639304491024) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751548574) (lf 1080977172749746234) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040960235)) (node (node (lf 113810124955787) (lf 3293473) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 6715425576528734748700) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611405) (lf 9150593979034708475980) (lf 15906611405) (lf 15906611405)) (lf 9372026984762366017710)) (node (node (lf 84023517546408279848181778) (lf 3342703) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772796951) (lf 1080977170870698014) (lf 31339772796951) (lf 31339772796951)) (lf 66526963769431) (lf 140204444672231)) (node (node (lf 88521357615247) (lf 6641539514444890226704) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919687708) (lf 9371954891426951331886) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 8657838113) (lf 141304224522429))) (node (node (node (lf 10403045515) (lf 9482770506746634698944) (lf 10403045515) (lf 10403045515)) (node (lf 1515657) (lf 963857187447488536) (lf 1515657) (lf 1515657)) (node (lf 141300197744829) (lf 1080977173152399424) (lf 141300197744829) (lf 141300197744829)) (lf 68726792429645)) (node (node (lf 2214731789) (lf 3211583) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 927851484870672412) (lf 16174686353) (lf 16174686353)) (node (lf 6510190609) (lf 1135039061318140016) (lf 6510190609) (lf 6510190609)) (lf 141303419347121)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968418967) (lf 9297942734051098345516) (lf 135801968418967) (lf 135801968418967)) (lf 136904298930391) (lf 9372063017957162926262)) (node (node (lf 8191075032088930599054) (lf 6715398548333900709904) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 9298023803242437673012) (lf 106115557073053) (lf 106115557073053)) (lf 827427) (lf 115457138711704186634747966)))) (node (node (node (node (lf 286727) (lf 9445881518900173848766) (lf 286727) (lf 286727)) (node (lf 87046201075363972919820304) (lf 927847086018789392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956063) (lf 9150449851752004452406) (lf 69823350956063) (lf 69823350956063)) (lf 16443613413)) (node (node (lf 112710479126669) (lf 3293453) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906250925) (lf 1080976068271767576) (lf 15906250925) (lf 15906250925)) (node (lf 1646725) (lf 9298077857433082495048) (lf 1646725) (lf 1646725)) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 3293521) (lf 10403111059) (lf 10403111059)) (node (lf 1089971177462849682) (lf 927840489888448542) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16443482329) (lf 1212436) (lf 16443482329) (lf 16443482329)) (lf 13724936103172250681444)) (node (node (lf 33537319477261) (lf 864785690750451747) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399027) (lf 9371864818334892130348) (lf 34638710399027) (lf 34638710399027)) (lf 2056347) (lf 9445854497302812360888))) (node (node (node (lf 10000375941) (lf 70926889525313) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079184) (lf 9371864802941729341456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96114251522628260181950494) (lf 9298167919530025418806) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16175145191)) (node (node (lf 9961448974183116652550) (lf 3227927) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142328850567662002214) (lf 6420178592157042720796) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 127557845983368) (lf 9298239987019668127816) (lf 127557845983368) (lf 127557845983368)) (lf 132507192058031)) (node (node (lf 10537312403) (lf 3178861) (lf 10537312403) (lf 10537312403)) (node (lf 134702322573477) (lf 9298023791147809767454) (lf 134702322573477) (lf 134702322573477)) (lf 119311441748119) (lf 69827109511223)) (node (node (lf 8117414157133615939732) (lf 1008885487810838544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 927851486078631982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17114603743) (lf 70926889558077))) (node (node (node (lf 9731907719) (lf 141304224751857) (lf 9731907719) (lf 9731907719)) (node (lf 1368229) (lf 9372026932528314974224) (lf 1368229) (lf 1368229)) (node (lf 1581121) (lf 9372062984415078187066) (lf 1581121) (lf 1581121)) (lf 16846282987)) (node (node (lf 113811198697607) (lf 3195187) (lf 113811198697607) (lf 113811198697607)) (node (lf 4362477615) (lf 9150395794262824747036) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 9372062994310682837068) (lf 131405532717199) (lf 131405532717199)) (lf 9372022478413690945710)) (node (node (lf 100615985488019) (lf 3228021) (lf 100615985488019) (lf 100615985488019)) (node (lf 65425170161687) (lf 9150593953745941037086) (lf 65425170161687) (lf 65425170161687)) (lf 66526963769369) (lf 136905775440055)) (node (node (lf 122606352326807) (lf 7526983229984559317008) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 9298276001523035996206) (lf 106115557187765) (lf 106115557187765)) (lf 141302345474265) (lf 9445872513900345131228))) (node (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 12550791341) (lf 1135001672419213336) (lf 12550791341) (lf 12550791341)) (node (lf 141300197744801) (lf 8265105220901695832128) (lf 141300197744801) (lf 141300197744801)) (lf 110016382146554406048989228)) (node (node (lf 88520417992841) (lf 3350935) (lf 88520417992841) (lf 88520417992841)) (node (lf 92484965266054652776169490) (lf 1080977170736480284) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7583899665) (lf 1144052857642664060) (lf 7583899665) (lf 7583899665)) (lf 1153054011731804336)) (node (node (lf 48930482233365) (lf 3383707) (lf 48930482233365) (lf 48930482233365)) (node (lf 135801968320663) (lf 7084369473998944649260) (lf 135801968320663) (lf 135801968320663)) (lf 16711885001) (lf 66528440393817)) (node (node (lf 8191210140077751713934) (lf 927837190413991952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905906333) (lf 8855355988668131672116) (lf 139100905906333) (lf 139100905906333)) (lf 942187) (lf 141304358953199)))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 9298023783451228373008) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576082975) (lf 8265042165009354391606) (lf 34638576082975) (lf 34638576082975)) (lf 1876133)) (node (node (lf 6346382602072256233604) (lf 3244303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15906349229) (lf 136353267253272) (lf 15906349229) (lf 15906349229)) (node (lf 1876101) (lf 1080977173689270344) (lf 1876101) (lf 1876101)) (lf 69826572574767)) (node (node (lf 14161436819) (lf 3227993) (lf 14161436819) (lf 14161436819)) (node (lf 31339638579221) (lf 9371756724247253647390) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449493) (lf 1540156) (lf 16443449493) (lf 16443449493)) (lf 13724936101522781798452)) (node (node (lf 88521223397517) (lf 1080976068271767587) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107379) (lf 9298239971626505338924) (lf 12685107379) (lf 12685107379)) (lf 15101305037) (lf 9445854496202495295672))) (node (node (node (lf 1220741) (lf 70926620958785) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 1117005966950203408) (lf 12148121765) (lf 12148121765)) (node (lf 140200686117039) (lf 9372062982216054931510) (lf 140200686117039) (lf 140200686117039)) (lf 16712016101)) (node (node (lf 113809185431691) (lf 3424537) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458762415) (lf 7084324429206577840156) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772278987) (lf 963883583645859916) (lf 15772278987) (lf 15772278987)) (lf 140203773485263)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 8855337962174994251806) (lf 134702859460757) (lf 134702859460757)) (lf 135804653068439) (lf 113039213253971786519593014)) (node (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 8855355985369596788782) (lf 35738221977645) (lf 35738221977645)) (lf 14967038111) (lf 141304224768237))) (node (node (node (lf 13490069641) (lf 141304224686273) (lf 13490069641) (lf 13490069641)) (node (lf 1908903) (lf 810733698323546136) (lf 1908903) (lf 1908903)) (node (lf 70922862567457) (lf 9298059838636526469184) (lf 70922862567457) (lf 70922862567457)) (lf 1925323)) (node (node (lf 7600842263877932630150) (lf 3326259) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953460911) (lf 7379535384781250838556) (lf 12953460911) (lf 12953460911)) (node (lf 130855776895118) (lf 1117010369157464150) (lf 130855776895118) (lf 130855776895118)) (lf 8657969263)) (node (node (lf 118209782210711) (lf 3162487) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 9298239963929923944478) (lf 105015777091735) (lf 105015777091735)) (lf 12691900407449987498008) (lf 140204310323415)) (node (node (lf 87421577519247) (lf 9297870661063897497616) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 9150404814656219037748) (lf 103916399665325) (lf 103916399665325)) (lf 1153045214564942040) (lf 9335178535360133824700))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772115119) (lf 1116991671687872536) (lf 15772115119) (lf 15772115119)) (node (lf 141300197695649) (lf 9371954901322555981888) (lf 141300197695649) (lf 141300197695649)) (lf 132507057873069)) (node (node (lf 6493974569610265067656) (lf 3522881) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92487031319406406267060242) (lf 9150548916650155622428) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1513271052548505616) (lf 9298239994716249522262) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7852679219)) (node (node (lf 10537361547) (lf 3211649) (lf 10537361547) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810635) (lf 141303956300021)) (node (node (lf 53328528793629) (lf 9297942718657935556624) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401632412) (lf 1117005969366122548) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1892581) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 8265042144118633463824) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672815) (lf 8855355989767643299894) (lf 69823216672815) (lf 69823216672815)) (lf 974951)) (node (node (lf 7527046286980775231620) (lf 3178773) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1080981565829988376) (lf 130304007577741) (lf 130304007577741)) (node (lf 179227241021446) (lf 8265105225299742343240) (lf 179227241021446) (lf 179227241021446)) (lf 13503584177088541573166)) (node (node (lf 15944596496389) (lf 3318163) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299797) (lf 8264961087021922041886) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269854691476) (lf 1949806) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 139104933028021)) (node (node (lf 88521223348365) (lf 1080981565829988387) (lf 88521223348365) (lf 88521223348365)) (node (lf 16845873339) (lf 9150395804158429397038) (lf 16845873339) (lf 16845873339)) (lf 2072797) (lf 16980598971))) (node (node (node (lf 122887) (lf 116061638510494949099438144) (lf 122887) (lf 122887)) (node (lf 1026919682631049348) (lf 8855401004873196158992) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551866543) (lf 9298059835337991585850) (lf 140200551866543) (lf 140200551866543)) (lf 16712016073)) (node (node (lf 96217938927759) (lf 3178785) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452263) (lf 7084333436405832597532) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1144027568741007436) (lf 1679437) (lf 1679437)) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 3244399) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 8855355976573503766558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108004270019068054) (lf 113039213249465437307715638)) (node (node (lf 34636696870927) (lf 8264843985735028801552) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810925) (lf 1144027566727741486) (lf 68723570810925) (lf 68723570810925)) (lf 9371954918370892693662) (lf 141304224719085))) (node (node (node (lf 9597722763) (lf 141303419248833) (lf 9597722763) (lf 9597722763)) (node (lf 1908901) (lf 1134992876326060056) (lf 1908901) (lf 1908901)) (node (lf 96718788228421268288176160) (lf 9150503900445091135552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 68726792478765)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 927847086824095772) (lf 11879686289) (lf 11879686289)) (node (lf 6510190665) (lf 1117015866715603040) (lf 6510190665) (lf 6510190665)) (lf 132507192107185)) (node (node (lf 963870386419851410) (lf 3277175) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841239) (lf 9372080983420424912926) (lf 105015642841239) (lf 105015642841239)) (lf 15101272279) (lf 9372063017957968363734)) (node (node (lf 122606218043535) (lf 7527046280379342618640) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 8264979113515059462196) (lf 139100906021037) (lf 139100906021037)) (lf 1153045214430691488) (lf 70927023792191))) (node (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128654538801290) (lf 113262583087128) (lf 128654538801290) (lf 128654538801290)) (node (lf 9445602264933595545760) (lf 9298276011418640646208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104396091565)) (node (node (lf 792721505079378056) (lf 3227975) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 102816485367955) (lf 9372026939125384740892) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 9298276029010826690656) (lf 1728659) (lf 1728659)) (lf 16443662515)) (node (node (lf 12550660251) (lf 3342721) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 8855301941074556616748) (lf 12416639157) (lf 12416639157)) (lf 1827019) (lf 141303956299961)) (node (node (lf 18143888220177) (lf 9297969740255699828752) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356244527) (lf 8855446060660679245876) (lf 35738356244527) (lf 35738356244527)) (lf 1990887) (lf 140204310388959))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106302) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 927843787483856912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956087) (lf 9372080995515052818484) (lf 69823350956087) (lf 69823350956087)) (lf 15906709733)) (node (node (lf 95117487743109) (lf 3195149) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 1008916274136809496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15369609417) (lf 8265060189303468556360) (lf 15369609417) (lf 15369609417)) (lf 9298240007368016167116)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (node (lf 133602945163411) (lf 9297942726354516951070) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007251) (lf 9372081028500401651824) (lf 2007251) (lf 2007251)) (lf 16309182643)) (node (node (lf 15944730714125) (lf 13824712728) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 9298059827641410191404) (lf 16711688377) (lf 16711688377)) (lf 1728667) (lf 141303956185305))) (node (node (node (lf 9463472261) (lf 70926889590897) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821505680) (lf 8855355968876922372112) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251527134608856891422) (lf 9150548930943806783542) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 16577781927)) (node (node (lf 25840603750411) (lf 3326229) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 1135039055815114776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 598025) (lf 9150593976835685220424) (lf 598025) (lf 598025)) (lf 132507192090799)) (node (node (lf 10182836929063844724740) (lf 3260771) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 927847086958313502) (lf 103915996995733) (lf 103915996995733)) (lf 7986733143) (lf 2023543)) (node (node (lf 121508719730829) (lf 783705503086870544) (lf 121508719730829) (lf 121508719730829)) (node (lf 16845889723) (lf 8265006131814288850990) (lf 16845889723) (lf 16845889723)) (lf 8523604055) (lf 2072701))) (node (node (node (lf 11208351879) (lf 141304358904033) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 9371954874934276915216) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588751483038) (lf 9150593969139103825978) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16846266603)) (node (node (lf 113811198697611) (lf 3457325) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 9298239989218691383372) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462)) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 1135020366399242270) (lf 34638307680279) (lf 34638307680279)) (lf 53332287348761) (lf 140204444672215)) (node (node (lf 105014166282395) (lf 6715326490739862650896) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919622172) (lf 9150666020136072118318) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 141302345490649) (lf 139104664527069))) (node (node (node (lf 1171595) (lf 9482770504547611443392) (lf 1171595) (lf 1171595)) (node (lf 1908921) (lf 1008893184392282136) (lf 1908921) (lf 1908921)) (node (lf 106115691389089) (lf 1117005970171428928) (lf 106115691389089) (lf 106115691389089)) (lf 59930162339885)) (node (node (lf 79724190736521) (lf 3244351) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827497320592) (lf 7896107269240841109532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7583932433) (lf 1144046260572897392) (lf 7583932433) (lf 7583932433)) (lf 1153054011731837160)) (node (node (lf 48929945346069) (lf 3187075) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 7084360466799689891884) (lf 105015642742935) (lf 105015642742935)) (lf 136903762043081) (lf 9372058511608756486326)) (node (node (lf 8191210140627843104918) (lf 6862972500923845558288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 927851486481285172) (lf 139101174472877) (lf 139101174472877)) (lf 876647) (lf 141304358985975)))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 8265006115321614434320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148527) (lf 9298023804341949300790) (lf 34638576148527) (lf 34638576148527)) (lf 1941733)) (node (node (lf 112711552868493) (lf 3326221) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 117661569302552) (lf 11611185293) (lf 11611185293)) (node (lf 1876173) (lf 9371864833728054919240) (lf 1876173) (lf 1876173)) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376486105234) (lf 7896017198347805163550) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14832836757) (lf 1228822) (lf 14832836757) (lf 14832836757)) (lf 112434676557187077582389300)) (node (node (lf 33537050976269) (lf 113262180384803) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559987) (lf 1008919577772163116) (lf 105016045559987) (lf 105016045559987)) (lf 9224371956932425629850) (lf 9445854497302812229816))) (node (node (node (lf 11074117765) (lf 70926889394241) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453062800) (lf 963883579619328016) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691405487) (lf 9371954895824997842998) (lf 106115691405487) (lf 106115691405487)) (lf 16712016103)) (node (node (lf 9961448981879765196810) (lf 3277079) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12819243183) (lf 7084261378811794538524) (lf 12819243183) (lf 12819243183)) (node (lf 13893214411) (lf 9372026963314640552008) (lf 13893214411) (lf 13893214411)) (lf 140203907735759)) (node (node (lf 12147925139) (lf 3195245) (lf 12147925139) (lf 12147925139)) (node (lf 134702322573461) (lf 7527172388865490616350) (lf 134702322573461) (lf 134702322573461)) (lf 135804653084887) (lf 66528440148023)) (node (node (lf 8117414157133615939724) (lf 1080943082922508304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 8265042160611307880494) (lf 1548349) (lf 1548349)) (lf 15101321375) (lf 70926889492541))) (node (node (node (lf 13490004103) (lf 141304224751841) (lf 13490004103) (lf 13490004103)) (node (lf 1450151) (lf 9298275985030361579536) (lf 1450151) (lf 1450151)) (node (lf 35738356260897) (lf 7527172407557188288576) (lf 35738356260897) (lf 35738356260897)) (lf 16040943819)) (node (node (lf 113811198828687) (lf 3227955) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477613) (lf 9297969746852769595420) (lf 4362477613) (lf 4362477613)) (node (lf 131406606491791) (lf 9372081008709192351820) (lf 131406606491791) (lf 131406606491791)) (lf 1974385)) (node (node (lf 118208171532435) (lf 3277173) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091763) (lf 9298167906335885885470) (lf 105015777091763) (lf 105015777091763)) (lf 66526426767385) (lf 136905775308983)) (node (node (lf 105014166282383) (lf 927828394320838672) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 9372062977818008420398) (lf 106115557187757) (lf 106115557187757)) (lf 123709890961569) (lf 9445872513900345131196))) (node (node (node (lf 1155085) (lf 3195139) (lf 1155085) (lf 1155085)) (node (lf 15772016813) (lf 1008901980485435416) (lf 15772016813) (lf 15772016813)) (node (lf 106115557171361) (lf 8855446067257749012544) (lf 106115557171361) (lf 106115557171361)) (lf 110016824868412175078228012)) (node (node (lf 97317584773263) (lf 3440961) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319406406334308386) (lf 1117005967755509788) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7584096273) (lf 8855446079352376918102) (lf 7584096273) (lf 7584096273)) (lf 1153054011597586608)) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7010591510958326464662) (lf 7084387488397454164012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136904298930377) (lf 70926621139033)) (node (node (lf 1318945) (lf 8264925050528321617936) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 9298077846437966217268) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 876579) (lf 141304358953183)))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 9371810759746200797200) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705583) (lf 9298059833138968330294) (lf 69823216705583) (lf 69823216705583)) (lf 1892455)) (node (node (lf 7526974222789667537028) (lf 3260687) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 138552290541592) (lf 15906218125) (lf 15906218125)) (node (lf 125358017413252) (lf 1117005970708299848) (lf 125358017413252) (lf 125358017413252)) (lf 13503584177088541573222)) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 7527091324072197799966) (lf 33538661834773) (lf 33538661834773)) (node (lf 2007261) (lf 1556542) (lf 2007261) (lf 2007261)) (lf 13724936103172250566708)) (node (node (lf 103914654638235) (lf 117661569302563) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399648923) (lf 9298276000423524368428) (lf 103916399648923) (lf 103916399648923)) (lf 16980386013) (lf 8523849851))) (node (node (node (lf 1351813) (lf 70926084087873) (lf 1351813) (lf 1351813)) (node (lf 11611185285) (lf 1135020365459718160) (lf 11611185285) (lf 11611185285)) (node (lf 140200686117023) (lf 9372080996614564446262) (lf 140200686117023) (lf 140200686117023)) (lf 15638241481)) (node (node (lf 87420906365063) (lf 3473693) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221903) (lf 7527046286976412385308) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893197963) (lf 1008919579919646796) (lf 13893197963) (lf 13893197963)) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 3342701) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 9150485867354883948574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568621101266) (lf 113039213253971786519461942)) (node (node (lf 18144022421519) (lf 7084252365015470014480) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221912093) (lf 1008919577906380846) (lf 35738221912093) (lf 35738221912093)) (lf 17114587343) (lf 141304224768189))) (node (node (node (lf 900799099506311300) (lf 141304224555201) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450149) (lf 864776894657298456) (lf 1450149) (lf 1450149)) (node (lf 96716463925156082222497824) (lf 927853686309879872) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1941613)) (node (node (lf 7600842271574581174410) (lf 3178813) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 8264979100320919928860) (lf 11879702673) (lf 11879702673)) (node (lf 1071978770998050958) (lf 1135024767666978902) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8657969261)) (node (node (lf 118209782145159) (lf 3211639) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 9372026940224896368670) (lf 135802505339063) (lf 135802505339063)) (lf 12691900403601495359512) (lf 140204310323383)) (node (node (lf 105014032031895) (lf 9371657637358869921808) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665309) (lf 9297978767246163886132) (lf 103916399665309) (lf 103916399665309)) (lf 1013431976714764448) (lf 9445872510601273245884))) (node (node (node (lf 42334217707533) (lf 3260675) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772115083) (lf 1008906378532012056) (lf 15772115083) (lf 15772115083)) (node (lf 141300197630113) (lf 9150666030031676768320) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091621)) (node (node (lf 720655664502898824) (lf 3547567) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619602099) (lf 8855446047466539712540) (lf 102816619602099) (lf 102816619602099)) (node (lf 1513271053890715664) (lf 9150666047623862812768) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 7986896947)) (node (node (lf 12550643867) (lf 3244417) (lf 12550643867) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 927847087897837612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056413) (lf 136905775554793)) (node (node (lf 18144022437905) (lf 9371729694952907980816) (lf 18144022437905) (lf 18144022437905)) (node (lf 9298023808193998979228) (lf 1135020367875637300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1925349) (lf 140204578889967)))) (node (node (node (node (lf 1204363) (lf 70927023808577) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 8855337954478412857360) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216672799) (lf 9298077847537477845046) (lf 69823216672799) (lf 69823216672799)) (lf 16040927463)) (node (node (lf 7527046286980976582788) (lf 3195157) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 1117010363385823256) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468229559387750406) (lf 8855401035659521736776) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 13503584177088541540398)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447603) (lf 8855256897381701435422) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1998964) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 103914654638229) (lf 1117010363385823267) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325107) (lf 8264961095818015064110) (lf 12819325107) (lf 12819325107)) (lf 1810589) (lf 17114816755))) (node (node (node (lf 188423) (lf 116061638501487749844697152) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 9150548910053085855760) (lf 1368103) (lf 1368103)) (node (lf 140200551866527) (lf 8265060181606887161914) (lf 140200551866527) (lf 140200551866527)) (lf 9150666052579048063176)) (node (node (lf 113810124972175) (lf 3211553) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819226767) (lf 7527055294175667142684) (lf 12819226767) (lf 12819226767)) (node (lf 7315496973) (lf 8265105227498765598796) (lf 7315496973) (lf 7315496973)) (lf 131407143362735)) (node (node (lf 47832446984199) (lf 3260783) (lf 47832446984199) (lf 47832446984199)) (node (lf 9002857884217955877012) (lf 9371864810638310735902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568621101206) (lf 140204444672243)) (node (node (lf 34636696838159) (lf 9297861653864642740240) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570745373) (lf 8855446057362144362542) (lf 68723570745373) (lf 68723570745373)) (lf 1843297) (lf 141304224719037))) (node (node (node (lf 10403029131) (lf 9482770506747171700960) (lf 10403029131) (lf 10403029131)) (node (lf 1515697) (lf 783713199668314136) (lf 1515697) (lf 1515697)) (node (lf 96718788228421268019740704) (lf 9298077853035035983936) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68727060930661)) (node (node (lf 18143082831885) (lf 3309885) (lf 18143082831885) (lf 18143082831885)) (node (lf 16174686381) (lf 8265006121918684200988) (lf 16174686381) (lf 16174686381)) (node (lf 7583932489) (lf 1135030265225117792) (lf 7583932489) (lf 7583932489)) (lf 141303419363561)) (node (node (lf 963870385950048390) (lf 3309943) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322675) (lf 7084333445201925619756) (lf 135802505322675) (lf 135802505322675)) (lf 14564384969) (lf 9372063017957968363702)) (node (node (lf 122608365592727) (lf 927836090902347792) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100906021021) (lf 9297996781644673400884) (lf 139100906021021) (lf 139100906021021)) (lf 843877) (lf 70927023726655))) (node (node (node (lf 81000834017446539126980612) (lf 3326211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128655344107658) (lf 1008911876090232856) (lf 128655344107658) (lf 128655344107658)) (node (lf 9445602264933595480224) (lf 9372062987713613070400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057627309)) (node (node (lf 792721505079361672) (lf 3260743) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 133603213615283) (lf 7084324430306089467934) (lf 133603213615283) (lf 133603213615283)) (node (lf 16309215443) (lf 9372063005305799114848) (lf 16309215443) (lf 16309215443)) (lf 16846348531)) (node (node (lf 12550627475) (lf 918813493921341456) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (lf 2056415) (lf 136905775456473)) (node (node (lf 53328528777241) (lf 927841588460568592) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244511) (lf 9150666023434607001652) (lf 35738356244511) (lf 35738356244511)) (lf 1990891) (lf 140204310388927))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a743c4c31a1122b60df8d0a90eb22b4104887511813a163618d1c9bdf37bc4654e83926221d44a6870c9d03232c43689490e2539fe2a58aa09cfb16b472b4e6f8e7e1d4c615410b82160cbc7374e7b92d224ea45cc5c31535067e239819f0451220e44188b8833306646844e7982d229da6e6c343069a0d2c3c7cd171b9a344a3c5c78b04ce1e3a73bc385067209743ca4e6b87261eec7354e7581a6342a739c10b1a251bae2d084cb0b121f32373c6eb04c61b9a3b3c86d11951c0e3818766838f071c68848cf92b6233a0d2c1a51a1139c644b894111d1386e70d8954926721e44994e6f873e0c3a736cdcf12ad398e3d986050dea398a735c6ff0c8e1e9272ec19f1a2134a66948e5d05e1192e00380050dea0c64178429787160184325829704fd39a6154827c864f042c38183270619399e37c87750ebd39963d98e6386321c52730c1bf1a2d397e0db81409cbb23444a089269c2b0c4c389429385263452454ce151151396e4b388a89cb303a46854e578b2a175272ac6f30eda1cca729cd1d0582345a728c6411abd36963798da49c8b06140cf8081050a3452033c28300ce39123e1c6d30c861a5a14ac64b0f860a5434446738cfe19cc13e4e4f800a000406cc421083a052a06bc0d700360362726c935111b24744464e4b8372050a432c7c308e62192724c85510ba32a2723c2c305060a14684805d1c8b194413e4e43894a17042794e41855219443634e3f86be0e7c2254dff800a000c00081431bfe02ca71ec6510d8538ee2e086d709e1246630d86430da61a6a43ec87d123122c6458891d12bd38e64328d2290cf219c6914ded9bda23f26f0c05d01d2067404b44c98c36132468d8de11b12127271bc96711f1242e4a0890a9c6b0b0c6854e3386860bd2718c2c301a938be456895b11cd38b66bd88ae8ef31de468c4ddb87160b0c6ed4e2b920a22464b388909c53018401048718eda1bcc2ab8911122621b4438895512961ccc713c5df0e2538962ab8e2391f2259c48847f58fea345a710c60f1a35387e29085c30eda156270ec9010be621f44944e1b90da38664a4870c9c2f34541938d129c2b21b448885529c171bfc3808e0a9c27130c03184ba9c2318ec2564e0f912a38364ad88fc9c1714642c74e09913224744a14e07852e0a4c68d8d150c0a1ecc702c3190e1d380e3d387109c031c0c6894dc78216371a6f0c6d31bc137666ec8d088ecf0d7c3b34de98de21bd46f44dff912a37f64ad88ac916722044594de99bd2347a6fdc7671a4136ae00380051b5537e6454886d1222155a6fbc9490e2911261ab8467089137d607982df012937ce6ed8d089be3182c30a826a9bdf259c4a44ded92b624f2553cd151a3a346c369846d1a461f4c37587af154d357603082931ab937ae4698dcb028d36ae37a8daa9bd3184c3004de78f4e1eac1f984651a453796689810b064e0e3c1874dc38c46370a28dc66b0c0a146a6f1c39f1bb5378625e84f49bbf17fc1404ddd8a4a144e2898d189bb7018432882809bb301841404dd78de618146eac871124617ca6e9c617093937464558dcf92d223326e6c10b064e0e3c1844dcb90fa22c2098c1311a1937263258d5e9b8f1c0c1884dc590fa22626e1c7ff0d99370602d8dbf852e34226dec319062e351e6a38d1e9b77059c0934db985561a8269ac167020634d26dbc38d05dd36d60b381030a46051a6d9c5210e7936c600e8343069a36be18687031a4136b61a6814a9b570c641794da985ba03e26d3c9691125146e28d8d1e9b4b1db439c4da3894a12726bac01b1ae9368601c80ac9b2b3654687412b8b821dbc2a84125825600140924d9f820605940924d9d87160a026cdc46d1a211dee3bd8d2089ab13542be84d89b33191436d86889b2f06d40554d95808a342a6c9c189042121fe440887e9b231b5434b4d8f91f2259c4424d8d893a13c46c4cd8911f1362e17280f89b13259c4824d879b0e362466e883318c53626418883718cd361e6718cdb106a31926c2c3091a25360e17282e1177220dc5d24d779aee34726c0c8f9093935fe39e8d7d92ba35ee4a088fe9af3112468b4d778c8a1b6c36440498092343a6bac64b04f9174e2e98d109ae70b5c6b94d719ae213b42778c929ae7013405c80f89ae328c42748a189adf1e242e9847510cd35b6432856f10c135ae4b488fa872b344c1ca8d149ad303840564d678036005426480989acb1324684432d86460cb41354d63804a004a6b0c4510f5a0f0a447c881111d357e03382bf073e0a026aec39104f1356e0c481229ab3344c08580209aaf194c32a858e9aab1c0c3004d538df218343004d518c02353e3258d1a8abb157468c4d4d852a345239dc009001e052a0a4c18d020e00940b28317024105160a2800b02911cde39b85e90e75352e3d3870d0e22181418e8d499a361f0c68a4d478a3634326a2c61d1a8700f424e4035806a34326a0c5110246059c68c4d3f8bbe179c3374d3d8bc617b43374d3b865e042c1864d3986ba043c0b14d378de6040408781091a263434118831b06920bc269ac523028534ce15482ab1a6309f4697c0671a1534b618c831d1a263434085802d004134ae24b80350a3934a611886f50be5349e1cd806b04fd34961c5838d1a260d940878310810b0a140c780818102000c04240b1837602be05780090161) (ReplayFast.packedGroup 6 0x352e6a58d2281cf342c0738d08839f345c68881cf1a150b2668b8d1d0592342a023c0471a1501060208d0a86eb0fe4393813506e90dbe09a83f905d20dba19bc2e9075e046419b433d82321c24174833c86770ba41d7870902320cea23bcd2308ee3442372cd230dca346a235cd1108d6345a238cd1508e2344215bcd1d056e342a077cd1101de342a15acd17056a3472157c2af1a2d03ce68880f31a1103ae68480eb1a150ac61588d0a826704cc686486390c6348a392c7251a3d36666918d1d1b32346a1fac3f51a290fce1f98d1487e30fc468a46898d12346a347c68f1a3519d633a8d1a8cfb19f468d46858d0a346a33fc67f1a3536a6050806f1b51022e0458d0885230a4468d428d851a346a14ccd1505323422144c2891a290a8668a82a11a350a6e68d829b1a290a2e1458d08853b346c14e8d08853f345414f8d08851f0a3c68442a39a120a8c68d42a5854a346a192cd13064a3452195cd1306563432197cd131a1a0cbc68f43299a2a347c1948d12865b347c1968d1285f70bec68943219a1a0c8468942ff85fe344a19cc2e90e120ebc19c433f85d204641d78709067d1c7e38f8d1e87b30f6468a4341875e0464384834087af0f5c68a43359a3e345419a8d0c87d70fac68a43319a1a0cc468a43339a2a0ccc68643e187c234521eac3d51a290be617c8d12825f04bc68642fd85fa344a180c3011a25074e68b81d31a21071e0e38d1688df34442378d1488cf34442338d16833b3444686819d1a1139666888e591a11084e1098d108343345468481a11a21397668a8e5d1a1905660ac8d0e82b7056c687416182c2343a3c8c5430e121c9c3c844ad8a8612b26a0cd411a3d34ae38485431a5518863108d208c4734743118d208c4f189c69046258c4a347237ccd1f0df234821b2c3651a4138067008d208fff348468b87ff1a3914ce6878d210a6634621b5cd0f1a2e0dac69047799a3e1de469043979a2a0e5c689431f9a2a0c7c68943519a1e0d44689435f9a42345c1af8d12871f3454689838f1a2d385e70b8d0c9ce739cc68643038606344a69ccd171a1e34e468946c78d8e34726b7cd111a4635bc68c46878d0e346a22ec45d1a351a2e3458d1a898f131c68444c5898a346a260c4c11a35024e0498d088d071a0c68d46818d02346a265c06f0cae132a044c0891a1135966b28d1a854f195c03783af054d203640886930e4e0fe440646298d261c9c31444d581421a4c26a404b826a02840254d279a4e34526a6cd4d1a350e7e689839f1a2d357e68b8d131abe342a1c8cd150722345a15fc2bf1a2d0a4e1498d089b7f36fc68d46518ca23472309c6131a3d144e2898d0c9a4b34846928d0e9def0dfc1164ee3802e19447714ef58206050476781229de7040c0dc81650281397e08181651cbd3bc630e852909413bbe30c87e10d313bb61ad834f04d53bae15480d181a2342a1a9c35306c609aa774c10506363b8476a81289dcf259c44e4ee586fa0d02771c2b304f93b8611881050dea0c6c17848819102229a3b1cd210ed21d8a76fcccd19fe137465943659a1e0d946894edd9c5a12820b1c1631a1d217e42f8d229d5f08c47574edb84621ecc76044db8ae615d426d4ed991aa128476bc88112053b563b3889c8ae315c468c4ed381ba02ba1d1cd130746345a734c0171cd13b460818123028e3b3e72d889c861b0c346894ecd8076040c0b28e61836e050a160c2a9058239840574ecb8c321f0a764c3531a253b1e081803f0a52392e0b28e4a9ccf399c69043f787ee34526d7c3431b5d034e6858143036a034a762c36706aa09aa761c6430da219a2760c6f5020a0c6c38a8def05e53afe009894912ce21aa3afc75f1a413af60b68a869d772f9c08f8a849c6334747188d0a9d730d2461a475d8eba348275bc6430da21ebc3354eb58ec63482759c61d09390c3e1878d129a87186c6a14eb182da154a757c6f70be510ee21d8d1682bf057c687442f885e345a3fcc35106c209aa348cd210ff2345a346c61b0d9e1a7a307c0310c1e125a152cd15054a3422161c6310c761b12033c2c300cd03ee07d826101ed06ce035817704fd06a60d985790351117634885f70d19116e00c801f0129092e22d824b08b9032606480c3004122b61a183471ce636ba022c04500ba0082184c35d06111d962fd85ff0eb91d863b085fd0ec911b626885830a6d03a60da819d0452089c23680e9115a345a6d7c347069a36bc689415d8b7616cc0ae4ead8aee15cc405862310113aae1c3884508f52ac637e8724955b3aac5568ac308122ac2556c40b081a2ab2755cae3157a108455744c38062025c11584c30b96163a754c17502ee0a02753c35f06153a960898177061d3a8e0ae8d0e9a0b3a84682882519ed3a8641a881f19f53a7e0da80d71a1628cc0528bb89d3b15a42ea415d82ba00740b0409d813a342274dc3c31d33232c4b388d69cbf00ec72f4e9785060f0215fc2bf1a153a560da81db0396342c688805b01be02aa749c3490e6910c62188d169d2300a4021805689070b842414d29822604542c74005800e001437a831b1a513a3e37e86009d1b24442a84e8b91022352744c2830cd937de4b4891288cb119468b47f58fea34724a6c95b1299226e440889a8dbf1b7c68e486d919621b46fb487990f2225a361c39d0736163a258c4b1095e)) (q (ReplayFast.packedGroup 6 0x1a4c05083f90595065668881951a1106660cc8d0c832f34540cb8d1087b70f6c68a41a39a22068c68441a79a2a069c684419b9a2a066c684485390a6348a3dbcd150f6e348a3dacd230f6a346a3e8c8110e120ebc3e847b99a3e1ee468d47c79a361f1c68f43df87be34523dfcd151a461efc68f47cb9a2a1f2c68d43ed87da34523e4cd151a361f2468f47bb9a2a1eec68d43dd87ba345204fc09f1a11026e04d8d08812b02546844099813234226b3cd1b1ace342208ac1151a2504b60968d0c8227044c689414f829e343a69bcd371a1d04460888d0e821b043468741099a1e0424686410f9a1e043c68943ef87de34520f4c1ef01420fe40f441e383de04d405083f903c506ae08c806f03de06aa0d4c11900de0ebc0f781a886c3343c1b08d12857b0af468e42bb8576342a1b3cd1706ce343a1b6cd2106da343a163cd1d058e342a162cd17058a34723bfcd190efe34823bbcd1f0eee3482013c0271a11010e0218d0e805300a468645698ad234622afc55f1a3112ae2558d18895312a468c4d539a36347c6a98d208e031c0469046ff8dfe3482382c7051a251c1e3838d128dfb347c37e8d12860f0c1c68946a98d52347236ccd1d0db2346a33dc67b1a351b9e40886570d261b9a377c8110cae1bba390c7211a3d19de33b8d1a8c13182468f460d9a3e183468d46798cf2346a303c6071a3518463088d1a812f025c68441a59a1a069468a408d811a3422696cd2d1a1102460488d08805b34340168d08810f021c684406180c23422018c0311a110176685805d1a11187e30f8d1c8d5b1ab468e46e19a3a1b8469146dd9a3a1b7468d42b38566347271ace351a391fd63fa8d228d4f1a9c68e46a58d4a3472351c6a31a390ae615c8d169b6336c46894117826a0ba408c81168dd3195c34986e88f9b204432b87090f991f3e40883af0e12195c3e746b98d72347235bc6b71a391ad635a8d1c8c9f193c68e46498c92346a323c6471a3519363268d1c8c8b34743228d1a87cb0f9468a43e787ce34521e7c3cf1a29120640881ef07f2120242dc85b1a450f8e1f18d14879b0f3468a4437886e345a23dc81107f20ebc23d4215842a344210ec21d1a2111a668b84691a45118668a84611a2d212e4258d22908b211469143d387a6345223cc1ef07f20ebc23c447d902207bc1fc83af08f911fe40883f9075e07bc23f43e987d23452110c2211a21118e68a8d1108c6345a111c2231a210f461e88d149093212469144759a4611d4688485d90ba348a42bc8571a4521464288d22886b10d468b422984523442116c22d1a2108ae1158d10845f08bc6884227844e344242ac8551a4521a64348d228fdb348c68e87ed1a411f1669187c51a291f0668d87c11a451b7e36f8d229087210c69145d39a46174c68c484d909a348a239cd231a2211cc68a46e39a461b8c68d47759a4634843ba8d1e8f7b348c68d87bd1a3d1e0e6918d190f06347a3c3cd230f0e34623f8cd171a461fc4690477b9a461dec68c46db9a46347436d8d1a9b37348c6cd8d1688cb348c2328d149a93352469144418882345a06dc0db1a15172e69185cb1a2114be690852f1a311fbe69187ef1a411fce69187f31a391ff668e87fd1a4114c668c85311a1d077e68b81df1a1d073668881cd1a1d077668781dd1a1514d668785351a41200e68e88031a2d200668b88011a41078668b81e11a15172668c85c91a21074668881d11a15171e69185c71a3114f609a87270a8614f23ebc8110e120ebc32b87d68fa7204432b83af0fa514762a181190e1214723eac657075e1c243ea421f843e344205ec0bd1a1502de05b8d0a817302e468542198432344207ac0a100de07bc07a40fd83de028407e40ff80de07bc07f40fb83de01bc05080fa81ef028403781ef01ed03e6050806f01f1362e050806f1b1535ce0378d7281e334440788d0881db34440768d0a811f023c68440b5816a342a6b6cd231ada3462222c4451a2d112e2258d16835f01bc1d781ef035d06c608c806f075e06c20d6c3af023207bc0d643ad87f20ebc17483ac8d771aec68e44d981421a4c26c46af8d5e3472355c6ab1a39133668e84cd1a15133e68e84cf1a151b063608d1c819f033c68546b38d66347235fc6bf1a39134e05084d289af028434984d68197032c68544d18d26134205fc0bf1a1502ee05d8d0a818b031468540c18182342a066c0cd1a15035606a8d0a86230c44689430b8616344a223c4471a2d35de6918d771a351b163628d1c8d931b2468e46cd8d9a3472365c6cb1a39035e06b8d0a9aeb35d468d456d8ada346238dc71b1a3d141e2838d1e8a1b347c2868d188a2f145c68f45038a063462285c50b1a31146628c8d0c8a131424686450f9a1a143c68c45159a1a347c28a8d188a0b347c2828d188e471c8c68f45119a3e144468c47618ec234823acc7591a411d6e3ad8d208e871d0c69047498e9234823a9c7531a410d6669083591a1d1d5e3ab8d208e9b1d3469043738e4e04d417483f906e53b267648d2082af055c68743718e4e0fe4174837086ef04d41fc872705d20dda17bc2f71a250c161828d12869f345c1a78d1286af34841ab8d1686ab345c1aa8d0e86bb345c687835d1a250d6e68b835b1a250d8e69083631a250da669083691a2d10e621c8d1682a3054468744338866345a430c8611a45) (q (ReplayFast.packedGroup 6 0x12c0654ea789b22dec00d84eb09ba13a44ed8b7516ee2df402682e5017612bc6c580fd011a08a42dc84d71d3b1a94359827c9d232db409d855f16f13a3e43780128d97004c6b5886e82a716d429c81528d931b2c2fd86c88cc32df45ba8b810cc2117226cce911d1e013426c801b002a03ec07e82e516fa3a542d78e9d013a3a967378b769d3b166404685d716ea15a426f8b729d2b2bfc0dd81f1156a2ddc2cc85ab0bb23422748ce8f1d222de46ca80b702722bfa747c4d913b607dc57f80e31d1d3a462ae85a909b205a40a98aff03e22ad473ec5990bad136626c8e7d1b2a3a445bc85a91cce3a442ae8b789d23136473e8d9502722bfc747c0cb16ed136610f8b77009a006c00a85ab01761364269864f095e2dd404e84bf1b16343273ec01b002a276c07080991cef2ddc2d58e6f895e134a733c4fb0a71348e2a38a6a9a43211c42c8b830e562dfa68fc56916e62ddc2d58d1f09a215d425785d916ea13844ed80bf018229ac57f8d1108422d7a68fc4d516ed347617280fc9a2f1abc5bb4d138df21d72688caff0b5607c46848ab516fa166442388590bae2e0c5bf855d15fe34445bc4d098b5629ac57f81f1156a16642eb81f70d9e34243fa8b831a26137c5b985630ade2de46888b7e9a271fd455a89db16ea023425784cb01f6020432280c111163884344844712821e9c6a4838b11ba0f1a684c5ab14d62bfc0f88ab50b32175c6848b7309be1fe45ba4d0994d62bfc2d585630ade34245bc8b7f1706344609c872b1a1f0dac7514d0d9c421a2a684c6cf03f22dec42086d308ba1fe625784d08e133bdc68846939dc634721a9cd2106a6344a1d7cd171dda344a08cc3af0e12046477244db9a261fe468740a18d26028426d42c185823472456cea51a250c2668b8d0f0612344a408c8ad1a1903a66888d231a1a03a468444839a42345c7538d1282bb057468741ef90220ebc0f7848285870b0c68e47658eca34821fcc81107f23ab268dcd0f1d2a345a307cd090c1e346a685cd0f1d223432558cd171d8a343a261cd231a22130c68440c98192342a022cd0f1a16011468447279a3e2ac4689454390223a7222dc45b1a11019e68e80671a1511b62a186930e4e11b2728c3af07f23aaa6e6cd131d1e347a6aacd131aaa348268acd1f1cce348a0cfcd111a4634340cf8d148dd734546e68d0c864f34346898d21064e3452339c6731a350a566918d15052a346a085cd131a1a345c0858d1e8caf345c6858e511a2501be03786570e12204437544b189623472735cd171a3634547358d209caf20442a18e7c9a5334a46894e498a86204472b4e479cde3482381cd211a2e1c0c68942979a120a5c68d46c38d863452722cd0d1c8a3442174c2e90a861c241d788111ced376e6848d1d1bb6342a6e0cdc11a3537766ee8d0c8893348468b84491a2138462a18e109c27384c6844dc79a1a344c6e38d2090cb348c68a8d1b10ca3442705cd211c163432553cd111a2e0ebc32b8693154d146e28d8d0c9c8339246914d599ab234326facd111bea3422264c4c91a1138f671e8d1c9bc334446868d091bc2342a714ce291a1138fe6858e471a39370e68b8d211b863472703ce411a3937ce68b8d211c7e344a6f1cd171a2634746f18d089bcf37cc68e4d5d9a2a34246ae8d169bcb345c6f38d149b9334546868de51a2d1e3e68a878f1a19346668b8d1b1a16372468948099c0e34222eec54303de20442ee4217842e344210dc21b1a21072e6888d170396343a0edcd0f1a2e076c685414d829a343a0e4cd111a1e072468545d9902207bc2ec45d58a8620442ea45db83de150c40885da83cf204439383f9101104d60f7813507f2079a2ebc54303de175a0f6c13507f202840f641e583de04d405081e483d707bc09a83f9014207aa2e8cd230ba234422e7cd190b9e34422e6cd190b9a348a112c2251a21211e4238d2290832104691480790221a4c1fc8727100d203e34983f90e4e203a405c8110d260fe4405480590221a4c3938804887f10fc68b41d59a1e075468541d79a2e075c68741d99a2e076468541c39a22070c68741c59a22071468547eb9a461fac68b47e79a421f9c69147e99a461fa468e47f79a3a1fdc69047fb9a3a1fec68b405f80be3422034c0691a1501960328d0a80c7018c68443999a2a0e6468943ab8756344a1d4c3a91a250e6e1cd8d148743345c1d08d12874f0e9c68b43a5874a345a1c9cd17072634521cec39d1a291ac63588d1c8d7b1af468e443d887a345a061c0c31a15031e0638d0a82ab055468747558eaa3482295cd190a5634823a8c7511a411d1e3a38d208a831c9c09a85408acb159468c45638ac63462296cd190a5a343a0a9c1531a1d14de2a187270a6d14ee3938543026a14ea29cc1350a8614e229fc543026a1c9c29f44438886345a3cac5430e1220443ca478d90221c9c384878c8f27204439385430f25213e4278d2290b32164691474b8e9634823a7c74f1a411d163a28d208f17150c384872710221e2a3a0c7411a411cfe39f8d208ad715ac68c456f8ade34622b0c5611a31159e2b38d189a77344c6868d3b1a3d1bee37d8d1e8e3b1c7468f47198e32347a3c4cd230f1234623c0cd190f0234823becd210efa348a191cd1f0646344a3c2cd1f0f0a348a019c0331a1900be0178d088ddb204434986ec8597) (ReplayFast.packedGroup 6 0x40934f0d8b7203140bd81e89cef16e425b8e769e1724bc4b489069e13118c0e782289e0f03944d64f0580aa03e2780c4651e013c0e2d585d69e030e442224eff8dfe1a446fd4efd866a0cc43ca4efb834a025a77cc02d1c513bde6df827c9aa318346a84eed815e02cc06e80e301c201646e0819d01293b96147826a9dc705f41d64ec59ca61b12755c5f91bf53a9e6cd84449d4b34bc0104e798b8639e274ec5930a393a5637c87751d693a464698127114b2474452487790ee004a73bc4d70189348e1c584449a4301740104d1f8202041c0af4d178342026a684c7ab198d2e0e152868e97030b9416c80d096ff353422e4b7d8c1a1a1a5bdcd4f1aa52de62d58b778b2617525bac23506712dce3bd87f10ec12dbe6cd8d7896db148c01f849a96cf18842564b5f8c8a191c4054aff839208b255ac10902bd29ae72e822e8a7f15ec29f492192ce24842f9496589f614724b1c7cd0c8924ae2fa85f71d09027e35d86b50c01026e04d8017013d232e0e48162916b24ac2f9477392ca22d2330c03f0941169e2bd8581022d07e64b488be83e3168426541c5817602d401041618062011207bc01500360252048c09114d603dc3308b7681ef03dc0e28b7881ef15240fc409181ee00c453580910a22142c0e2816116f615a42e985c90ad62dcc5bf876b16ee07c44ed84e109da2dd45be8e871aca1b9c35586af11961d745c086ff0f9907c610f8e5909a612bc4b1416194d6169c4ed81f116ea2ddc26e816116e5169e2728b7503e3169c5bb41c583e22dda07bcb7703e207145ba84bf1c4203dc330816113b613943b940f796ea2de4535809101ee2dcc24b84e109ba00644ed8b7b04362bfc09c815a838b07c45bc8a6b012203dc2d384af16f616542d584cb1c4212145b985490ba6124428885030ad62dfc3b584d309a2191431186010dfe163c03281c500422bfc09c810c919716ac2b58b7f10262e0c2688d1682c3198428986610a2229ac04880f703e22de40b08b67023e0c6c55a821315fe04e4427c10f02b5058633081f116ea213c5be8a6b012215a42b680f716f20c4c245848d1196135472c80b5017e00940108aff045204e40c28161021e26361a18ee891972dfc5bd8b79131a1aac35286af0c022e0c378872b103a1d846aa86db10c60d0c08282f10c0a1e9c436484f89c61dca3cbc10902b519865ba81f116f21e5c5be866109c62dec2d585970baa29ac427854b16fd1e5e0f88b790f2e16ac465479783e22de43cb88cb9a462dea3cbc59316f2175442c8b7f0a9629aa0f8c5b103e2276c3cb8b5f11962dd427384e500ea12fc5be8b7b156a38842cc85d510a61b6c34784b509a12d7e01881f10b62232c04c896d80ba25ae25b84d2919707e43cb85b103e2276c27584ed16f62df4724885916fe153c5354797919607c44ed84e50f2d07c60f8809114d5232e2ae8b7a8f2f2dd42d38a6a8ce71c6430041f194d619cc5bd879703e22dd426e8b7300aa38442af46738ce6087c2d880550ac612b4708848504c619842cb85d5108212345c188cb09a603e44b1c4b70139232e5ba8b7d018239645af84bf1a1a1a5432247e38392034400f815a8f2f2dec5be84e316ea13bc4ed81f114d51dce2b48b7a8df71ef4344467396e612942ae462b92ce248430d85f28b4f07c44ed84eb03f1136637d858e83ef134435541f183e213a40fc41f18b7e2df40fb81f101ba12bc2df84bd01ee15cc2d885b90b6e2de457f82291706151c09c8185011a056c0b0810f0996020408483430cf622145c08967102e232c4318ee10f050dee2ce851d0e3507fe6ca804706e907de0fb81f9890a2dca0fbcb7b012213a45bb8b7d095e3a9472c80bf016a030411485a3099619ca048c09113b607c60f8805516e607dc5bd81f909ba2bfc5ba8b77017e16e473741f78122276c0fb84d91cee2dba0fbcb770122276c0f8805516e603dc2d585931d2217642ae856b108e214c5bc8b7f17062e0469085a706f618ac3cb877312c625b44b58d1f0fc5024607b81fd03ee080c07180e5156a2bfc5bd805d0b3216bc74885d90ad22dcc27084ed16ea2df45bb8091108e033c0108b8316be04b40b281db029a10745b641f183fe07c45bd81f91a1107c60ff81f116ed3446084802d008907c65b785ab017e030457f8b5f03e22ad42cc85d91a22211c2108b829a132bfc05f8b7696df03dc5be84d90b2a3a445bb85ab017e03042ec8aff16be34240f88415156a2dbc04681770356144a748c16902da175c0848d818b5216bc0ad44d996fa2dd433084df0b2e2ddc5b985ab1b0107fe07d80fd05ca2df40ff8b7b1d2a16bc26c8b750cc2137c2cb8b731b03175c2b444d98b5e3a920ffc1ff09c62ad40468b7481ef13645bd8ea716e6013c6c0820303f207fc4ed8aff156a02dc07b80fd011a0b945ba84e316f9360675584d91d2236547628eab1d2236545bb8ea716e6013c26c8e9d095e360426985b904513a767558e911b2a2ddc26a84d916f6006c5ba84e31d3a2df26c0c0dd030a135401c84bd095e168c04684d3099635cc6c580810b6e191444286c512ce185c6c04ec596ee2dec4ed822d09ca03840e68b751d5b3a1c2694eab9d4e2dcc02784d916f61534256863d16fd3a467538b731d223a9c5b9804f09b2091c755822d009602ec5bb4eab848e3a9c5b98b77009e)))) (q (q (ReplayFast.packedGroup 6 0x147c2d8849909a223f42c48583096a12bc25b895b0a721804661893d1b2a2d9c25f891900aa021c15481db01a1410e2d584d10aea175281fc0dd01a118de31b86210c013c1e23686f90c1a40fc31d85111c22098412d8265009e014c02a86ed0a2e1dd43de8d470e4a141c24283371e0e16c426884b5203b35343474f079d5e1a3c15283eb07c23c1c2d585d709a208942c584b7203a0722783c22f0b8605b4783503f8c1a11b4288903f208616c426884b5095e2df43458d470f7a1f2436a85c1062e2ff46a9823516ce099419b5043890a183482187750f7a3abc34350439a8e40fc30686d50b82330c73f863d0e361c7c256868708ba2ff402a84b5062e290426882a500ea03942dc8af707ca08b273fd03b0b821b5473f8cf6a07b241427c4eaf896a1d942db84d08d3f13442c4880a88db1a7c288846d19eb18ec374892384c23842236c4a30c36148424c88fd12b624f4321900511f625a44918eaf08da1b4c2428cf4a06b0d0c39c4cf59982199467a87bf0e4636f45fc469f8c36128c30690351b2a1444290849911f223f44b3895b113a24f481e86cf0c76384413080530dda1ef46a78ea502020424821867f201a34cc3f0869ea087353c3478dbf1a9a0094820c317031e04a281ec51108da40fc81e446d8b6211b281fc5ab09a215d425a84af0baa3faa81ec5110a42353c81d87bd090a2df281dc6d50b8233ba81cc1db02b140de1e68862886736547e487e3086608b281ac6f70462186c2948107069600fc33088fb11fe25a44a088cd115e257417887390e7a1da43ec87db0fc21ef481a8db51a8d40d628a8569062e11944315033873e3612818c10f06ba40be1cf8310a05b00c4010502b8c263732814c1b508891ed62eb87b4a04f0e7c13c5025833a089a69cc7050c010ac66978d4f05620a3413e48b983b634e23dac16711710e8e323870507461ed43f587a4a047059c2ab43a18dfa34a428383110742163a810c0310a2e34a4010495592ce255280fc1650245407608b8020a0370a4c04a501988c6089280bcd4f202b353413d50139a5e3c5a808c5c302d21562748c2311d220bc2807c317031e0482806c2bf1a9e34c2805c42711c7259c47148979282225c05650099cb23d8e0e78f62a00f08c418b818b05e23b5409050058c321b54801c7db0d2d40063d0880e9fff118c2234ffd803e03427fdc0251ab705b46ad4ff98392056a539ca7317fe152c5fc4ff780f6063c6a64ff585ba03fa7f9cd9b10cd3fc66cd822c9fdf24f4492c95b12493fb646788e69fd71ef45be4899923a22640574fe98dee18643f083491fcf1cd47368ee09fcb353413e4fe380b601f27f0c7690ede1fd46cd88629fbf241c443c969110d1366086811109b219342c74fdd9ca63f4a7edc7f508893f6616a88669faf110436084449fab170c0b6855a9f4339cc72e8fa09fa71fd45b74fd18b2e17527e7c1ed022605f41884fcd82fa07a27e5c061020a08c417882f5062e0e2c7c04fc983963a8a7e3c18b040d34ee37e8d3a833306740cc81e49f8b0e5413f4fc385663b92058c0e301613f0616f86ee9f7f038c7dec1b701553eee12a826706e13ee63e48b7c9f6f01544d643778fea1b121b9c37304a20dda26cc10d022213643004fb59b7e1a3a7d9c7c90e493ec63e486889f5f0e2c13d4fad87163caa7d5c51900be163a6f1ce531bc53ea6189831d071e36127d3c32b04793e963fa84469f4700b473981a51f43385c0994f9f9ca609ea7cec3a30e0a0c427cdc63d07021e427ccc2a900c209f27cbc39504f53e560c4807c9f27043c0af45438b82150c6784d6d88ca35246b64f9185520a0c13d4f8f87021e327c6c01902b53e2e0bb83ac9f1312347524f878df23dca7c2c39504f12e065c086ec9f07166c2654f6f8df21f643ef8f6e856b0ad4362493992ce24e20bfc05d1cb2065404b408780ba0aa413e8dd900ba0a4c77183ad01a205fc04381c48a1b0a4c13e45058a1a14142c74f81852609fa73dce7b11993dfe16c86ec9efb1fc43ae4f7b8c8a354a7bcc5ab1c913dde48e890c9eeb184c7b9c6510c013dc637c87750fda1d727b7c7750eb93db63e4845c9ed70b4c1654db78dea08c418c8db69ed306ec06f80ae9ecf00ec0df81409e37388478d4f65890a025a7a0c1851e813d8e15f80d09ec319443624f5f80b63d0a0fcc1f9113d39ae3488e6a9ebb26b405f8a669eb70b5c07e4f59830a02727abc05d01313d566a48d989ea7167c28e4f4d804a3d327a8cd6501393d3e06e80e10342116a150c29b054209aa7a6c18f1dd13d2e148823c9e931e743ea4f479cba04ca7a2c0311c513d0e07080aa90db181437a8231071a1ecc43682ee9e8339740d080251dd13cfe2d58f3a9e7b16542eb4f3b8b26175a2a1c5930a853ca60168f289e73353c6df8d329e6f353c6994ec38f563b0a79ac2ab0daa1f7c34ec69d0bce1a7a799c02d1ab13cc606280209b4f369c4664f2f86660a7c11e4ee580c209f41458ee49e5b03741124f2b9ca6379a14ec29d054609aa794c1a51e4f0a9404e4f258daa171427c4f23839e08b278bcd4f1e2d3c861ca830e9e3f076c0b14f1d8dea0c6c38948f78ef62dcc75a83471c0123d647b88f49e37353c6aa4f19822e15e428e4df79bee227a78bc38b071a3c566a6827e9e273594788cdbf01393b6e3028eda9e1f) (ReplayFast.packedGroup 6 0x42463118343211a14cc75a508f8c461ffc762508d8c460d0c1a3908b8ffe1d7a844c63b0ddd421e2d885b70eb942167298d5c9f7319147dc50838c7a1e4a682c7d9104634127d6c38d1f59420617983491f5941fe030827ea0fb38fc82bc7af0ce13dee194905683ef021c0fb8db58c461be47ba488b803e05623e3c7ff05921b121d0c6231ef507de44586fd03ee0ca482c888b0dfa07dc194861d094600fc24e88ff128222bc6a385111b6a0d0c1a6838f061507de0fb861d010e128c71f83a1097e1f1c6ca85110a42126447c8967110a351c012818f010a020c06e80e500b2072471a80d0a0eb1f7439a47c783ee021c1d084bf0c3a128c01f849d11f223fc4b38941110a241445785111c76351c0428db51a6a03941a1834d036a0b247e943a1911600c41d0810f00890e8644586fd010e184c04f861d099e1334251803f0a52127447f8941115e14446a38db5069a00fc02e8d471b6a0d0c28b82c9114e38cc25683a10c9a0b0a2a1c1c90f2d07de4458087099e133432285430f92121481581f716f9150e0438645111640ac3188543021e365428884ad00a63a9238dc7b90f8e163a2a1c4a30c3a351c2a1818f004a00fc081849d11f2259c44e8d408a87021c322888b099e13348158d6503ee2df428885070f7a1c6c29085370ede150a839c7690f061f7439b506b821e40e66ca835d207138ce027805501a1229e08181b5039e05940a1488b8c3a021c25182310dee41ac6a38105004a229c25f888b1c660d243288d2f1c6a0a041c590729c6741d425f86f7046218740ed82c90a22148424c88f911f6259c4b48905119a38ec3fa8465088e35e41c58e32a0eb08c430e803f20ca12741c588fb12d221bc00980591daf194483a488b8ca2222a453c0870c8a29cc251906b1a8e00940828317031e187428881290a42229c76b849894e734bc71a8fe4911700940828231062e063c6978e3504fa0a04141838b05e623344688969128223ec4458a72a0f7234483cc941111541de0728080a0eb38d4140506b8dee08c430e80870946351c082906b0692376c839c2f5119a25a447d849920e31484288506d8ca238d4286506b810e133c28b84a31a8e41ac02e906720da3962837c625049141b628885070a4205b42e185d70a6e2a6a835cddb20c93ac62e18eb0a0d300fc6da50679b2a076c16480d0a0cb1bdc118861d020e0d2c01f88d505e9021e26a8086a0c714cc3b04dad837e36b2801c6430da2400a802c1b702893e263f88bec9ac70a0c030809892471b4434b48fd9a9e36fc345462980b6358a0fac6f70a520d2c39e40878a22021c0fa85b11cce043c6ca8f8883eb07d432189230a22021c30d84a30c521dd46a3848d207600fc5b688fd11fe256c4a0893d115e34d46da83430ec21f643f8841b0d4118a6043851103ea128c30d8521093223e44b38d4711fe250445788fd12b624f448887c30a421f8445c803f02ce36d4396855683eb1214288808703ea16c483141f59a8e248c3de860d0a22021c37e84a30c521dd4392848d06260ca481d8523007e2db40b388f911fe259c4a0889d122222bc09285531a6a06140c781f500ba243672c80968c53144404386fd121a18ec70882530c523542486c90d1247144404386fd200a248a831c507091a14e408790619b2a3a92822c8ff128222bc47c8967113a00fc0b381031b6a049c1a18313061940ee1b2810f1b2a3cc40b14923924616c42688583096a12dc29c9045021e365401049239246410c81d852306ca4182491c63b12461bb2802c5110c36128c3b787db0a42126447e88ff12b6250449e895d0e6617b48025061821e417e6ca815ea0bb0d7c5b948b99b2a22e282dc653050129ce24e800901051ca6394872b14e617ca82cc10f1e41415e30687c90ada1c9243fc87f002524be4b4892ea0ab11ec63d4f9386ca3e4a826c10f2099414e3ec87df20a30d7c3b04925924a17ca827c93d0d2d41366ca815aa09722844ad88daa09308c437b852105e612646b5cd6b1199243630687bd12193b9e77388f89df701740168efa9bc300b46f050479b7e403281fc1c90902076a803c03f0d962db27f7c235066d36766a78d2f057e3672783c5210e6635f424c4bff84620e341a382ec97f309041b84bed86d61d825b3cd9503aa04340ad48d591aa3b5c24e4a739fde1a5a486cd4f0d0d11b60829006810f3c1c043863b0dd209842568510810f3c1c369846d0df2186c251851116ce1dd4486851f0b62126426888f911fa16242ba8583096a12bc25b896712b614e4482893d1b2a1f0c48c87d90552021c2df85d709f21c8e0e4903e810f351c08286130da6411c43387230f7e36f45f68bfd097e170c0438d9a921b11b437c851116ce1dd43098f070da6128c6a3851717f216fc2d585d717fe096c1328055121a1c8c3df8dbd14e52436369861b0e4a0cdc23988610fb21f0c49e894312b6247447e890d16da13c40e484bf1cff06841124bff8eea3abc37c8e7e97f3041430986d3208e1c8c3df8dbd17f22ff42a28bfea08f1b4c30d872510be0c4c3ec87c3127a256c47e88a1093a126400081270a96151c67b504580a639fe31b84ac96cf14443098f070da611b437c85c120862d9c73f848d1a8e121431e871b198612b467c84bf00aa1ebc02e8aa1012e05b40d04b678da61704821861b0946)) (q (ReplayFast.packedGroup 6 0x445632286230db61fb47425113873e09fa888c5f70d99443e02e8e74a21b12f46b1510b9afa127a3ebc7d7094125de41c892912ed442616480d6a20f194483f51058afe16142a047d7920225423e7c7d70aee1f3a881c2c91e671fd46bb40e981d200e4799803d00b943ce7438e130bee125a7a4c2d7059503a62898f490c3643cc6a390f50c0a43e40748da30de2383449e8919055640c27a4d0f30a2603a487a8d47094a1464284910306ca0c9c6e387b31e923262881c4a50de614843b6861d1a8a32446bd853712ba16d46f18e550e72440620f8b3081d3148c2528c910a1214e42d485b519262cc42e185c101d143fe2bf85850a7143f6159827ca1f7148c30d84a50da62db46488c951c1a14e40a986e7127a1fbc2d48b310f86246464984210552170c1af8b6ea1f312944c990a8a1ef1b3416c8e8492571b3c36b87ed125543ce73981610a2643d425290f31f4543d66b2860ea1e7148c6488d470f66326428c85090faa15fc29c50f18dea0c64877cfad05e51f1e31187c69f2b03947ca50ed9a5e43ae1ca8d4d21d3353c13f4fb980b23ee2873c61d0931439630d8d43093a126401f90e38a3e43860e48ea2a1bf385c79050dd8a66436e1b28ea29b5b016c06f8dac9f7b016c06f8fbca1b30ebc6c28311064217f413582b90502435e00d8248a1ab037c0f481bb1399434e1468291219d434600d8280a19f188c13588cd06da012412450cd850635d2865c7ed0d89432671b8498a1571bd418c90aaa18f0a0c13e50c59a9e34bc86050c387160e34860c2bf050142fe083834b05e142f628f8498a177041418d8f1d0a96049a730c1691cc1399637a8e64a1731e9c71c50b78c861a8285ac7ed0ef61d72859c29705e542c6481889b016542be02a80fca15b188c3ff89170ace1c0a855c7ad0e1d42a630d8643214f387424e509b8c461bfc3fb875ca127041c01f88d505e53ee671a8f7b872a0a027bac3ab062125663f089589d1f17fc1884dad837602aa4b4c03d0a5236b24b3c2a91ded256e2dc84d292b30d3439e494b84621bcc30e8dd5124217cc47d894911a2127424c870f00161cbc17848f98d161a1c14187a7079118a61a48db6810f18a404386fd11f2188c7ba48f991f2128c0fb803d0c3a127471b890511f6221c42786290dfa021c0708613013e252c25f8d471c7613d427980850d9e16fc2e187bf08e638e24a5c4a303ee00f430e849d109e016c07080870c2618a447d88870c8a40ac3558d47004a24740c784851f71247603d891d00f923e625181f7007a187447c849c928f0f1c1e5838b06260c3a47cce37120a23ec44381f7109e18a437e8087094603843098d47013e251c25f84f509e6021436b85bf0f7e1e0c47c4947909e18a46a380250c2607dc02d80871ef619140c7902b00f601f4355891d850621be25e868a909f021c42786230c522502427c4850c52351c25181f7007a1444290849b1c6e2444758812b109e0ca43df81a108e60e541f9484f8946144429081f7007a126c71b89110062184c3148d471d62021c37e89031166247426985b10b72213c43780f1095a18c47b9484f89461da431e8557095a059c027884e90df00c44378d6303ee18a404386fd0a22128c01e85210936240c45986131a8e38dc4888eb1123a134c2d585b90256027c47d88d912821aac35f885f10ce1e9c2268227030a379c1c583c69283184c37e8f72923b193c03186010c6212b40278021021e378c476c1bf1a6923ae47688ea91c323b44704013923a004a462c91d1189240648e89008be725042f94877928221da49fc941127d21ce4ad8872922b256c48a48a192b62282494c95b12b1249e4b48e8e923f25a44a548d992d2236244fc969113d21ae4b3886a9177247c45d48c9928e2322463c947118d17ce49385f290f724a42f9401390f6004a439c873002521ae43580129def01846a78ef6954f1ebc36986e70fa63392235c46b154d3d2e3088f4a8867076c2194e91820a3a427d5c0631f5535060818d409c3f129470f508fa12621a2839d0730ef1229e45381da91ef0d0c47b42c1858238d23f1cd950fc53916722819c8d1b1a3436d4ec184623b026f2c7b31bc9202637a8808a0a700fc84d4b838c1a2e0a7bdc6fd1ef5400e30c90029ac70a146b141f58c3a07d27d4c7db20a52ffe0838bfe9e5f00cc7974f6f86363ea2761c6051d853d3e3f08f6e9e27038c7a74ea180623c4a184c10f061120ce4198ea09a6b00fc69a4e078556381a179c23105e5368e01e8da285db08c417642f184620bc2177c23105dd0bd611882f4922f380448b4f878ca2423a7b8c6231ee136c61a38db0922f188c1af908a91ff0c3c186838b06861092466c2bd056609aa437c511010e191431481f7007a128c8158d650c2e188c7f5849d0a4223fc0958941122d18a60fb803d010e128c3098511119a351c314886f12d223ec24d849d0a42185c7c348cd8c26021c46690a58df2428e3118f7291f3217c43186cf08e6038c27a48cd890a128c0fb8d4511f625a446688f912ce24442888521010e351c84b8eb10342018401890a18526027284fc5c10aa1427625784d30ae6132a84dc1070696426629481469fd71b6c7f54b838f922e0a314c231020a18a27f5c6451fd5425e082831721031bdc118908105e142560358280a12731e4639883118f9) (q (ReplayFast.packedGroup 6 0x372c0a581b501b6007409951e98722454a70cc7ab1c31479e3288e531b85477e08391de9c331dc470c51e58a3e128275bc0611bb209e42fd85ff05061d7c75b87f0a3c70aa46ae5163a2c6144a8edc6430da6246433691b38552431a8b1c0e90dea0ba411886430c0a186c6ea88fb22c6368c8b4516385d203a437a8605007e43e2861c605236624c2037c4bf0da61eac3738ce500de32e2802c76d0a420ba430280e90dea041c01d834b23a64624189895f12ae372c6e7891f0296401417a81bf1cba0e2c6f2870c85d30ba487a4e43820e25a21dfc231020e476a174c0e91c860c6486191e30dea144c2528be70262453c1df91150ee20ba464b43bf894a1db46a2916511f60efc77ec91f0e21390e87a85131c8604246a680e92186478c6a780351c42125c25280e1143203ec72e81331eaa1dc42e08c9719261e2c77e8e570c461b647424e439a9e430c6a68f9f01d2478c01e86f5020e0d1c0df8e43005a01847cc8f1705ea369c7764e439c86144a7cfc3911f3d390e07490c323c600d4710849722c6129407084bd222a2db46c48e42a3c7353c6978e3504fa0a041418d4d071645a48abc3190dea041c17987671b9e235c4ab91e30c3a14a41a581f522ae1ce28f1d1151ac2370a8e2c1bf2389430e86190f4a3c3473c6b58bfea3bf06fc1a3814a9ce339c4214452b8a5614bc2c751dd9b2a34bc15f91d183b6036a8e7c03f0a46127a861c61b01d2473c18c8d4f0dea00d47108513092e129425e8be702622b940c690c300b600f48e880e11b460aac4818e37113624140558e4309e606d46cd85bf0451430e69791692186424a8edd0bf23b3004c46951d790d622128e9c6f50a42474a8eacdcf12ae36928e9c76d217e0d2c6e789570e71473e6a78d4d0c36473c8e191d1807a016c28980e12336368a8e7d1691a9a34bc80680e91e2e1bd48e6c107068e0bd48e5c8d11af6472628991c7894a2db28b4c10922d147160a58dd105e9470e15482ab23830e4413d4e89925a3a228dfcf83092d46f616480daa37714a433051118bea44428dcc7f50d9146de299815ea36b06d475151b3929a39928d8c77b10c50cc60848331026546be72c8224a35b1b3c43051ab8b7e154a8d4c1850101469e06e80d6a34b0d0c0ed91a38a3e3a8a8d0c1bb0151467e6bd849ea06b147c81a519d8e6a255c48f8712a0eb1dac83a519b9206226c056519986d636540ed802102c6019429a858ea32f0b8407f51958aa2388c5b650df9ce6437a8c9c7e10c1a1c9c3de876f100e32ca8c5c35d0621461e448888492ef1b3c36d876b0f5a1f7422889770e6d458638281e6a28b06dc06f80a881d303a47398e17228a1bf4790514581d2385c73991610c0a144c8c58949006a461c30e86f30a421db41ca8d85068636944ae8d7b0e1a45146d19060a28b39cc70b83951b0a0d0c6d2895f1b960c3c2ff91451abe37948028e5ca28b45147d051918a32132a8c7c6050ee21eac386518d8c0a1eac368866aa31725541ca8d85061e0d0c700861d231314846d2518781d2461670b8e73230945860748e171ce645848c2ce011e41460e0208056a2c303a470b8e210a26129428485210eda45843c791831a920e546a6829507e2216c64b51838eda1e2c3ee8ca1196616cc29b51618c3a1bac01f9160a303226c4b0478f86ba1e3a074c0e91a8d451e306877522031ef439340e98a2603a43d9914722020d946e383ab22ee45fe2528c9881d3144c73991471c0244041b2830d1b8e03a401a8e21092e129426284c10a1204c457283a9075606342c78535039a3a8a8b6c62322d945f62ce87d0a203451c28980e92202129425f87b30a4632446418c9921fe16843ea517b8ca21fb48bcce350d9945de2ce87d4a203148c8938e211a9e3554252850919221d543ad85391936304c2da9100955f06e45578abd03c602f2698ce351a6145d63bd85d30ae145ce3bd8570a2e317a438a516f81ba02a28b6c6451aa945ae31187ff0c8a0b243665147a28e351a8b3c8d9078d451e8a391671ce603a428985210eda1bcc30e916b00b600f40708da3227e240c6bd889b12ba02b46d29159083645728b5ce7322d300d48305167a2c6144a8b2c76d094a459464b826504d21e428b2c0e1094a28646d48b84a2c7148425285090a7a32428b0c49f1afa36928afc1c902b145760e5835d22aa456e00d8158a2b31ce439983430fb21f6c3f08d9b03960e7c22251578ed61f646bb5155873e454e3288e530501451e30e80e91ce606348a385130a4200d4830805b007a037c8a981bb227d454e739835d073e3614098914ea2a3223c4a9514f894a2b928a6c28300f5452e44688dea29334cc13f838b0849451e01f85290a2605a4899514582d20d340dc8da511620512899c61d094a44cc70f514381ba01ea8a0c6511abd44fe2508e0f015544f6443807aa277247c3865139833a04ca802c169200944de1b28dfaa26b1ecc3865133922238dc24f51318b7e15420f5c5331f11078e0f5858103c50c86190832b04d544be3c3863ea25b19447c0c0611f0144ae30386d90c7d44a633f86830c7d449e1af839f1b8d44964708936a24711ec62a505f9ce60d94299905ea243188c700835f0ffe245c2b08dfaa23f380473983211d920c3288ecd95039239d288dc34d0372052a88cc79d0b2e1f4288bce0f1a85) (ReplayFast.packedGroup 6 0x1a6636987df08a6171434c87ab12f220ea7e2d1eb1162186c01f90732502147c2918ef502ca040c9368fc50ef64a0c3e1893d1bfa22847798343068e1d8470087e70fde4a1401890f30a06142c2c78d29072f0e5c1885285804a06241ca812106260c2a941c03f02061f643b0876506863bcc45788ab127e24cc6e789190552105c69791db0502178c17a83949f8b1b4c3ef86e70b8a339c65c8cdb0b5a16542ec4ef582ca06e487a8025031203949418ef5068e23dc2fd8fc49deb05940dc8ef4a5073cdc2298943118a081a940d07323d60364458527f872a0d1c77046998da21f7c321893f12661a64935918ca4fb0e54188505b8b1e1b0c82d40d9807e040c30d866112063834459893d1c9649ec93980d9247949ee7108f371a9211cc93b92799a9a353c14a8d330d1949de3ec92750ef6174c4314e4b8206392a93ad069083e34d279bc7df0daa1a746a68f36a0e722c43f0852920e649ce30d86611bda1f0a839c8b10fc2186c8f58e21069a14a401f86611afe240c6bd86f10de61bdc459895d0f920ca483490730e4949c66978d4d0d1e09fc26284c10d8549be1a1834924c149b625e84bf0062125a935c2831a653f166978d4d1f8949a66978e74a4cf01740b0814f1ce93c861948f20a4cb041437b83490246498e39e89551139498608783290619497e30d849ca4bb148c28848b19162492292dc6f7124122c645891dca4b3129424c52259c42125c2cd84c10b1d462e1c7918a916322c40e79225057e492c86085f70caa46fa92bc86b110a01fa82ec61b007e127433084a50a3e14a4288905d16e649561a18ee0a4a741e403d5251830a08a2914c025245201f2458d1eb004a22c40c48165057e4944929924aa4a347ac0818025057e22c492880dd01ae494e0da803f0206048c77a889d0686396c4538d350a3e14a45b95251857e34bc860839104f217dc141923ea41f009424b84bd0246483c041524f831200949149232a483228409151af86d60562458c8b1039e118c92081a1235d493669791e8a48322c40e79225057e492c06b80ef249a490424b859b0996193c860524d8dae1b9c037921b1929492e00a801701b522c645892488f6b125c2cd858f0a0613ec29187b4a45b0d7c1c7922ca47b186c91e8918a4930afc6ae5247871e0ca4922c6fd061d490e3028668a48317d42fb860b234f1bbc36348b1a3ba22c48f58189004a48940818165057e469c0da81e103b234bc86091e7072209e432a86530506190c0818123113a228c72d89331a6a463428251a7857e469c8f58d2f21820afc1c8827901b617dc1418015247f009424b84bd010248a6091920f91422222458d1dd0a5247ac0b2803f020618740c48025244a48a44584985913e048a458c1891a5e47a43ed88b1057e0e4413c90c10c8217fc294816501b60074187832907d62614907523d9bda1982872c0dd0daa170425284f9120a38dc872523b86d614cc7e45239802a005c73a52379dc2144291ac38f1c02462a919c025243e3e52918c16d245f14cc751522d9c020c42915c51f0a461d843c0877f04d548a60918ecf114d489e1c78e01061548966a6900ca4470e3c1ae8440a443147c0ad521f9c42487625e8496a437129428852198ed61bcc39952178dee07d473690be916305940fa88b120a54856081803f10ed484e1a181db1d4548461c783290615483e3b586f30c0a1ccc2f9895ca317043c8c5520d80ba396473a520b855235e2904c6cf0d1144260e7910888fb11f412f847ea40f0a0c25e8f56a40b0afc06b51c5820e00ec8e251798ca245e2901c6450db63a12900c4a11afa1cca8ffc91d0d9e20f26bfcd7f094147f60e780d6a3f741ec04051f99cda1cf22a1cd950a8547de02c838b071a454a1dfc6f700760efa8fac3dd04f943066978391218147be17a8e6d0e6947ae0748d46a33f467c45751d38c3612628c8c95d12ae35ec6e79190a117188c1b5908a9e3f36541b58f1ea3230bd4005849ea2ff1fc468a51658076041c8ef8e6108c5118623083810889458e0da819ea00b247c3874f2f9cba3d1c198833304d5382e4688879015d03a6074851299071eac7428ce50fee0ba62d087cc81d3458c17480e91906382c8b48f2f23ce0e343d984a522fe30ec3ce91769e5f1ecc18c86050dea14843b691f50e1d382e18c803f0a46382c8f38bff23de2342705c61d23a5320e01a91630ca24014084916922ca14843118c8300c243cc14981a51e8a43f413f827d1a4e02541988049008637c47978f73094a03f44668e0b1e8e1ff41e683d91d0a326c628917f10321b7a8b2d005021200d48b1865122ca188c641806121e60a4c0d28f4521fa349c1988049008637c47b984a51c1614d46484c83a3d601b417484a5097e464464151eba00a45a48b18109006a008402190fd23d547d64a491f39c6e47b28d0c05b01be46827a3c1091e8d47b601e91eca3d7129407080f9143143f6328828921f945968028109006a458c074916500c206947a291e9066201241a48371094a304a8b2c61d200a45a48b180e923d645928f8c7e90b1d45963288f9f050645928f5c349231225746bd8da2a00b458c01f852301d21bd401a91eb200a479c8ef88af23df35ec8f6c4a5093538663028e18a00b187480251eb820e19446978e3523d20a0413e834707160f541ed82f511a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc3ee907524320d0c1a690e2900f20342bf8806a0db01748365183804e460a948c5ad10154a3e0e480daa51b0c4c176528b9c6a194413e452d8ece0bca032c52d00ca0502932c61d069a473c930ce2d20d1493e2e9822ea46718143d585c10ee219bc2a8887d126947fe3ee91f18ede1cda039ce2122d90196032807322f7017401881a11cb2406a458cd9503924832039c52d00e6184c8528073116214b48f5806522f235dc082898511a6372c1a490690a2101ce458852d23d6019403991799b2a072479051339c420a6a83bd1eb1737009409440738dea35dc082831b05e6234c6e588d11266009411892151a5e38d43288c1304fa0f541418d4d07b60f743028b9b0c4645e436387ed0d9e1eac3388073159d2e6e1a3803f0a520dcc90b814b08422e6a032c52d00ca0502454c1650b86129429188a91a6939ee087816082830e5460940658a5a22c48f581051aee019428b851102da170c2528e7b028241dc2ee8a86a0ef170c7b885350bae2a1a0a0c03f03720d1c29188a9028139ee8f58105130a1484469887d0aa5261637b834905e901968f5852d1aee01944c286231cf645ea7dcc53321693b5e0b681269cf718143d58ec092f300fc4bc4e1f8312019c25f90769aef0e2c609cd2f1dad261637a80650c0a08c429688b123d618741a48ee111a2234c83c85f31b9619047638d2f1c6a365406a827d01ba0a0c1498189019312fc0404065a3d643d40c480251c4214b403287c9019245b4194861d0e4e14443b4816d0a42170c25285551222244c71b889f093e002c09140c980ca14b41d080651c4214b445880c905371b6c14a40c98c3a43d43ee80c883ab3fb417a40c9a3d60624012851102da14849324065a1ea03948f581891c4214b432288b1182639ec8b68fb9021e26148998d490db63d54343829b098a130403281d503ba06ac064802b01fe26ea064c0c90a0647c46bb40658c8a388436d8687098213140878d9521ea387c010806523fe056a895c61f225547fe28185310aba15842c787e910bd44ce37990f501ca47ac0c480251c42114c2e2876b0fba44cc0da820d1186231483c897b23fd44ce30e8d9521ea47ac70f9233110a255481ac15b206a056270fc02b2472492c16b80fe930b47ac0c4802502da14848998e1f001626144894e7ba3d622c42968c1321ea03940c481050dea0c6c73d911508a6171492781b5041a22f43b3901305e5493e6ca8f219a5e38d406d4e7ba1ea06240128f20982743d43228103007e05944bc8fb9249e005c8754979868e3bcc41ecdd11dc114b645889790a5a20f40e4928b0c26498460985110c36129436991eb020a1be45988c950dce11cc3df877518a21c94206840507fe0c4c3e18e7b05d9304e4bc852d2516184c41e81c911621f2428884a516624a342398c51081a101464d8c130eae2dea946c7df0b82326c6498d4d1a9e395c347528b92f214b445891eb250e25e441e81c90a5a22c48f5928b0a663a8c8ba834306ca3cdc73d8ee0a51736540e4920d11621294598928b06ca38040878311061a304c1e6840518a14a2e8f5802511621bd418d928b08e6314420684051936304c74887490eb2325c2a58c90a5171b543b88c95192e0ac4940c6390dd9498637c836524c1490692088c0907b4a0441e852d12f222c494391eaa51308c408286f5063622d44408120a50f4a0c942c3651c02043c93e52838c0a190c30d82310dea22d44928e8b127a3b843e1841d123120f641e92818a222a168f5816d094a2a1293fc25f01fd3f1608286f506363c5c7c6cfe9025120f68f590f5031214b44bc8d95116220f42998f8d1f2643d40128fc49fd33b541794fc58ef635242818ee906861d843f78fc49f1b039436a84530b8a3cdc4a18f77118a13dc106921f036a3e3241ed1eb031212942e18ae51926164c28e8587035514b64588979107a14b493f87e10c363fa43e1527f9b2a072437986050c861f8430d87c3127a383446789251a6e003493cd221094114b6458861b1c4214b49388fe9927a38347f452718fc247e679b92789fd349c4288452d92f220f40e48d95116247ac93f852d0a3e148491085d3021e15c43b48fe88a5b47ac45889791b2a20f40e4927f1a921f8430d91f9021e4a040ad852d0a623f12940ce551afa49c28fcc6f3069247e4770527f8de61f8430d8f370ed624f47f48929021e48843994f2186923ba277ac6fd1e4125ce4aa873c907b22c43f089790c3620f43e1893d1c1a233c77a803124e225cc28852718a42496277ac7e10c361f0c4a1888d1276190c8f58025097e06247ca8ef5002246366eb8510907b22c43f0897923d643d40c48ef5107a352471090f50a224634903cd4d1a9e1a3a8c6c189004a12f4248918d110a22747ca800f0252418418d810e9f8b38847e2518d8ece25ce69b9060907b1f8436a84530b8a3cdc49c8973107a41ce3b585109deb148425285c3193632445728c930b6639f24bcd2810a46147c839897922ea47ac458861b20e64a0429189791dea190c3ef87c3127624bc288806f1d8646340188e59240d3bd671085111dea35243bd84730ba6218c3f785031f8b353c9384ef59e6e24f46978d4d1a9e233c93f827e92f34a04291851f20e600fc30d88b123d63bd47e285f50bee17e430986998d321dec47b875d1de61f64457893f0f85) (ReplayFast.packedGroup 6 0xe2c95191eb031e0f1446d88a10f0a238c47fc06523d6063c08290768f0b0dd403291eb21ea063c94f92a288fb0ee422887bd0d1e13140d98af088db1bf428884a5208a473a1dec07100ca47ac5ff834711a614446e5906886eb019487a8d2f0506353c13e82bb254634cc03891eb06260c5c1de83b508da11f488e8d4f0c1a23fc8a387bd0fc20d3439386890f0a210c1ba8c3691ff43d40c780250fbe1b542888d410b82227c4ba883a88fb47ac032807121ea4a8c1418d4f1a6634bc13e8317077a0ed4236831304fe063c012860d01da02e423e88ff228e1ef43f087270d121e0c421885b02ce2a0a47fc0710dfa47ac3ef892b003223fc47388a11a8124ae05c80711a5e008418190e50a2111f60328d4f00e247ac18b902b0dfa0c4c15882830c1a043c752830d006e136c31684910d1511b6158818f0352039423689bf136e11f43de446d81fe02e4132802b1d4a11e4557810e80e347ac23691491cb222c403280710f6600c48dc8d771c7e0c748fd83c9030a017404b84c721e63b6c71a8c1301ae0eac1d481b503a2163c495892d1cb634d4281492b88da452472c8031237247ac032831d00e21ecc30288b1020625dc6bb805d1c7e47ec1e48185012e12f46b083c3089a481471a80d7036a3b6c01f892b0ce21c5436789490d92396c3f690e3028548160b3924ea3f701940389149006246e471f86050f6647ac18e88db11ba25344998715125718142f686f31a7a19ac495926ca373019423680710f6618148a4897723d60c7432186d3237219ac49689371272238430d89190f86102c20b83c287fb0f241fe83caa37301c4369864300ca11b43d98605229225dc4588e5923d60a0c6b184bd0cd224b471b89391cb6186c48c87c30cc234cc3ec87e10fbe49d428f877b0ec925de72c8976a2af24bc335514980e201943d9846d23d60c74012818f050a45246bb83c922f2236c08188a1025145268f5806508da01c43d9860522920a1425f818f063a190c337892d126e24e447083c907960ff448c5149850a12fc0e79149111a24d433882bf0da646e28a4c08501ba481286dc88112a5412e825812892ef073c9024071a3f611b403291eb21ea00940c780710c8a35dc4b98e3522f2455c039861d21c61bcc18e8103069a04a44bb889d0d9225543ec873c9a63228c0944973850634c2038cd2f00e201948f590f5031e00948fd846d063a3f148a481c9021e418491c80dd12e622744518e3720f201ec30d80090942147c87190da92e7043c6ca815906860d943f0810f1b2a0094094800f02b6056403d851f06ca221430e86f312e54a7601288db11ba228483c8129001e01ea8a4d1eb23f6019487a818f004a01c4236831d020604a444e88a1114a38dc49c88db12a245243d6861b0cc2147c294852322e945268f58065063a0f241e583fd0802113422891490e2a186c2f686a0836706cc0d840bd845202f41174ac987060d02038c06521ea34bc1418d4f04fe47ac0c780251c4247ec18e8fc507524a743d3868f098a06c4564849120c201c408192a7913a04a294ed1eb23f6019487a8d2f031e00947e282831a9e34cc236831d11c64a9c0e492a9113a229449c89510c364aac35085e125394aae3f08407081a0d9458c52a9821e3654094800b02b6056428f834306ca187437987e11afd4a9e03291fb23d60c7423690f50506353c697818f004a3f144718451089a09f415d8d33056238840818129113a229471b893912a201c4015803722921c542f685e90de21bcc3008621007e497c34d86a104d6129436787d91add452623691eb00ca0c742ef85e10bc61c443b4803f24be1a6c35084a50d9e1f642e9886680e347ac081828300ca43d46a78d2f04fe0ea413e818f004a388418e8497098a06c45648ea5007e35cc4dd8071131221aa564c2fd1591238e697827f0716063c01283c511ae236c47188a1025204040818d95039205641a183650fc245228fdd0f500ca4a8c8f5818f08da073c18e91dd057e3464862810301ae492c37a838b01ba487c8fd82f29b3f04a40818d9ea54b0afc9254b9b91b6228403291eb031e2e6a951c28320194a762f6871488db019494e844f08da47ac0c5831d25461ecc9528e3f0796235c46e876720f2387c73d810521e14a960c5831d25064a7c73d52a380ca4a748f5818b063a43d494fc1a901ca4a7a950c0d5005603fa8a5c07b22960f0294fc44f15922b744dd82e1070611e294ec46d23b9367e0948101020a40e2236c46d23d601940c5831d253a1ecc6cf8e3f2282113c1e592a111b546e636786d72371367e8f58065063a062c94f844f037200fc0b28d9f113a227c71b88bf24be082c2758206a53f47ac032831d08da4a7430287b30c86062c369929f12624a864508d9ea53f19a493685f71abd4a768f58165020601940c590f51a32009422781b90242227c45f80e5040d43e644f8dd7000e0482236d1eb00ca0c7437a897908da43e48f3528987923a6417950f98c3647ac4bc86f5046200fc0b28065031629640d490f50f66181432190f925123754285800511f606b4250858d03b204f48bb8b4688db14a40b28103217e0d2c469846d1b9600040a3529b8a3e23da93ec10f06ca49f294cc52320453e161418f84a52f040c01f886aa52b00fc72552938ed215c2871c5291b2a043c0e49220901b)) (q (ReplayFast.packedGroup 6 0x2252495c39121d107e6032803b23d6040c87a802500b603840fc818f125626044398889112a01f403d80ad243e0a0c6a78e68925743d48f5818f004a3884032810312562e6c44488a117b72f6c6a0492ba3d6063c03280e100b6009408182831b5201ec0158889125622845edc31d02512e6e87a80e100b6388403e84bd243e00ac6a78d8b0d1525de4398895015a0e44154901683f3019487a80e100b647ac012803b0206353430d8977003e2e6c44a81f901592e6e70688730cc208c4294922c92ef034c056889510e608c48754237820636ea0fcc2a90722353c13d41e18c36038402d80ad112a224c6e28e0d10e6221c4a18d430bde01f426f869a81a70aa41c8827880cb019406991eb03c2063c0c58e59221222c40388c9081a707e430d806523d607840c7818b1cb222c406980710a22141c252926517b643ec18b91e083f301948f581e1031e062c4bb41e1846e0784458806500ba07e46ca80d31c7e01c48f58b9b1c613a466ca82c923a1078603891eb03f20784648c6130a22129493290a486eb147c108c623216907e611b837511620194648844f1b2a0174069807123d607e473a80311cf63a4418b8ad90a22236c0b688a1024907e6038823706ea22c40328c91089e47ac06e8e7b062e14440b685c3024a07e41084c9186ea47725cdc6130062125c288808f011a05b4529437581a601c45cd8375170a0aa406b81d1186f141c2888539094a148c64847b58c2649b21bac1e1037247ac0328b9b046e01c43da8bdb0a2e30dc1ba4e918506358c04a85a3186f05c40d64bdb80ba034c03880d505522e1692e923c8f6b059453141e1846e01c43098031092e14445cd81e1094a2e140498ae483c300c487980710c2601748f58283057e09f413c80d70ca60e940e781e10f692e6e8f580710c2608dc018851102ce125c0468a5895cf10ac214834307160c4256cc317071a0f0247fc34705d9178e01f834d21310dd60b285070a22054c2918a5a846f019406982371b2a0dd46978e350ca245e406a827d05ba0a9c12d80fe86eb08dc6ca91eb00ca34bc47f806501a612fc8f583750da6190c11b828500e203740428885111a1d9c49a866d0bc608e40879061006e2b1428884a517092b1616e82a68473041418b838d05e508de069806523d601c45628d2f1c6a304c328827d046e035406b817d0a0e145c2888153036212942918ae6846f0a1406e82dd054e08e411b892a958b186c61b91ea92eb1bdc85f4375857e238c8ee80d3097e0dd2471c0dd01ca47f21bad1eb020601940698285004a01c404286131256222492588a1203e073a069c06523d6034c1ba818f031622c21bac0d31b2a25d41ba864500e201948f58d2f056238d48bc827d06fa3c8406a829111c606a407f83a1021e0534132831706920cdc5624ad5803e48821bece351ded081e30e834d0a52467c0a540d392ea0dd432280710c1a01948f590f5004a25cc1038d2f1c6a0e8406a861d069a00540698511062e1bdc0b38e90840f01941ba864521ea25cc8f5818f007e040c4ba80710c1a037471a820707420d34294892b249606d41be814b08a222bc7f59079097a0202495c103125525d68ee837523d6040c8b5910300ca43d40c792a31a3243144ba83170716485c40c8b9b079125d603290f5254647ac0c781031a32431418b838b17360f0247fce75039206a407289ba91c703fc0288ea4877b166c0d8437d8426086456e437580e2183403288e31a5e353c15883bd1b2a0df4815810f20c200ac01b8375089e11440e487bd01b625d45594375877a0df40879061006e00ac6a78071205636541588d2f11c643d4306806523d60dd43d38ab3064623fc0e480db12eb0aec196862d128f124434348ff831e06a407280ff08f226da1bac3bd06fa043c83080370056353c038902b0dfa36541588d2f11c60dd403291eb21ea063c306894711ba236483c897511fe1ef4559832315aa072406d8e750576037419680810c5a12f43434ad5831e06a423c8ae09567043c37e8727061a18bc26d48ff8fbe1b5441d87858b8214421bed1eb00ca01c447183bd208a3654697837521ea063c3068105071a23fc1e483c10f4e113c0e480db1cea037455987851fde09b41be838502b200640868517247e06c42888ad50a9e2b623c2c06523d6353c87a818f00e218343c24ab3a3d643d4559826d17b52ace6a7818f0d1e2acc26281b291ff236c45088fea08b0ac46a78313062e1bf4815810f20c20c3c186802b006e0eac1b284db0c5e1444252919288db0ac46a78d2f04fa1a2415d86e304d5034e8f581031a5e01940c7802500e211b42888d41003a059c291889d247e483c72d80dd0012034a1decd4f00e201948f590f5031e238c82283bd2056185c61bc025186d41166a7806523d643d40c7802500e20c5c8158617186f01c48f585111a82227471b84a5239d2abe1a685210e6d081e8f5810300ca43d40c7802501ca113c0b281b92482081a471c37500ca47ac87a818f00e2183469791dd05620afc08188e3039e4a9406b80dd125714440b3923e91c747ac0818065031e03940b2923f002a4a8223ec10f06190dd603291eb21ea063c038860d05064a8c6a7847d00ca43d41418d4f23d6063c038860d06ea1e9c3c2c68f098a06cc038914f0a210dd61ba806521ea34bc1418d4f04fe) (q (ReplayFast.packedGroup 6 0x248447d894909421ca43874663a476190c30d80111312375c1ae88fb23ca3f22264d0f50da600c4032803d0992325424b860b0dd115262f9894e800b0fac87a85490a22181416787b323d60c740c580dd0c86019401e861b01a6018455c82310dea2624492887b116a24845428663126224f44808e8b12920aa46d580050f861284387838b06861cc43b48eb69573018487a87b3021e0d747ce9031073e45dc2ff827f01162bc24c4c011001e1b4c30286430c361bd449288b5126224f4745866b12320bcc14182a9071609e2333c6050c8600f430d8a850552198c818839f1bbd198e11881051add152616791eb031603741f5803121ea0b3c032803d23d612948a780610992022c82243eb859e019406991eb07d60a142a480e123d6063c032805b004a00f430d80d3130226ec03d81a9110a072c71b886b0942041428f835d1d4515261428643031e016c012803d0c36037403d8885111238dc44888a10942127468d851f0cc6152491d8ea30cce0d722a4c18f004a152409181250202041480d4663850a063c0d48ab905ba2b1412d80f487d7019407083eb059e47ac0c7861b01a6260450c89bb094a47ac0d481cb1a9e019433182a91d52142c0d8466380b6009401e80ad1a8222540828e0d06ba468c25043eb859e019401e861b01a60fac47d88930942346c28f91eb031e019402d8025007a2e6c4448ea3223a0d721f5d1eb031e0194012888717350b3e03280d31c620fac16780e308c6072c73f42cf80ca0fac8f182cf01a643ea1f5c06501c2019402d91eb004a38c41678643007a186c069866308c6072c4c483eb044938c6167806501a6037471891e321f72a148f180310c8600f430d801100b20e44149827f0bee17fc24b918b09922464252893d0a22181437a89249c630b3c03280d3228a47aa1f5c185228e199c1f5498986d648d411881051a820aa41c884408cc7019402d91eb004a0b3c321803d0c36034c0c4914705520e4433183eb04620414333887306d614cc44a893d16e6346c368844b0fb21a5a1f5c39100b6190c8c5810f06ba491c6c285ff0de218148e1828307d601ec4c489211109199e0128231020a1bdc439887f116a222403d866700f9198e8f5818900ca016c01282cf007a034c33192350462041443590fa8cc701948f58025228e0e44154805b0c8600f430d8521094223ec7068887127a01ec03e90030cc61194718514780b6190c01e861b015a224c6e28887128601ec03e86630d35451602d802501ba190c01e861b01f61b4c23181cb07222a1415492231c624476118810510e52a1601e89191c1202b24c9c231020a249a167ca8523d643d403280d301c2264c50c84a7223a118c4d48a0d06f205bc6a6877313be23bc1678456a23b03840c48d4d1376353c693859f03552a1606e806521ea016c01e861b01a6353407d81cb0722353c13f91c30036007c05688951c1a49e24c9c06500b647ac012803d0c36034c5428da3094a118c0e588fb1206264c493889b020a02b41549222a22708c492d507f9b7e41fa5cdd0f501c2016c8a68b9aa2130a9468b50fb913a3fea874c39f0e0617ec6ec50bf8d9e23f2852c889205f22841d8501b873e4292718c895127a02ac34b81b50fb2111a6b7c6f5002621ea5edc05b004a00ec0c480df17b63ef2553c03b154e3ef261dc05b004a00ec0c480df228a2f6e8c3807c954f22546fe8ecc89870d0c1a5902e8763040c5ed41f99a9e0e4478a40d383f201948f580d3006238c46b7901b217e0aa42618dd90bee194c24b84c701262a9c8728d9b076214442e987b322ee337c64c84eb146d0ec68a784a518760ec462844c3851e01848f5839f074a0e9c18b84c30f6645dc19f8bf6898700c4879806523d6184c28b8497154e024c28390e50b1e366c0e984c2a1cb062c07189baa17f406c1418e3103f22e16369864312322e1449d87b30c0a455a852c313063a491284cc4c70126060c2c7507782ce040c45188af028e0d0c6c28313046d407e3d987b4a03735bc71880d3006207e403291eb00c202540c2901b055209e41c5839f062e3b6c2888167024a227430d8e371b45406e069803100c247ac0fc901b1c613b3e08181211d9e050a6b7ce3101a600c40fc86d323d6407c047808b05ba125c309860b0c2a0c743d986e919ca2bb45f987cf22ee16740c583410b0a1fac28e8d6ea03f037471880d3006207e4032803b23d6407c1548061208a09e41c5839f1db6144425284c8a0bb21ac44e501f81ba38c4069803103f2019401d91eb203e02b402c901ba036411624b86030bee184c13f87b307163b041cf4e3181a60a4c032803b1c62000c06991e3203e3efc05680dd034207e48f5809b203712f480d501f83f237144a189189c63034c8f1803103f247ac718805907220a4c13f85f724da406e48c8b85127a24ec70688cf125e3b0c82e4e318da6190c032803b23d6040c71880dd01c6405e0d08e6980c2406a069c1f90da6190c032803b23d6040c012805b01c212fc718901701a639a4141898124ad405e0128285010a221444689350cda17962f2886a9cd301948f58103007607e432186d3004a016c0708e31097e034c1418da9051201fc13488850dd2266443540d381a6470c00b806d0bee46fa718c0ad1a8237142f589430d3536ee0308d4f222535060568c9190e6) (ReplayFast.packedGroup 6 0x351c0978dbd0f661f545fb41118c321b4c32180a5003e0404140827d07160e7c1d28283051608c437b834b0dd20bd46698cb911a217cc28086651266045c28d40a588c2128c0528201022214440d384d911a235ec368446986aa11a46bc46d18a42474a26cc1110062144408780a504021bdc2308109003e040426c8549054a02647b680551c21152618b90b289b3029410081a702221444230884f0a421b4c67a8cd2834f04442888461021e029410086f70212007c08085210a9223ec6e78e1923d1044623080a50402128c084810f0222252471b87671a8a484c7704111814a08042308109021e0c6c25181010222069c5868d44834f029410084610da2187425584a909460424087801f0062076c7518343034e3b8400088d48223029423086d1095612a4084810f0946007c018811111f6497c6a1800103b63a8c0d3c3431dd2061404e809705ba3964558818b053d04460888109021e0c6c05282010dee04046e78ee105e61cbc26c4111814a080423086d10c3a0424087831b0dee128c086811119e2474c47d8d7b1c1a373c48f895d127a3b842b6850b0ad20d0c75187eb03be076c26a8cd5034e1cb63968cd899e30424087831b02021524586c8fb1b9e42023f5c76b0e661c4440b8cf08da30424087831b014a080437b846102021db4290854911f6373c48f86d089b3136478e471ba3aa3b82368cf1d05e613663028296834f1f643f58ecb0b1e192470940a5834e02940878151029e147c23084a30222042408091d31c6e24442af85370b52186428f84a309b204ac7588d9b088a08a41c581a1062e412226cc5b30a6e157a052c1a702a2147c23084a30222042408785330a6a186c26c80a50bf61904368875f0fb21fc48e98e0d127a3642368c0a50bf6069c30d853302a2147c23084a30222042400f87690da2167c28e917f213e432448846d18c7a00c404b833780aa12b2052c10f0212044423081a70a6614d426c81510462029430185f51c42184c6f486430c56252478e918f0ed21fc43af40a5821e04240888461034e14cc29a84d90c6e053c28f810d0c021d2c018861b0946007c00e84ad0932096c13280551c6e383404b8911127a167c758851d0342213c18b8337241a384c58689f90e4a029448c871a89b3007c01885ff0bf21d443a086f9063614742ba859f0b26167404b805509a212b412e82670c760cf442f86870da22fca0d3cdbb0c461ffc299814f0a3e118400f81a723da0b247198e11095a1b1431e85ff2115069e6dd86230a6a14cc0a7851f08c2128c0888109021e040447d8e371b9e247c4888e7f1d62069c37c85170c02193c26c41a78a3a43c40d385931bbd39fe30185f90c26422c3b48f1c9b7711846dd855e9c631c5473287a70f5611943fa88629b770424230814f1b7624440a8851f094604ac7588fdc9c330c5c8774dbb9b7611826efc463045136ee71b851f0a93128c8734461821e0424080803121ea125c30185f50bee17e43098de9063611846ef81510a92422c70c8dbb129138663898e650e2a1dac3b684650f4e1fd42ae88628a9343d411886430a9214cc3af862b1c321fc22a4c643063608c430c85490c32190c11887131cca1c543b5876d0f4e11942ae886310d224943ec86cf209d377e084810f0062125c309831b0bea17dc6f4860321ea08c408082010c3a377c32189250c5617cc49e894911a21c4c178872d1d95377e084810f063643d400f81011b76252473291e89b771d9c84044618212043c01884970c260c6c2fa85f71bd2182c30190f5046204043b48f1d12921d9c179838b08c2080430e89210c863caa230c1010212043c18d87691e3a25243b382f106860bcc1c58231029e15842ad90f11b761d1c22284610f2a11926ddc78b0f221fd4230455b8c8618aa100c10f046204241b58031040243d424b86030bea17dc2fc86131bd23ad46fd831b0ed21ffc389861b0c861522100c1110212043c00f810106d600c42518d0f036a076c0e589230402188c3ff8dfb0df215b428e859f013a025c16e90ae84031da401e84a31a8623ec4818e37113e226c48289111b762dcc3ba816d06363b5c092855b000608040554dbb8946038c792492386d63e243b087d90ffe186c6a18e0d127a248c4b38e21217e1a72491c643124536ae2638e870b1d35be30d8d431bda1a8243fc231020e21fa6b4cd431bda1a725cdc6451d092ae6032800523d62ae487a803d0556009402d8af11126264c700927d004a00f41558af11b8a250c44a8dfd020649ec0c481e09573019401e800505562ae4598d0f515e3016c6b44ab99b8a250c7109270950b0e5480a498980b243aa394c89f0251199e6df8dba8cc744f447d44c98dfa40c21f5cd4f1a9a470a003c86b254d00161f582cf000a034c00381cb0992144491d86f321ea18143d991eb063a190c01890f30c361b4c33186670462252c49284e1126219a2333c061039600c4087835d1f3a40c41cf8fc90bfe17e4383827f0a62426424b46638f6628dc51987cf10aa214c11644c9a1ea019430d84a51b4628645988e0d014a24f448c4007a1ea001c28585110f6601948f580e321ca28dc0d6858d22ed001e03280e3094a2862002c3eb21ea190c1678065007a186c06991eb01ba001407986d300c21324252851124760c743d986050de6198c33380071bae)))) (q (q (ReplayFast.packedGroup 6 0x36dc1fec11305e9044615580ae81b306fc01d91df0286059c6ac4057814a007c01890f5092e180c309805701b204443218501013a025c14180dd07fa06fc15580af0526224c3d9892f0da619aa1fec01f0062125c30980570a02025c08880d921ea029403286d3025e0ff2280c4fd1ea604b21fece59017e06e40b48a68822300c424b861321ea007c080801d0222356409685008223036402b803109fa125c30990f5014a007c28e81670ae615e42cf85930b3a027404b83fd037e07b4530865b02222d3a32dc4dd02222ce229dcb4b167a137459a43fd9cb206e445440d980ae00c427e84970c2643d4052801f0202043c084851d0b3e027406c87eb0525036694190f480af00c424b86130bee17d430190f5014a040428980570c86036408782311bd20c6c30d88b51d1608e408982f281b3015c01884970c26029400f80d900e206fc1558031092e184c03890f50da604bc48c8c951972250c270889881b3007405290f50062125c2fa86130a26015c297803f0c36190c2fc85f70c06007c06c851f0da6135434c8e59012e02640c281a105061ecc6968b850cd644941fe40d98062144c052801d21ea125c30980570a5e00fc30d84a1120622cc94a88fb11b2007c939923d09aa036420b840b1cb21ecc6968d63078514be3f0852924e5015e0188513092e184c2fb85f50c0643d400f810100ae043c1188de906361fac08982f31d823a2c3d5852f0c3a22d432e865b05263e045b483d7013914be2fc85f51f71044e1c58f8080af00c428584fd092e184c2fc85f521ea029429d811300ae0d0c1a6872d0ac214bc3af87ed0fee1eac3e686650a551cb628590f5006242d46fd87ab0fee1ff43e6858f0ccb43cc26686af037e07b436b8b5480af14ec332801f0062026404b81130a26142c24b860b0c2a184c87a80a5003a0a4c3d98d2d035a1cb48bb87cf0f3a15fc2e98c131bce07b402b88cd08ea08b2396c72d05f227f45f484e117dd1cb65018c1f09c2305a332c0310a76125c30985f721ea007c00e8665011609fc17e830307560e548bb87b31a5a2f5a332c0dd0062144c29d803f092e182c30a86130bf217dc2fa80a5003e0274332816503723bcc72d88bd0526113c7e3466585ba037487a801f003a396407882930f6634b433288950582376417e8303075645dc5eb4665837e00fc0808dfd129a052c4b486650a3e0d4c3b1453b8062125c30990f5003e040410085018fd64282052c031014a1cb406987ff0a02188c29d8a9d1a8e184c37c84971bf61d74251851106861da429181671bf241a2396c501014a00fc06985290c3a1fec58684a3093e23ec4818e371166244466a8d47010e144483481670e5a155a66acdcf003e04048f490f122a92c3629d80d30062125c3098a9d803e0404427c84f23d1200e37987ab0ed61c344a48955033245523fdc61d014a14a429d80d300621f643fa87fb10062a7424b86030c261bcc3d5876b1c36486254ec61d0a5200fc00f801d0946127c6bd895d03ea48648108087151b193c7094501953a157c54e85010a76034c052801f0062125c28886030bea17dc2fc85130aba15845868a8d0a812c3628991211bd20c6c8468e311bde3b8254ec0d30a02029429e85390b62479a546c5a722a9235600f801d2379213e8aa87eb8c0a39946f790f08ccb181400f801d0f6634b438b453b814a007c01886671e22080627e8173022e04b2069c0a50062034c87a84a309fa080429d8513007e497c47d8dcf0cca199a368cd4908ca0fc2332c01f02021bd408b854902e63c9a29dc20101a6029400f853b0cca04b4750466589fa3c6229dc0d30ccd080606984fd014a00c46a38667003e045c0b98f1083330d2c37b873882231ecc14940d38222007c09786d3014a00c428984d901a6125c28584d50bea17e41008165033215742b585ab0bb22a742948f7c89b300fc30d812f0da6190c251849d11f6383449e89190f860aa43ec855f0a2215b430284d9214e146e6eb86f520a11366118899d0a5243a2100c01f003a4022088c111003e04bc36980a509b208040b485c31e7e2a8226cc01f025e059c26c412f80621184097860b092d13663698a8d09fa11ac28e85730aea1342235c84f0f69080608884d51bc106665468aa109ba2a22088c6d3014a007c0188005025e04440cc81cf03cb05a45494199822200c400f8005025e1b4c3218a9302f2029400e852319a616d40f285010a76007c01881671ab2351c0cc86f50c0a027404b8283034e086c66d82010b8215343a38e390f4e3a0c28d4111814a148c08882a9247908066c387f110cd0446018801f000a0444097c63b08c1044627e8111003a007c06d80a50a461b4c6698b45177206dc74f91e3034e08043f88df3088e0e941d38117025d08062e087af19b633942d48fd0834f366c11185c119b5044600e801f01b6029401d8523000a1b4c3218101006218640d38111127a24ec6fe8e6108c2334c5dc89991bae140429d91e31a8e145c2bf820102ce11aa230c6e905be0b9404c420189fa1864291864319a626646eb853b1a8e169c2d9839f088d069e291863b19a613f429e4111803a007c06d8ecb0fb2357480180a50076148c36981010222194c0978167034e0e7c13c84470516366c37481b71689069e1a58dbd028e37444ba412f8062007c00e8d590a32) (ReplayFast.packedGroup 6 0x15b431e87e3095a015450180870ada18f4256805500a6013c3f185c10b86121453089c509c6297c51e4a618b82170c27784e51982297e42d822f045a14042dc8021096e134c0624a03945e13942428cb4938b121451147e3938a15b43b484a30aa2244471b863d095a47b402a848514762a6c65f816d02ce139c3f18cd1093233bc30d86b2938b15b43b484a30aa2244471b863d16da12b48f685430212058402a80e5147526961a38db68e6f35f439b486d9ca621b2486c73f0c0122661a181b5026e3a8a15ac6dd0c8a188c3ff82b490db0e7c22147c58de61f8439947639c52008425984ca8e57185c30c8f728d33118c222465b8c3612822d3ced5024913f68f6803d23350c0627d89650ae614e217ec7c50b1d0be60458f44840318746bf4173807e3bcc763929b1c95045e0d0890c820306140c5890c814b1bd432d408b80ae128c052801f020200c424580d90a26142c288808b021e043408b8173013a0a4c3f58dbe82e71bd418d817f05e61d9c46b818502e60a0c1498d610fd61b6c32288f882e705fc0b9809882ff0e2c1c6912c82e71bd418d818502e6037417988d111a621e44528129000605fc05580ad0376106c15481a110da3bda0bfce59035a41b20b9c001007a04a46ed8fe8822f0c6c37a92831e2e0bcc4688d7b24be00047e28dbf1eb1022e02b84a3014a007c018803f022e06fc04582ab1132037417e80988117040405280570946036408b817f037e144c2d381650abe15b428884ab0952122c00f803102e6022c04e86231ee638041a3831b1d4221b4149417f92d238b46a2408b81e6007c00e8031011608040d082131a5a05fc18082f9040e0d342948b1a840f188c75a417f961e08f409d852906a62c220b9c05701b2045c05281bf0a26169c0b2855f0ad215b4288848b003e00740188097013205cc10081a11a5a05fc103822d060e2c444e284e516150c1e11a8ac8840f05cc0f68699042a16ec103830709ca32f462b840b176505fe0df817f03da1a642dd8207060e13942778cbb197a32d465c872b0d4e1ab46aa430799a22fc409d82f91845081e51789f902760be44ff417f82fe273c5a184e5167505fe35c86bf1aaa18041a68529060e2c6a08bc0d90a26169c0b28057007e142c24584fd0946007c00e803102fe396408b8099040e39d406882a905fa133426786b90d7e34e46944207803e00c406c85130b4e059472c8099012e13f40bf811700ae00fc2af856d095612a4285848b0946029400e81d1042a081c06a82a91c6a0bf692f8e0d127a24646df4207836a007c08080cf040e38043b18eaf0c02189c145828f1dca0a041a982fd07111d8e2668a8a840f00fc10345a780ae036401f855f0ada1444285851309fa128c052801f0202007401885a714061d8c0bc85b9017e04d404b8185034234b4092889d1c6e396c92f85e3213613342c747639406169c02b80d9007e157c2b4856d0a2212a4289848b0946029400f801d00621d8c72c8097013208b40c281a1050611346968125113a228471b88db24be35dc1e04763837225e45328a6114ce14a427284e31c021d8c4d28a69013e03ac06086e91e72297a501c5a7014a0074501920d0372298a501c5a700ae036401f855f0ada1444285851309fa128c052801f020200740188179022e280c09a8e59012e06140d08d2d024a227471b8e5b24be178c5468a8ba13634a2501c03f03a216ec3b1861d0a52467c7634763807e38043b0875d0686188c7798e2d24bd169e02b80d90abe15a42b68513091613f425180a5037e1d8c29485a714c62a2c548817903da139408b85bb113238043b286230c01169e0df84d50c461a645308a6709c629a43528d55022e169c454c58b09a51d8e0df8a65151e1a660bc826f8b7207b206cc0570916128c052801f020200740188699012e02640c2812d0a021d8c291820102ce1bf413780d9115e22ac6bd889f024622a47b98617239d22a60df82ab1bfd09be00f80310d32025c09680a500ae02643b18201003a148c28080870916128c06a8e75036a09bc6e68617007e467c69a47638a02021c2cf812d02e61d8c45881ad05251d8e0878501025a061424584a302021d8c37c90a305060aac6a188fb1b9e23641498dbf1a4a0c5c56c864305da101c6b74763821e1bdc3b188d104720a4a3b1c4a31af6351234cc4fd0d3204243b188a90a3a15cc2ba859314052a764a4880894070424087805700aa0c6c26984ad04ba099c31d833d17e22fcc2718bea91531d8c34c805700aa122c25180a5010e22a437c84ad0c6218f431d86371c0e19047b986f91ade1f647a781510ebd22a6087805501ba128c08088a90dee0d24290861d007a35146bf88fb0832373c4c248a9821e1bdc1a480871152148430e803d095a35fc318863b0fb238f21fec6f7069208e41fe48a98dee0d2408886190fc222544948db29133350c70781108ff7015407e826309591d8e34c8109021e015c02a84fd1cb205b42e187fb010e1d8c0ee8f3b15211fee2e1816d0a3a0c6c2c984ad04ba099c19e8a708ec7396434c805700aa122c043810902da015c00e8f21095a18ec47e86d315251cb677086f506361044179469980ae128c05281010a461a6472c81b902d2170c2a989111cb600fc0a14699803a148c08080a50062007c06c8665915e19766bd91ec8cb7)) (q (ReplayFast.packedGroup 6 0x225446782930fc6441a441c61d1bad219637a817f0fcb041417947e3889e11341ca87e306360c4c0d283f68fc70e2c1ca86f505de0e6c1a18349068e07a491747b18376038c07d87b103d205c42c584d323d606244dd47b1939e134c32784af139a12fc36d87188f5315a43d485bf0ba6171c3d8807109a212bc87a861b089e1f9406e8efb250605cc49e87e282e737f40188e7b092e17d40b947e58da6186c02e87e50f8624f44a18dfd1eee13dc018808b24da17d4289817300891f9622687d90fc21dec09788608f6301c422780e50c36134425a84af0f621b4c25f84f7120a24e43f1c91908161f0a3d8ce2120391ea62e9844f055602c444d89450e3d1d3e25f84f68e3f135448c8ab88e3717d42fc875c8e33130434ace210d0d19d6697827e8b6b39cc190830e8aa3187401f8529093e38b488d45378376038c01e8d451206226c0578dad0a1b0aa403086510a19140630e803f0a520d34885873c89ff03f416b82e50d9112ee227818b15b10c0627f85370df1014e2b687e30976014c28085a916ee0c02280c4bb0ada014c0b385010aa217045484551897615b402987e3060314f41808774897306140c7837b88e608a219bc4bb00a6040c2b6876909464044489889f1ff618f4584848505f1014e25d863d0ada1f8c584850100a609dc19b926702da170c0c480e5135a268c2d48e7c866f15b425d805302da128c3b485c30ab247cc48842778ada18f419b418188e608aa0a7c31705e5014e25d856d0c7a1f8c58485010ed2128c0c0874f095a096c132805300aa09dc8f68e37122244c48f68e3712221da484f814e84ef07244458e74829f1d3c3ba814f14d1060634a8675097615b43f187690946184c24685070a2e1c7c38c837b090a060438d85b5071a18f423982770aa212e22dac3490dee04144c28e8b12c21cac39c44b987160fcc0cb8d570c0109de2da87a88303184c31e8b09021e0c3c23e802103020e040aa908304ee0e6423987b109721ea42c747b18c7a15443d4c4ad0b52015411642778302184c31e8b091e8a09dc138818f03621a3c14284bf156d1d2e012818f01c201f238dc34923fe257c43e812a8d2b19d425d856d0c7a1f8c58487690f223e6c12f8265070e1a540ac81c90c7a2c244b2848d0b26167c11780f91c511a56379810f1a6e0c6c1a487670e36252471346758ada1f8c34a86748973008425c86008e83145c2ea46758c7a12b429b826500aa16a484186748d2b13ec3f1467583963fc22a8c5370e9514fe1898975065d14f629f853c897702f46a3445984e60082199c26b05420ccc11e40bd8c7a15b405e8b0b0f210d163f08a3885a3181489a40bd891602f213ac7b7073a1e92061c06d097502f62b680bd0b862c3c54787e30e961d3c3a0863d16121da430080c304ea11cc19b8a6a84eb1bd401a8319066e19046a786510c0a1b4c3d9870f129e24cc0c9c66b221a19a2061c0351ce60c4413b8d58817b2c3c3be8a8f0fc61d1c3a787410a02030c426885b04ea064c05e424b8cea19e430041938632337c6318bf107722dd45c7416b857e35e205ec0bd151615b43f185010c7a1d043a78747151e2c3c061885b04ea308c1a3816b02d22a420b5ca6b1cba067c02a82e509f63c242da81c701f21ba428c8d651e5239ac031858e817b15b43f1874f15162a3c28087410e961d1c58780c3109a216c13a816b0dea480c370855119be064c1a38e79185e3d04605840b08022e7c8e280bc83271ec43d4819282d70d140b58a7683270b443f28aa518ea05a41258a6b1cba23cc02a8f0915f2220c0c942d192de25c444188f5049629fc0b48a6b1cba01547848adf032703e40c9424b849611640b482cd05a229bc4d690af059115463d98c2d068e479a13ace730622308c6708c63080e0e7a061ca8f15161f8c3a3874b0e9e1d0431e856d006a2c2428085511ce60c4454882751846338466d8d59026e1a540c08b43176e16d421d81ed018509d636482751d091546547850115222c3c5478a8b0fc61d1c2b68769094605a437a85511222244c3b3891f1622219418c8bff0e22366c85c4b118dea1814732870d08e642e2587c63d0ada2c363ca8b0b84ca12b2584c04f09592b262438e21097e1ecc14282a717152a6e37a810705e62ffc6914a8f8fc616a45458e670ad92a2e3f1874f0c7a15b401a8109095a013c534c159036a3a9401e91ed1206226c7af8e2894c3170c4e2c0e3146114063f1856d0c7a1da42518087095a096c132804f00a601543c8874f14c229a428089c502123cc40ac45018a022db471190228a033a940a7c10f029e0c6c19e85010b8605b453845018a02089a534c5b1007a47b426988fb0b0612dc25785390042022c084810f14cf016c531c025132529863f1863d0ada021c25682650f221d3c3a0804f0ed2128c2df8a610b7e298c2a88911122638dc48f8b6d0932177c2f487131e3a0c4c18e905894c716c44e2810902b23cec0e449c58b62399a3f1c56d0c7a1da425187e30b7e271404385ab095a0994029879114c6299c8ca8f3b0a85299e2a88911122638dc48f8b6d093240ec2ef8f1c94c71f8c2b685bf0ed2128c530d1ed14bf38dc74649c58ada18f419b89c4947b37d43774a03833a3d924e2c7e30ada18f4256826104ca28bc2428cb509ce334c42c86ef0dda1e4c3ca83a08fc7) (q (ReplayFast.packedGroup 6 0x42d432c8e530c1618542fb85f50062022c289806304161fd42e385d30b9a1b14888885d0dc2134c2c584b700420124021826b156234741c48443012e06b41eb4731912a233c4a5465982ca196444a8dfd1d9a397c398872f155519660db80e3109e0aa405741eb841619644488767007a174c071806303d606dc05785110552230a0f5c7b70cb2224401e85d301c6144c03185cd03d60624012805b01f62bc44b28d1b12fe26e4154886b03520414232922283d7018c10585130cb215ac3b381eb1297394c6f190971ab91ede32c87671c6e157428980630416128c2b78d451ee2188c8568f8911ee3b8232cc5d301c616fc482894b0ba6144c0718885121e16fc482820b09ee018c3fa865908ca1b3c2e380311346125c2b5850310c21edc6d5805f23d1268e3fa8e530cbf17d432f465981c6221448787f511ae062c32c48b58c0a144232fc5f70d8919663678f871ca619446f180610d8a09f411883170dee041470c8fad0c2e0a0c1e48e8b0cb2197c45a494b894613ca487c189004a3f8a472c51f0932126c30e803f0a6523160c2809491873efc7de800f1bc643c46ae484f9f7e3ef40078059109e3bda105c51300c6082c26a85690009082e10580630b8e15a400284d1096a4302105c0630b8e230c4728569000a231426a80150032076c10548e59186144418e80630b8e174c2e686030bf2388432187b311ca0014251856f03d6252c81848e58f661b4c0c584d10b12162c25784b70faa06b45748afb097e04ba461c5d302ca062c28880630b8e173446188e51c421ecc487800509a216242c59177035a2972487ce210c8600fc2e981650206062c288831d0c36018c25185630ade497c47d90f90fe21c6a472c0630b8e15a4462c0050ff2125a461c18b063a00ac018803701ca06a452a89a324fe0d02249cd290c02124c01047a592ce02ba2a8c77b03d50fb6082854882171bf4085406380c61442106c20d201622f214dc1030aa105ce6e788e5084d03a679c87e10d3a353c6df920880e30c741e040638a2605cc07480630ad2174c038864521ea03940c4829b1aee0c744b9929d07810a6e0388e2102e60a6a105c55d02b501c628980e902e6018c2e985bf00e2082c83643998c9a1fa43db870507321e92105cd7703160c743d98e3f0786235c46f8767118a219473d81b902ca082a038c5130ad203a40388173099a018c2e985cd0b7e03940c484cb097e019c70f9079118608341f6884b13b206a448749d995d626e421080c1157d243e1f283d1171a10645b843ed9c3e019c25f818901ca2b6c04881a907da243a0cdc3cf0d1105ce28981730b7e17342e985c70ad2018c074819b00e213442c584b521ea03940c481ab0aba230452b89b702ca02fc82648c190ba215c38c41738b7e174c2e3856900c603a40cd807109a212bc25a84b70a26186c32186d30c0a05cc34b869b1a66105c45f828303160c743d983c10e9f44943354173927a250c0b98f7701ca1d3a45fc2a91ef5108e34b841d0d35066e0cd8512881f0d0c1a383491b2a14cc55a419b8846066c46992831181066e082831b0dea1cb411c8ee105e6103c0cd80e5117d230646290f501ca364a211c10506361bd421182a91a5e2304179876711ae4a0c6a78d331fca0a0c25d48c1a5063c5a211c10506361bd44608423117e0e34072819a918305946ca810500e206d439688d11b9e24fc47288c112e210943f0853309a2056c5b392830b12160c00c922492e305941a183492461230620c869d1a5e1b4c78b48bf820a0c6c37a8423071a066c69781891e2e083425f86d31186242c27b442388463fb4179419b82264a0c6a740e980c615a42e985bf01c606ec0cd82ab0162224445e820d055602c444d89450e3e062c26a80e890a70c6474d90f0833716fc2e980630336144a214c03b23bd108e211842906860d1c1a487d90ef6418a0cdc1bb01c600f4090819b112a224446788bd041a062408f818b10ca1ea63288401872a3e020cdc1bb01c636b4057806103360aa4328828103163bdc13e838b041a1ecc1419167117d04860dd80e3041e22f44608891114236b4055819b001e000c0c5831d0241018e2e9844f0f52100442980628337038c0dd850d015d018e3db85690b8e173401884970bee140c0cd858f00c625be149809d07be3e020cdc05f03364282429c401006212f428984010ba6113c3d48d490c0a21043db87a70ad2171c2e685bf1d0e214c03280e312de14340588503112a163c6fe89711cbe05942038a9892e3066c02f80650526043404a84ff00861d8a4b7c6d30c8619a44afcf0b09ed214e2e384d30b8e134483644018ba6113c3d48d491082214c2b485c70b9a257c28984bf01ca113c226896512de25c420080bf018202d455683df07da09e2200c4bf144e26e451686d307be0fb4200806713b125c607281bb01f6273486a8171137125be072806501f628824b2c0e50996162c25781ab00ca03ec4dd495f8ba6062428947b19826194471a91f48f53174c227844d0ad2171c2df87a90f62257c072896f121e387c289490f897e22144478767121e13dc3678965028235dc1a489851dc2041c8b4496f889e44ca4b2c77b0fda21824afc5d30b8e15a43d487b1089e41b24a7c55d0eb923d637a87e586361f923f1c4bd011600c40e28f568f63113c3d8850d0162) (ReplayFast.packedGroup 6 0x15a401e8981143226a4253817509fe05be10b82210362273c506837902de1dcc47784571a820414460851088af10241668456918300bc2b5855d146a229e751876b06c913fe4d48981005e26ec2b58511023628d400989271a821dac4698893247602ac20d872d06ca27fa0bac06313522604289803d005e070c4e78175137615ac2ae8511023628d4751889900261dac1b2817791a63b820bac221032e05dc0ba8a0d08a2454a0c1c0e101f606244dd8599035616042ec405f841600bc3db850b0a221b5c3d5805f01c617642bf85ad0f9a339451b82e509fe09a4377405f8ad2082c0318513114e2304017850b0a221edc3e685c90f5622d42ae856b0a0633a46d5876b0386017c086819503063a8c1c58ec106c92306105802f0f6e14443d5864d0aba15ac84d876b19d21f3c3ce8f80914f172401787b70a221eac36b850b00622a3424b85f50bee182c2b5855d0a06229c84d876b19d2338c3cc90f70ddd229e3d586d70f9a163c672805f032a28f2105c5690a26018c01e802f0b56134c2c48575095e12dc2ec88c100621edc2888497116a1eac3e686150c161574453821b01e603c47518ab10416136a460c02f0b56134c2ba85d9096e12d42c1858b0b1216fc02d802501c2230425f86d709ee24144838891110e2bc48d9807e918300bc912801500321574288815b02be06d40e5834301562254449892913260d9430e86f320e9229e01787ab0dae025c04c821703423a8c18e81191f8230022e9c3651c02081a2b7c7ff17d90f5e1ae8f9c80c7018c28943bf820e0d2c0a542fb9c6e1c0a031c56f00c600bc2b5855d0a221dac17d88a70b7e0f5c54f811f01c22bd410f8a3e85f7018c29482fb0ad61574031802f0a221dac2b7805b004a00f40818a9f133e04dc49380e1112602aa17dc5d30ad61574031802f0a221dac2b7805b004a0efc4538bfb05f6309a453c52900c50efe18d83be909f128c24f47b78ad243d22f8c17d03d9171e02d85c70e960a1490f45d38ade174c3db8889109e171c2f891e88b8f009402d818f0b8d17c62e9856f00c600f400f806d098617c243ac4bf243d17c6012805b020600bc2df861d0a521c0c1eb88fb1af61724493895d09a617c439c89970ed6158c61b484f8f6e22542e9856f004a016c031803d05061c0c47d899301c20e7c160865104f51ede0318e0d0e051e961a582f48e0718748dd45d380c615bc08185cd8b9a06fc02d803d112a3d0a2e3c0e100f515be08180630ade171c2e6cdfd12d1171e031834d037e00bc3ee88e70b8e1144286842d02fe1ea22e3c42b084e0aa41c58de68adf15a4031802f0c3a14a487a8511116a0184401449f8c3a14a424f454980b247a2193c343068e0c9a1ebc0df036e05940c488751d99082648f8714838f0b5424040638ad200bc03186d7007a16fc0e384bf00b6038427b89051212224405581bf03b208c4083820887471de468942098a26009443941c7805e018c28887ab0a16157436b856b0a26140c84d87cd038e16ac10485d924da1c6c3ff86af037e32b45aa84e10436292a0e3c0310a1600bc8798cd7152e059409c85c9168e163c10e81c70436085c02f8c69012a11441494209805e142c288856b21361f343d580310dae16ac7568208841705fc7604209892e331c357871a829f394c77b40638a26040c031814f0ad217240ec90f501c2016c012855d04620ad43ff86450c4600f44c98d4111260aa40558dc30d8a06d426986d9089216242c58583244a00ac01b856b04d60da43b041d98ffe188c48b85650e05053e01e856900e606fc3228623068e43d46a980e11dc2369c090c0ab015e016c6e08f9880c700f401785bf01c606dc0b2806308a6083c45e8e5b1de63b341a183470a3e380410381210ef1018e01e87ff036e038c0318fbd0f49018e0b281b701c616fc44a88911bfa22f47668e5f0412147c1a181890ec215bc87a402f80c6082c0ec86db1f0e076428980630416174c017814f020a08c401e80e30db619141d18189004a388402d91d712390e8e37b81050db61fd414e88fb1b9e15246b690f4829f082c017803d0ba6076428980630b8e053c1ae8de301c61b6c32287f503120094710805b123a22144488af11a360aa46bc8f331182134a14ecd4503d7128c87a414f8a522a9c6f1402f8416076436d86450a26018c3fa85c70ba6173416491030c3a197c36284cd0bfa00bc1d18d292072040c0b2803f0a52198447d890311b222cc0a388a7068635e4225830d089a119442b838b0626062c74b8d98805f0b243fa81050dee00bc0f581db0f6e0d0c6bc844b08ca0e2c0a741eb8c3a0594294905301cf38b4330402f8fea1b6c164865f0c3a23446bd81eb2376017432287f50db60b24362861f0c4a197c0ed846920ce039c075829d04d63d546cc802f047a0cec3de41eb8ece235c46890790c8a03940c4924d182625cc18b838b010212f447c41d98a26018c10585d30aba07ac0ec83d711721bdc32cc6590a211ede08282f105ea0c5c1c58465088d1966082831b249a304c0c58e3f0f660e2c94443d78c3a05942948661120622cc829914083b3082c0f5856900ca133403182c90aba1fd42e385cd0ef6188c85a909b0eca1f1c380858f10ba07641d2844683d715a40f584bf097a082c01e85d30aba144c03187f50f6a49b42fa85f90ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3654072817303120d0c10680db82b6007c46a80db058e0dc2106c1b503b61f742298d770419173e2b1805f1b2a00bc2a1879703ba14642ec43938a2604143b9805f0392173c26685ab03b21bdc30e8117005e157428885031d462d9c3b5831b0686163c1788f4d1d16258439a880d0fb20b241c985c68acb121c300452d85c212020ecc1d90c46045c02f802f182614b43e385650b2e1e743e987d107411f1e3288d2f1c6a09f46ca80650d8e45e406a82df0cf3015407f45658a5a194402f8d2f1c6a09f40ec86230266045c01785ab0aca0a4415886790f8e114423d881f0f5a144240fc3a1107620fc5f24679856219446978e3504fa0a4431186790db2433c2998b67103d20fe5ba834120bd20ee18e831920bd207e30087010dfe12ac01592248acb1ebc2b286c505be1bbc12e82a68a5b017c609838b0ca238d40ec8117005e05043a785110dea0d3c8b4892d063604142964565899a1abc36b84bf198e149e2ca84ca83b3157408b805f005e14440ec81070dea149c2b283471aee0bd44688933069e200e3228a728e9f34bc7f245c7839e3ffa2b2c52700be4932293c51103b2041c08b805f005e1eb46bb806706321bd4179876711ae0f240c7851289ff0c646bb8bff1d323582249c7ad15c24464569434f8dae019c1a741d99c0207642888623022e017c01785690ad601943ae86b502820d566bb89730a26081e0128103063a063c8258d608267045c02f813300c6173c2e4856906aa0a7c2ae85110f0201942668207068e144c7a685030d86304a14fc533053d0d5602f856900c604cc017861d0dee14443b583970392124c28f8354892701943b5839703921bdc30e849312ba255c6bd8dcf0942002c289831b1dc20bcc1a183490716119c7eb449383921dac12c826704ca097c406873305922ac423387d91af10e5e30e85290cc235f40cc43558a863a8c18d810506860d541788e6d20e90d3e25f86050f5619c214fc1c906b23a8a0b9cd951d46347c0da81db1aee114c0b9413380c6144c08b805f005e15ac2ae851102661dac379861d21c62a7c14f8af5042e41345a4803f026e480461387dd069d0a7e08f818f063e2fea08bc11700c7017c017856900ca16ac03142239afa1ce2103c7ff06ae1d8208bc569022d04ce12c826704ca097c7008353040d045e02f8e590b92173c02e802f00ca171c266811704be099c12c8511053e188c3c0849300621edc04a80970dae22d43d58283097a19c44968e3709fe088c73d8e0106a6081c3af851f0fee1984694852b02660e5a27fc1cf08ce0892249c1170a22099c12f805f1cb200bc0d087b70f5a1b5c71f87cf0dde32b45ca8a4b01261384663429f8a22045c02f8e5900ba00bc30e84ff0ed61bcc0e7906708ce14a411287b70cc206740d088b50f5623ec18e9004822f14443db874f00be396401786d7116a1eac29385e7022e073c0ec82991c7e430c33542998342406208bc52700be01943a78031005e1b5c31185c71cb217242e7805d044604cc0d08117012a0a7c14c84931006159440f48039c02253a249ce010c4613343fb86b5013e124c0238df08a4f017c40182230a4e39ea40fce010eba37ec3bf83529007017c3a7802f0f5648ec3ff81d9020e41b42898e3f0f9e3eb418b90f10676214c3b38c0716d6207c54e474f80be396402e802f0c3a1edc45a851109fe419c29488028b8f39648c141338f56179c2ef8d771c7e1d3c099452780be00fc11184ff1c02188c01785bf006241b42e384510f5a149c3ec88d711c238dc4be84a10a3e1edc3ae86d70ed220fa3b9c5ab00c600ba2e3c05f006200bc836852708a21eb42e3452780be35dc111802f0a4e04ca2e3c02f0b7e23844be883b0dae1eda099c7ad08a235841e38313063a061473981328a4f017c71f87b689ff00bc30e87dd0de613fc01f8529069a35fa27fc22300be39ea253c3191ac1115e32286c48447088c289805f0a2235dc37a8347020e0bd43b388d7005e0c6c3db906d1c7e3582111c5110dea088c18d821b0ece252401787b7062b1eac30287148447017c688421f8fba261473681f482e70d243ee81731309086e18d8864841719447cf41c18dfa14cc3bc8365040d061e018808b004105d604e821f013105be0828e1880c7164c2ec405f8ad2018c289803d005e082c02f805b004a03840c185cf02ea16340c38981143226a427f84a702dd061e0ba858d0b121614031802f0a26082c02f81830b92173c070802500b615a401e821f0436088c08d8457030e070408790dd0c3a0c54493886b1a8223ec44282a90942488400a801b0b8e416a18ac10f132245741d583ff131d05d6017851300c6082c02f81830b920384012805b007a05d410f821b0446046c18a84578156262c648431581c2009402d803d030e070408790dd0c3a0c5428f84a111f6240c493889b13222bc4204915c862b43740878ea302b60d740218d7303ce362c36441c18462264c00988fb11a6070491d872d0a21070630e84a10a3e226491b4187804a016c4c38a7d14b2004c4938d41031e061c46988fb0552102491d92230c3a1bdc250851f0a4e3a8c0e0834311760bc4479831508ad046e10d802f020a046c2b5855d0a22229c54a411b820a086c10f802f023615ac2ae8511114e2bba0bac063005e144c105805f0306173c070802500b6) (ReplayFast.packedGroup 6 0x380486f874f04c2096c13780730c1e39cc01484870c463dcc893911f0ca21ecc24787ed0d8a15ac22c827d00c20a140708ac916ca2e1c5368b9913c6102c048854f0842216c10c8b5888b300a412d8261054e09c40ce84588c1f194413d82a71bcd15ae700884d0eba1d7c2b58364891f1ecc228847b0f9e183a243c0411d4909be0398e010c463dcc3a7802904de0674030845981e2123c04b426f8e9e116471a8e010c463dcc12d826121be0a9c142826f090e47aa137c6230ca240ac70090df050a1d3c12d8261054e38d41548603224e39cc3d98519114e0c4c18783a904dd11660148e7306ca010c22c8dc6914f016c01d81bf01662254449894d125e165638a84bf1a7909be3d98e01061e0c341d583650faa06fc1378b00890f121c02a84bf01c22772295c27f07560ea429542739c6a0af41598e01223e39cc4668595064200cc139830d0042012c1b2474fa23e188c2ae82b30ca20af4270455d8aba188c4a0460f8ee231f47b986350f29176631186db2195157670090df224e447c311865100e63dcc3d986150c161764867859509c20d4c1d58249008e06fc2898523095a129428491771946054c2ae45d99c02188c7b9860b21be01cc3d99127223e194412785b51dca1f3c22882850a261dc43ca8c7d05b62e5a2dac6230fda1b8436245959c02371c1b185b48b270c645ba8bde8ad743fc8bb4569a3d618ec742455d8f6645dc59c453f850a3e62270cdf11aa9127e73986fd065e0c3a249c91f1b9e0c4c29f89750c0a1db43798e170f661c3a233c651119a1b3210ec03f093d085e0178467045904ce30c87e1055642da017c02f0a2101be310826a805f15a4017405f8c761bb2017c06f0266017c01786d500ca16ac26885890aea12bc2ec8e590c1e1b9c3e687ab1496331c2708cac826701bc02f802f02660aa42b480650b56165425f85110a26487c00a80170b2615ac2ae85d9114e3abc46081cf043a085c140874f0716063c22884929183034406e828104fa1d3c1c58283031e0c743d6929d0791229e017806f0ad201942d585930bb21574289851100be18643ed876b0de6076437981c91d4641341a18fe68b2b01bc2b480650b56017c01784d10b12162c2ba8583095e17642888183244a005400c855d1ff201bc2b480650b56017c26884af005e16242ba85110306144c25a84b702660aa42ca8d3305021d3c141838b040d16562b4806f00ca16ac02f84d10aea144c08184af005e162428881830aba162c2c19225002a00942ec84b5096e186c09982a90daa16fc0e780d101ba13dc48289091c6e1d9c45086610b2a357a3dbcff504f90356027805501a904ce2b481328b0b34bc7b144959e2e2612099c06f00ca16ac697805f005e1b5430d84d10b1215d425786550bb2144c2888133004a060c00780090ad6157424a889d0b0a1a7449e88cf1c1a12842ca90ed03c3063c0f0459586361bd477082f3024e0d0c09d8f171f9116163ec87db0fbe3ea43b090c106863d3224ac9390ece1a743ec87db1f5249543b0413380de01942d5805f09a2195425785750b16162401785130a2204cc0c182b11a9a0a440c7831d0f5a1f440d88719159e1bb4133834083c30c7469783b11b3e07247e2904c83071b5437384bf0f9a3422099c06f00ca16ac02f84d10a221954697802f0daa09f415f87df0d3a24ec4978133097e3b0a099c06f00ca16ac02f84d1095e144432a85750b1200bc71081330d1e08c43e890ec826700bc2d5805f09a215d42ec85830b1616240378513244a005400c855d1ff2046e01f813280df017c01786d500de046c37387af0a221f3c26a8ce4823701bc02f802f0daa16fc3db851300b6038408d84bd09ee3f7c3a5411b8f6e01bc2b48513031e03840128d4f1c42017c01786d50a22125c3d68593005605d445d800503060aac01e81e1092a28cc081811a892b063c0708d4f1b1628dc4dd867d036505d63d6818f01c216242c587d103621a546c589be80df15a402f806f09aa2ae2037c56900be00bc36a86e70b2a14443d5806f0b0a16ac26b8575096e1f342ec8cc724da12fc24a829302e9161601787ab00be1b9c36a8ce50a161f32037c57f0aee16142c4865309ae01bc2e745958b2a229c2bf85850b12194c26585ce914f165402f802f0dce15a436a88a70a221eac3e68ce5117716ac26b48a78afa12bc00287df1016339a432c0dd01c20a4c68b485389aa001241fc6d519ce3dfc5de483b87223e0240fc5331a1d1f1e6a7907e8f3717e4343868b0f361f441f34773807a02b2396c391074e1f42361c3a52129173e3618f8083fb2a0c50b81fd15c51726189831d0636489a2b1c01d1ff914b637a8db70472103a282c79706ab041439641f58f4e1eb45bf41d9807e14a490040db8e0635f40fa40639c6a34bc06a405f80be076406d870311f6373c031820d820e1bdc1a581179aee0bd2031c0db00c6172402f8117005e15a43288c13028245041d583a900ca0d54266850482670094081892681b70764099811700be00bc06d810f2072144c2b180e50312083422987dd0bb215dc2cc81e715c614b44e0456380be036c0e4855d20990e4e0e48d950c3e1afc26d80ef01a1083629885af2099036e1c980da82e71bdc3ee8d7723dd036e02f8d9503b204cc08b802f0b7e01942b185cf02e6072406d8ea282e7)) (q (ReplayFast.packedGroup 6 0x15c01040d38556478a051c5a30ec5011602280a30a2102de1e282831189028e369861b0c86128c069803f24be383449e869b055223ec49780a30c0a04b405b84bf01d619b205bc12d0946034c01f925f11f624bc05180b70da6190c0188193249104b630d84a301a600fc92f8e0d127a1f0c3ec86d30c86240c45988fb125e011401780a3016e108c3f087df0ef604b401881931cd2405c77981a4832718143d98192825b18143698643097e079433487a70f6611cc43140d3808a028c2518d9501a604b42308e7b021e079448b81c92442249a096c0d30c0a028c6ca8045005e186c05b84a30da6190c83581db04621bd443d8925120224f4472869b08660aa40f2805d01a1034e2888045814602dc25186d319ea034c0d381f703a600c426c88b1025a01142e181dd0116253c66d44d996da148c4819273116649d46a341d38146069c0fb8cf50da612fc3a341a781a6028c05b84a30da6190c0d38d9503a6147c29084611cf6043c1b281e511951186941916883cb03944b241d39b2a186c24c8e371c1a244449e869b055234bc8b480d11d6207220d3c60501a6028c05b84a30da6190c5b6803f0a4623ec4819273124e48f449788b3083a108493a8e4f028a1cec01a8d2f10fe05a470090df14061ecc25f866881a733d4051861b09461b4c32180d3010e18140d387c30fb2074c5b6803f0a4623ec02981e50b6214e42c184d083cb181430d8643133a146c85441d38da6186c32184a30146034c0438605034e1a6c1548cf5016e36540ed80d10ac6005c034805d09a212fc2b9857b0afe16c426591990a4233020d3c61b127a24ec706925f09322db4006851f1baa1bd445c40d399ea028c05b86d3057e035c0e781e503b5028e30d80b709461b4c3218d4309aa383449e869b05520aac0518cf514663a7c0718b4503a6072c2918e6719a5028e369861b0c86128c6a18e0d127a1a6c15587c31c6e241447d8dcf1206135405b80a301a613d425e84bf00c204ba069c63b01c20184018848508c1028e01787d9055200f45198e9f014603840718b451aba072c06980530ace14a454990e90ef204ec325887e81a7336c3ec8ce3103a3fca05bc4a30da6190c06e894b016e186c6a184d511f638dc7068999120a24f427a84f90d361f0c25e84bf05561f6406981a70a2215b42af8dd71245069e2df80550ff6069c25685c10c7a219a069c0b709461b4c06e8d431c6e241427a84bf0c36190c706893d0d360aac25e80d31e8a018402a804b09b209542564111837e04424b9cd2f04fa357c1548eee92db1e9c92187be92970b944a540eb850603aa05bc485016d09e601f84f51b12497a077cd95251d03ae14283911a5e09e205bc0b701de25b205bc0eb016e034c0188ea481d702dc02e8e5901ba128c36980391b2a497c71b890509f2170c26c40b781d6252c72c86d30062022c75280b7017615ac5a2496d92961b4c25f899501ba128c321861b09ea32e44828907010e02fc0608e37127224bc3028dd7167a2ed424e8697124219b4210803f0dea0a1491a40ef81ba128c07780eb12cb12fc369861b09ea24144838e37110e12740008009007e3e548b4494f9e7a00ba4a5c63b0dd1250625f802512824a0c1a480671dc223446bd907912661c0c70f808100fe0d3c0e480091d66129401784b89283009425f86050de618744a086430fc2249c3e190e3127a250c492888d00223e524a0c067028202140c7831d0f6641e446e8d770791249e30286f30c3a190c3f087c3127a3834492800d094118ae11886050c560e2c76d83908c5734bc15f8c1304f2190c369862b1d11213630285332476213494187ab1aee3b0248bc1c921b923ce30683291f6523be012900e91ab0094875818f0761230e0818703120622cc2f190531a31229e08183b102520c6c876484d804a00bc0e48ea3209a12e44c64747890a32e22ebc61b120a241c71b888724be2db424c80010012147c03e818f0a8502a673880a88b5f1b5c710454b8b66079c3a34457905620c463e85c109d215b462a4437886e283c508882b142910de21b8837105e292a21bca41105a291219bca47106e29320f9c5d7005d04c621b82e309022122096cd95221d031e0968109018e3cec2d585af0b52056c6ca84ad01c61fec31e8a35145e152c4d4412d809e04b408480c71b023cea096c05502d2148c09681311e7616bc2d48a5b135607cc5324131825a170c0b4805500523edc07180e500ba3d92096c169009e015401485c3025a04c47db80e301ca3482098c52302d239f409885a901c626aa098c52302d239f42d585af0b52443c07289aa818f031c3fd9168818f00d408480bd01c6039402240bd8212170c0638035017a00840278d95095a298426a826304ba099c31d863d010e290c3b8876d0fda217c4338337090a026404b83e7026211e44fd8dbd122d0cde53080870eda1dc426a85c3090a289425f80731a920ce46de89fa818f170c2528a1c817b351c2e18485144a042406385210eda02f2063c5c3135a0cdc521854b0ee228ec29a884d096e25b426884d3097e1b6c31187ed018e115a426c5c314610cde00d85c3066e147c0af815b06d63c3451840bd817a290a3a7c0e5143a03ec0e2456b837606e4022454f805a44e2247c61f0c0e3dca22cc29109b509be47083c884b7144c31186512056) (q (ReplayFast.packedGroup 6 0x2ec05a80c1025a13d448289071c6e24e43b38887125e127448c87c300160004004812f1cb201f403f85d7030a0a0c0758f8508e625b41fb841d082e4a32097c00d0c36015c252806901ba1b4c02284d5017604b427a89051c6e1264290851f12721f0c48c8279017e12d42e1812f09a216ac6528b3305ca108437486391f1101a625a800d094a015c022843300d2170c09784d10b7216ac5998a1d03f6314a097c00d0b86015c02286d30afa15d425781f3190e329425f812e896b003425280572086146a034c00d094a015c30d804509b201a42df85ab0ba2211c42c84d10b0612bc27d84b50932147c290871b1a5513ee00684a500ae135430d80450da61ed46c684f1007e24140e48e37217a13ea034c4d9001a129402b84d50c36011429784d10b0612bc03485470f6a321c2b18499190a383429c893d1b2a072477589188ac714842a287751915151e02b800d094a135430d84b5239e2bfa25ac60500ae135403484b511f63834497893d025e12fc8ed452f80ae16e411644fb801a129402287b5189e323c5978c85081a148429187751f11136600684a500ae01143698a1f09b232942728c89095e13442b9857f0b6216dc2dc84cb193e219c71c822b0a421dd43ea81a089b30034252805709aa011436985ab0ba213442c184af191212fc3da851d1bc110ce00684a500ae011436984330b5613442ba84af03e61754239885710ba32b480f8c888867003425280450da6136428d847708e6366c29784fb086611d46cd847308ee0034252861b008a1b4c321885b10922154374825d0c6618b42a38697196624f42a28e0d0931151e00684a500ae135402287e10a8e13442d890870ec23d3c700836f2506150a2a3c4b50c02355437c831906721ecc5f4452f801a129428d8057008a1b4c65288490dd23904655862d0f661ed47a78c870b621fe228dc00d008a1b4c37385c1194913ee00685c11b3611cc252805709aa186c02286d30a9a151c24c8e0d127a24643e184210fc213ec3ba885110b61ecc65644fb966e328427d85b90a72072226cc00d094a015c26a80450b8628740728ebd1a2205a4543418183420602230c189097110ce4d784eb151104b625f805d025904be02b84af096e04ba167c1bf028507962db880f03a7162426b4057808a019400282ab001a186c6d18ded123100360228057019a00340e991eb059e0aac38f89431b8a079494385108803118c0d0822884df12d425b828083ef16dc2dc8446801b011402b800d10a5004607181f6801b015c155813312863714321861912760044578800d2319004602b80cd055604cc4a18dc5016207dc32181e5127a233c49d8511006234dc7148da10022220a0fbc0dd01c2064a0f2c2ab016200ec0888af101ba064e0189016819b03340f2892d0da6190c0c988b50a221ecc3344193897e064a0f2c057055624e448c4193808a14443d9803100ae018445a80cd05561b4c321926d025a144c2fb831d032624b44988939129a45c434d41938f66190c3358193050609f41218f4883a7135402b40cd808a214c02b407181ba161202bc51100e209bc11880450c36015c03288b5019a12fc69786430dea3b0c492877b127a476c2fd85ff0307195484384d080e3015c03882850506011430d8065116a0334697839504fe194c32a851109a215cc2d884cb0306074a038c0450c36015c03288b5097e34bc36986430cda24b449b893911c21a6c3e182a904de14440f284b50a260a046af88bf0716102c0c7807083cb011403280570c3622d406684bf0c861b4c3368511125a38dc0fb86610a3e24d444684d10ae615fc2658513030607948ba426f916a24b430d8643046210cc49041f78c86015c45a84bf0da619b449a888d0c3603348b481e524761444941891683cb03940c48080819b12fc369864303ca0334141866d125a38dc49c87030f861f8483540cd83ca07dc29780cc83cb12fc369864304621bdc8898925125a24f4336869b0f860aa43f080ea819b12fc69786d30c8607dc0f2810f127624bc3369169050a3bd4493894101ca438a02bcd2f0c361b4c32188b5019a015c336828304de10040f2893d1c1a1c0c73d44018c86011445a80cd0da6015c336828304de07dc03284010a3e16c429984d1247a12d469944018c86011445a80cd0da6015c137866900ca144476187b303a61002137c643116a033402b8d2f0c3608c413791db127a2494219c6f50a2109be06686d30c86011445a80570cd201942fd865509a216c42db826f03a61eac1d1426f846203343698643116a015c334861b0dee249449e87c30fc214443d9924883ef34bc15f902683cb1b4c321869b0f860aa43f0902680af015c28841019a5e0a046af838b0dee041c3d24057808a186c36980650c8624b449c869b05521f0c49a8f771c6e033469781011e8a015c25784d10b6216e406880dd1cb2023c27b85c504fa144c0e987030de61f843158e7a83a71dec7574101808a186c03289390f861b4c321869b1c6e22d401780391b2a02ec065925f09421c0c28f81010dce45ca080c7d90552074c27589830202274a0e9c7d9055226845a581019242108437a8df2819b34bc02280650da6190c25e87e324da1ed4096803105060a4c28985f7017603340c987b302020c741408937071609ba0d3c0311ead04b625e84bf0062) (ReplayFast.packedGroup 6 0x3417082dd012204be14286511dc9030e3d786d7001a030c097864d049a08fc37786330c5a097430087a30c1d0936006879d0f320654377825d0c1d06562c4857f09a61b22097c12f0b3a1f4a097c195001a1ebc36b823f0dde1abc097423f88a22f2463c847b08fe0dfc10c8c3108362d520cac00d032a188c36b823f01ce091c3778f60848f188c22887af04ba099c23d8c79175218cc21086510c1e2cb47718d54847f065422887cf0fa6165c2d082470dde18ec31c8267047e1ed423d8c59103a3172123c00d0c463d820cac7dd032a039c3e9823f81ce1f3c28b40e788a21ebc36b8c8101ce341a0cac7af0dae079c2b985b70fa63394377812f88a21ebc133847b18d1030e006812f0ca2030c3ee81950f321f4c2b981e6832b114436b8a1701ce2932061c00d0c4604bc3e780570fa6030c815412f88a21ebc36b8a4b142a039e377826708f5030e1c6857903e60eb450340578c4615fc2c487f709a61b3200ec00d049e094c128805720de006c024801d01c606dc07e80c303c6271c4e1834d068e107420186510502275c4e4839508f61fb2061c24f04a6007407e800d00ae41bc02481b701c600e400d862504a2093412a80c30ffe1944097828122aa47a47c381f3074e1bbc68a87b306720c643ea89fc8187039c8aa401d801a015c837801b018600748f440e78a52187407383be803b0074006805720de01241028651032908162dc84d30b1607b20cac00d00ae41bc024862504aa093c10240c3803a003402b906f0092189412a824f0186065432882058d9a1b1c2dd86ef03da1fb42c38529069a15046104195825e030e00e800d00ae41bc024801b0c4a093411f8255049e07cc2dc84d30b12162c2c1864f095e07b48aa85b9040a030c3e987d5032908163d787b3032b45fc0438529069615043da8c1a81870034307827d086210fc15386c50dde030c6078ba114f20b341bc82ad08be232447840c3820e0d2c3f58d14803b003402b906f0092006c12a824f0186194414081f3003a45548f48fd3074e1b5c37787af0fa63e1c1a58c30803b003402b906f018607cc00d8651050209f4024801d0c4a09441268253037e065412384d30afe16042db83ad040a0d9c3d9902a86cf2c84583841d16b9091e00d800d0ca20a0400e85890b160eb4102902b0f662c841a68db106821572102c7d51b9a1bf4390830c83e715cc2ba84d2832b06fc14983d5097e42746d78b16826312fc23540c3801a015c83780490c4a0944126825504a6093c328812f08ce1b1c0df86ef10922c1459384031631015e006862504a2093412a8253049e0d0c123805706da0d841b386f70ca200f430e813103e6081423386c70fb21bbc42388491afe1fcc11682290a3e03e40ca80c2840b094c127836909a615fc2c085b102b6007c102436984a6093c2c4858b00da081613e8281075a0a4c1ed83cf01f208920f9c131007a003402b865106c20db437b8367048e0d0c0da81cd02aa070c0a680c309a6162403684af04fa0a04010804505063b8c011829310ca016c03f91870155030e30e800d0ca21894128824d04aa094c12784670d8e1f643778847108635fc3f485210ae2121428585030186163a098c00d00ae19441b3862504a2093412a8253049e038c07e81bb03e600bc1b48a3108ce1b1c4e78131141a08144d4436980ae038c127825301fa0d9c0dd81f3001a19441b0836d04a207ec1b48537089e0e6e23c89c886d300bc4e889c3001a13744e684af213a134c6f383690a1907ee78685b91f9a0a020f9c36d04aa094c25684a50a42272c0aa8a1a80af07ec0df8253049e003432880571bb20a0425f80e101f201ac1fb89cd213a273a02bc1f3001a19440fd80570686189412a824f07160e541cd837307ee10cc3fe87ed09a6469a219c107001a19440df862504a2093412a8253049e119c36284d30b621bbc7b886050dea471417a852311a6372c2898ec106360cf472f87a7162a11cc93b43f78c4a0944126825504a60fda0f9c1fb00ae00343128251049a0954129824f0c1e07cc0be83f783da16e42dd846683e7003421981bf04aa093c0f983f70dae1bbc2288b2a83e706fc01d834306c60c0c17b861d0a52198447d8903110e226c45989690e76040c7df81f30a9d10ce0df803b06860944127847b08f20fdc1b1830305ee18742948661120622cc4b4873b020644fc070854e87ef1894128824d04aa094c1b987ed08ce134c1b4c57f06b716041d641fb80760d0c126824f001a0d6c1b481070c3a14a437b86611afe23ec48187d91b9e22cc17a814b071606d40db84470c1e118a0f9c253049e12fc02d80e101f21d2c7228224825f0034328862504a2093412a8253049e119c36386ef0fe904b62ea802e81d70a0c1428f9680af003432785830b1615f43128255049e015c36386cd0dde1fd43f681bf03da1504034c5291681015e2c1858b0afa00ec1238343095e12dc02280570a3e15043ac836906c606fc0f68429167e2c0c45784171af647142f484a080af12dc257858b0afa091c129824f030e038407c8a230a520da40df81ed1399011625f8186801b01a412782550dd2015c00680450da6135425284b5008e04b464484af09a215cc2bd85b10996327c29085230c4e0db4688851d1d2901a602b800d008a1b4c321861b09aa129425a806901ba)))) (q (q (ReplayFast.packedGroup 6 0xd94087831082f707c43118e0717721ff40fd8cdb037e2d140f685790b1605f40bd8179188a097c010803109963c5c039425f8486012c026804f146613ac64a41f183f607c412b8cdb19ce17043ee8817103a188c6728ce317363a142d087790c9a1f3212bc0a30dae2e6c311861f0fba3384418882b106e33ac6768c6b070e1e3423d87c8849f1f7c36a8cfa83f700bc16b82cd03a716a40e981f18fbe1b5467341d383a6188c71e41d38fba148466c40b59c7e0242051c3a7049a074c36b80b5074e028c15b86511a5e09f487e82df05b611443d786c903e231e2051c0e103a612fc05a83a705661944051828904f60e5412786230d8a0b8c172843303f627ac2058a0a83f70e9c05a8651056603840e980a3051209ec1ca824f0c461b14172825704c6098412f846721fa01b41fc852709960ef46a385a1037607ec3d589d488670e9c05a8651056603840e980a3051209ec1ca824f0c461b1417282e321fa01b41fc84bf142e28b4229852714d5093e0e986d7016a097c12787dd06e20d2450282e518650fe601e802500b603840e986d7016a0e9c159865101460a2413d8395020a0fe46d680ab015a11c42048421142e0b9463d43f9874e0acc328828904f60e541188c90877b11c4535412f998a208466640b587f210cc05a81d30dae12fc09782e5197104be09782a9077a0e9c32880b507f2074c13e8d2f0866038425f8a2087f310cc09782a9077a0e9c0e9859b0996193c259827c825f074c1d383bd016a117c26c84fb049e0b345b1812f00ce11c400886510d2609f400d801f0ec60fe42d086c705ca27d44f4882f13dd13ee36b824d0ca209f469780e1097e2ed417289ea89b30e9c15942e98f320ba222fc3a704c6098412f8257119a114c22f84b58b8a0b9c5d3445f83a60b8c36b85c505ce2efa05ac5b7074e1b041de86b504fa01b422f84d30169117e1d386af077a074c36b845f049a12fc5c48a2701c2019a22fc1d3095e3e0c219c3a704990ef61d3824d077a0a221fbc6d718c907c626684bf0dae07c462d43bd877a0b6c16f81d307ee1e643e985a1097e1b5c62d43f783a61ebc1de82db05be0fda218c1e70f42304a1fbc6d718f10f6e284858e877b114414443bb88a611440d043a7801a074a1cdc74918490de63cc87d1010d0dce00d815a84e719141b383d31bb609ca173c02f0bba15cc2ed42d79c9200ba166ce57005d0ab668282ad18ee208463842ad903a206c63741d384c6097c1588d4f051a074c36e82b304f609f403682ad0f420b5c16682e708e20a2c363862303ce1e342d68d8685cf0b5c1468d4f03a60acc13d824d0dba0ac407d82e707a60d9a16bc28d1a9e074c159827b055a1e8413e806b075a0ac436e82d71c4201cc34481e70fa216b42db851104c6097c2e087930ede337216bc3f903e61b1a156c28d1a9e074c159827b049a1b7436286c90cbe188c34586890fba0b5c15683379ef200ba16bc1d31a9e1b7415986c50c461f74146826304be093c1668a850f1a1dac1b88eb8855b1e742d08d4f0fa2351c0c781b30a22170457c41d38562098c15587df03a60ab441f42cd8c1a3ec2156c4d50561074e15881d3059a0ac4156880b0f4203843e342ad85ae0b6416a8807055a16cc2dd8d870e920cdc1b4cb27168620dc5a24337856206fc75142d7859a0ac46a7826304c2097c12780e11dc90b3615687df05620aac1468d4f059a0b5c13d87a1101616dc5db8d8313d90b5e15587df059a0b5c16a82d9086e1e6440585bb0b6e2834229845104560f7c4e783ff140d0b3616682d705aa0b6419b8a16859b2f144fb82e505c22f2c41b8baa855b1f7c15882ab055a0b341b489f705ca1b545e5436985ae0b6436a8a4c855b0a346a785ad10160ab43cc827b05b20d9e7108688859b0ac407080dd051a3bdc3e382d505b20b346b2845d07be026a166c7df08a21b5463d42ad8f424a420e9c5b703a6202a145c5b709a509ce50484e71aca30fa126c651049e097c130824c84e31b5c23d826706fe1bbc61441e3801a078c3d4424d84c63f0a0f1ce73223e003412d806122aa00b432886231e8a40ac6aa856b0c2a182c11f824d1bce09f41d5828b03c6138400e804683c71ecc020804d01c6078c8bb89d4849b113c71a88cd0566038c0f1804d073508fe32886231aaa182c7398f45223e012402182731dc903ce18b81051bd20bca051c01d001a028c17082dd047e04bc048844f01e612fc5b1909d16c104be131826104be04ba11fc0a305ba0b84061800d04c6098412f801d0ca23b942da84bf050a0244204805b007a187489f80ab0a42224c443874b0a25028e061800d0dc2028c173823f0506113c1268409051619442da805b097e00f430e913f01561484449802f045e221c8d4424d8186003437080a3047e113c17382830516194425f805b0b6a27ac1268271006a0ab46d08893110e020472283bb045e27d44208527095e1b22156c0211ab204241a4837313c909c60c789b31d520ef2126c01b003e005c138876313ce16841d989f48147030c00e847705b6098c130825f001a1944772869304fa12fc142818d0036007c4ee80a3136108fe173828b097e282c84e8a0c8187003422880c3047e0b9416f82e30ca2276c29f89e8847f1b5c22880c3001a08fc3288a1113e20b6c29f89e0847f098c130825f003a) (ReplayFast.packedGroup 6 0x20cc3b88c7503e20f4c3e341fb9046206c20c81ed0e8631c41e98c4683db30241e98c0a83ab2d44411881b102a2ca45a68b4f0d021f441e9860116461d0c2098b1c838306fc5a8881b102a2d345a786810c0235543a183471639029e0398e21068e391c04f408980d212bc14585c5015201a419b84af097a028c04482a90ca21b1430b86250c461f740f984d30b7216c40538b57037e10247518c7b011a0dfc265847b06e22a12053c7dd007a028c36b84ef09d21274481889b024206fc05381c0811300f404486d709d207546b28eb31c1e2bc20eac0a901121b5c32284e9105620c441085c1007a01a431181ed03aa021c3bc8cb283db06d40df81fa83ab13a441b84ef105620c441086d7007a07b4057838b112a21e4706894d11d2075421540898b8202a4044819517961f7440b881d0c462f245e386c50b42258c3bc408980d212bc4ad808884ef0dbc3c085708113022440e8817104a1f7405480690d7e1ae42e0803d014607ec0df8b2b16aa2d4c3c0847b07a60f8c1f38b2508262c7c120874306de0c3c00f827e83f714cc75190dd07460d0c37a81f10a263f2c18d876712921c3c3028d6483e30d0c5788895119e071e7708512811302a403486bf0b82171419b84af0146134c2bf85810b7216c45ab81bf1d460904044808d01c2293407c8d7304ca056c0bdc371021d0236051808d044e08b438480f788f60682046c0a3011e0234883822906fe0dc423d839481132d5c0df8aa9007a0e8c86e80f702fe312c1d681a115fa089c1148089079a3d1c08f8c0281ef2d5c0df80e115e2293444a8d73119e1412054c4d500d307c43ec8069001a1b541558f35128637146b4803d09462cc2034c1f103f602a436b864500d2188c3fb8e070d8e03dc0bd8c4304ee1d240e38c2308222d0a13bcd531b0e33744138cdf0b421f4434083e30c0235545f8875305d6308a0e3c6230c8a354c621873f0e92180461186830d020fec66f8c630f5a0e1c0e3821914620384789817f062105ee31186d70c8a1f642e08831105613bc41b84e9007a05ec0f680af112a21e4706894d11d210ac1d081d583aa0d1c03941d584be127437a82eb0bbe1c3a0bdc1b5037e14cc75187490ea6159464b40f783f607c405480690c46381c36b86450ffa1fdc3ec80f702f606d40ea85c1106220ac1d085331d461d246c3827719d107560bd806903f607c405486d70c8a188c3fb8d5303aa318c6c384050e92308a0eac27719be1eb41e781d484ef16843e883d282f70e2c0f880a900d2188c70387d902f607b627788371ce202ba0bdc1fb01521b5c32280690c4607c470386c70fb21ff407b8d5302f61fdc5a18ee304da07541e98681121a361a0eac6d706cd05ee36b8d551c020d94340847d02f6337c41687ad079a318a0bdc5c50b8220ac27788370566437207bc38b037e17c46a98b4301ee20ac6aa8681168d03de1a381070dea07542164069815207c40fd80f700d207b40f3858d0f3205ec0f48277105613bc41b82b3946e0864634427799be20b44138c6319ba08641c38d71210615b20bdc6d70c8a05ec0f681e70f321e7c36b86450fb200f430e82b30a3e12846bd895d2432183415b8831105613bc2748ce9146e09dc64c42b79886180420a86bd176d0ace01e81ed03ce1e7c36b86450fb2028c0e08c43082a2edc35e82899c4218020f6c6d70c8a1f6405185bb0b6600f40bd81c1188610541ff8ea3176e318c120837f08f635341b8827f021e0dca0e0c61d0dae191441884e91d463acc1a18d7b12ba1cd437886f30dee1834087836102b60c3c02186010c3e0cb20bdc03d168613bc274811d8242383c7594069837e04742dd85b300d104760df81e70b1a1e640f68b4710562d0a07bc0a903e21f640fd87a103ce16ec2d980f7037e0d340518b4306d22c64415837f08f60f4c5a340f78dae12f405180a719a23a8c6b280e1038228c2053c61d007a0e2c36b8831106e13a47518eb3068623ec4818d7b110e23ac4ae8425084e1cd415480a70de61bdc1ca8ef70e96351a054c1f103f6028c66d85c50152047407b87a103ce16042dd85b302ba334c0bd80e11466070607c825304ca01341b88303244105ee549817b075a0684286822917720dfc5fc417b81460c0c1a882f70a9e2fcc08f8aed0776068423d8c64823b06fc2948b4519a616ec88281e681ef311430e803d0b8a1f6405180f7168a16ec0f3879f0f323394417882918ca338c10c8e5114660384275817f0a1a3acc0878ae711d6240a07bcc45014610541ff84111772319461286b706fe09041b8847b021e3bd47c086f320ea460457840a983f6336c2e081f10146188c7038bb90d6e05ec299811d01523114144817f1d4603843a48a331e0a15c2054c0a303f6336c2e086231c0e2ee40f886b702f6171408e8a930a6600f43ec81c11d4602a407b41c199b6028c1ac87491b0e338c23d83d31052339208ec5330c4607046aa83650ba6043c64186110c0e1e040af8243008609aa07bca930c46381c5dc86b70fee028c77181a105262bb408e80f7045e116c77c83cd023e2fca08ec623043203c46c387810efe1cfc3bc90cf1ee6320c30840a9871606d405180e100b62bc451980a9112603e4109845109562bb48f5811d13260e52144ccdb0b8a311412f817f01c228cc10c8c651b0e0fec1cd425f9c02)) (q (ReplayFast.packedGroup 6 0x28c01386ef09aa1acc352803d0d9e030c2e084a51dee03840908e2b09f1030e04d80a3004e1bbc03484d50d661a9435786ab01e214cc0f880c306863a8c2dc84d3096e0a047718fe48187135435286b30d561abc29981f1007a030c2dc8ef701c2048444a88cf1dc236dc3cb801b1fc904be1c5838d2029030e01e84d50d561abc35286b309a612dc061853303e215b408ec23121ea144c02d80251dc204148ec40c38a661d841b68359005e15c4255848d04d63d2c11a827c8137028c01386ef00d2135435286af007a1f7430e809b0ed61bcc900851f0a4200bc061812f0b72134c2578175199a33fc26e84e5023905d601e802701461bbc03487dd01361bcc30e876b2402148426a86af0a3e030c09785b90f1a09941c0856d09a6160c2c5803d004e01a43ee809b0de618743b592010a3e03c40ba88d11a6e057c00a922482eb12dc257803d004e1f7404d86f30c3a1dac900852109aa1acc35281f31af60a7428981751fc904be3b58b5b0f1a0e0475140c3807a1bcc30e87dd0ed64804290802f0a3e06d4751834320ea25746bd8eb309463e3c2b8409b89aa1a94355860d010e187401e8dcd06921bdc6bf851f0a4200bc339857080d3009c26a86ab007a01a43ee861d0a520d346bf86f10de63542034c03d004e135435986a501460224034807281131a94355804480d3041c1a381bf0dea3bdc0708121112a233c6db82f51a9a3eba028c7dd008b1be41d086010c661bba013c045004e17042888045004e01a402880890b821714051809b191232e42758a2709aa07cc078817b025e332440b8cc70f9a030a097c5b703ce1b042998bb50ae21d2460e8ea30806086462d409b825e026a0bdc1bf040a14ea097c0510112011401384dd09aa325204dc045004e1374028808900d2026c65687ab0c8a1a5204dc59d008a009c272808900a2137450f80690146026c061c19121e9026e0288089008a009c26e8c9501e21f32028c089008a009c2e08051001a026c0618ce5025e16742af856d0f9a338c3b5909a825f01143c28026818717043d58510813701440068089008a009c2e08069010e1eac0f980f10f9a331c27284bf0136341c36080c30a1a2f2204dc81d0ada340a028cd4f011201a40518695013632e40438e2103e603c434587d1054a03840288a26813701a434a809b010e38840f9868b01e21f446a640f18afe1624269409b808a009c272808900d2028c519805501f202a2044c0690dae1b54322869500d2011401384e3104220c4415883709d2022404d86d50dae19143dd80f118ba318462b85b70d76079c2d7890c81e31b5c0348045004e138c4108831105620dc274808901361b5432283e71a19026e051809b08f60e1c0978ccb19160de465d409b98be313c630837918ad022636a86d70c8a011401384e91056138c0348089106e20ac418882109c6028c2ce84571996394466740898f9632342458686808b00bc5bb802f0b5a16ac0e94027814601a4044817b013601841498027008a026404e80fd03410116030801501e21b5c0228cc281e300b40308d4f11fa1f1c5c190eb0c060e2c0fa8ec0804f028c13280270132027407883bb0902318a0bdc0e1146203e402a8cb719b6137c649409b811201a40518451013605ec07c826508f6318a0bdc08900d205ec36b86d504ae23f46df87c70c1a11743d0917c82f7022466d409b9462038404d86d719b5026e47e8dbf0f8e183422e809b0f3a16943e8408982f6022436b8069015105ee04486d700d2028c070817b144a0646710805082f7038404486d70daa1914051806909be388434a868b00a2287404381f302f60f9c3cd87d1013e180435f819482f7283c2288d4c811b099413484ab0f2a1dc4521408980d2028c6618089097e03847108a4100a303e40288055092d0226044800d049e16dc5af808c8113022435c808d80d20234054ce2111f902360308cc308d600c43d58cf90f9e25ba044c06919862efc2868ef70f5e11ac3e78cf880d301a4257828b011a02240548069066e12f467d87dd0c463d84154817b01c2016c27b890511221dca0bdc08d00d20cdc04484af0fba05ec61480a90c461ae40e0826d172607ec1b284d30afe16042dc83ad169606ec0de840d034231bc57b83cd07a62ff467c82331026164467b81910e8622dc30088c7050e1eac30941fb837e2d2c2dc85f08383028c3e38f8108a209c4637417b883e256c5a5408d811202a403481c103f61b043ee833701460af473785b90b622d4467981bb037e3a8c04680e1148e03e46b9826502f64882159c5610a221dac67f41fb83821f7405486d70c8a028c0348337011212bc77b828b01c21b14523861f01f2134c13280550b6232ac25285710f1a14420eac7dd178a16dc0f3879f0f32027c5e1860d0c0e20b44138ba717820e1c3c641c181521b5c322808900d20cdc257862309a616dc2dc85b1038207540f8ce01226d0756034833701121b5c05486450c4607cc25784d30afe16dc2dc83a103aa16c42c081f10686107c20884051bf6312463a85f9075a066e1e9819a83e31b5c05486450c460a2403484af09a616dc044833703e207ec40a8827185e1d0c67f41fb985a34043a1881b19f907c6034833701121b5c05486450c4607cc25784d30afe16dc2dc83a103aa00f436282a90fa207ec617874319fe) (q (ReplayFast.packedGroup 6 0x28c23f837f011e0e1c02285c5005e009c207834912e214cc0ee85710ec201dc2428b5f0daa1444285879b2121023e087847d1b0a17fc2fc819a80f317142298045005e009c05186d718de12041c1838706fe33dc6148aa100ea01dc2b885110ed614ca03bcd95005e2a845fe8513023e2bdc2af850b090a2d9c0af81ab011501d60b2881080a3019471a8d2f01a9011625280510ee201143ee861d0de63c1a022c0a3008a014403a87710b821294013807700d2337404784ad04a6099402a808d013633fc03c86b30dde2f04039841d0842102c6158b4d18e20dbc81f4079804e01e46bb8c4681371abc67b84e7090a3312047c0270146099c31d8cf70dae191431b8d77188e01e467f86c11c8e029c5e0841b08062d3481f8c7080f333dc0518815055a33f423d83d280ef188c3b885c1004e01946538077194a1b5c32280790f2a18d4300873f0e8632ac3628c15019e107c599407987020e1c60a8c53080e100c65586c1175d01de3b88ca70c721abc359879519562ebc1c0841d182901d63b884a50b821b5403a8ca72502329203ac6d50ee21704034805f19ed01462e084a5008a028c028807500f20e8436a86ed00ed01e636b86ef00ef32940438cda80eb12942e0861d0a421dbc52f849880a3011425285c1004e182402887770c7218f43ee8521194a01946558c9d0daa16dc180809e80a312942e080510ede33740438ca680a3182437c862100a2019431f860103061a92028c6f90b82021c31d8cdb0c6e1b5c36a8644808b009c0288b7900ca01d4256863d0c6201143b786f916ee16b42d4875c80eb009c0288b7905ce0104076874103a249a2028c05100d22de403240698c7a2c32028c77116f201160328045095a18ec3188ce30dae1b543228b9b059a16b47e88694808b019417380ed146a01142428cbb09ce12fc03b807519c62e44577867d0b32088467485d518ce20642d68cea808b0b9c076804100ba443c0c381d105ad009e051802700d2011402886ef0dda01e40178771094a023c64b84ad009e015451a80e11aca03647a2408f894a1e2c3ca8265070a12b45f391eb063601ca03cc051008a01a403c85c10ee2129466e8b0d192501e6051802700a21bb4377804500d200f4367808f0946026c03c84ab006235942af856d0a26142c06182a50a1a039c06e80fd0342027402c80ad112a233c706821b1d6601ca073d1090b8a2712061c03d08a21eb4061876b1d6620e4480897a81873594710864521361f447da407981c2026c04780a3004e014437786ed0c8a01140348e21095603e451c8a310d521ac42e286010a26030c51b867b0cfa28844ef827b00f226ec2cf81b307bd030e414882f0f5a28d4506873f08de1e3204dc08f0946028c01380510dde1bb43228069007a1b3c3ec87dd0c461b34154809b01c22bc444884ab120a03e427c881d0ada28d204dc0a3004e014437786ed0c8a1f6403487dd0c461b3415480451c4201cc6b286010a26142c37f821b11a236fc43c868f00c202c43e881a11d41023e051802700a21bbc376804500d247ac04790f5007a038402d802500e608c40828993023a3504449841b0155023e03480a3004e014437686ef008a00f43ee861d0ed61bcc900851f0ae21e341c38265070243d407080f9147228344ff86b1080627b2044c51f0ae1014602884a5005e009c31c86330c7609a402280690146026c04480f921ea142c018800d0f56140c8798497011e030c66f8ce9103a33b435186b11f322eea061c7cd0f9e15fc32685ce81370144252802f004e18ec022806901c213ac87a87ab19be1f3c0084089946228d440e84dd105228e45108a3705d219ea028c069004e18ec8f5863904ce01140518c970ee200bc6498829106a3264628847b07d20f8c75d8ae4808b01a401380a30112011400686ef013618ec06186b10d4e486c0288c9a8187486c5d64045811201a401380a3008a1bb402f8ab904aa099c228847b05962e92022c60d0c8a009c03480890136028c022803d0fba18746e683490dee41c46bf409b8c461ab435487dd17790226034802701460aa415580890dde3bdc04d80f900aa030c31186a90fba486c64d40c380d2026c15480a3004e02243778ef701f201548f5826504a60aac32886cd0c1a19441d08dcd1ee60dc409781050f3e087c0ae81e681370aa4051802701121bbc77b80e10c1a0aac3288069007a0e843ee861d14721aa46e68f7306921bdc097879f1afe281c0f385290b0216ec1d68fe500362b52044c2ab0ca201a401380a304d2187c319808901c203e40228dcd06923eec4ff4089804e18ec13382ab00d2028c90d850d08a211ec6284069804e028c26a81f301e201a4133863b0db2022404d80c32436143422887af0fa6448a061c4d5004e01a436c863b01361ed413486a50d5e1aac05180e1213a03e40288a2c8137022426a802700d21b6413486b30d5e03c40f986cf01461eac3e6809b0a1a039c3ee82468137038425f909d01f228aa044c4d5004e01a436c86390d661abc07881f301121eac3e68bcd17a21dc440e802f1785022626a802700d218ec35986af014602243ee921b176101a601384d50d56028c377809b16f6026c05180270dde01a40ba84d50d661a9407880c3036a05ec1408fe5075a01ca0bdc01b003e01b4269853502b505d62c088a88187) (ReplayFast.packedGroup 6 0x144204dc08f004e026c04f834f125a1d9c0538107068e031637a8116814f009c0a08027069e24dc470806700ee01d46bb8d61063a096a04fc09b011e01dc03a8027013e304c0a0825b0716019c103409f804e200c047802700ce13fa04dc027011e00343ef86d51a9e026c08383470dea34bc78b82f511a21d9c49f88d70d3a3cdc93584a6813701dc0228027011e00fc00687df0daa186c6a7802f0146380404d8d2f21d6388422887ad063a063c30086210dda027c330925f0a3e128c2b887810e8a415204fc8fb1c1a236449e83cb24d61a7204dc0450a25023e03b8075008a14cc01381c91d46028c14f807901361d343a185430a220d0c48b808f12763d344268e210c023cdc322409b8a66150c28881c91d460d0c48b802506da36540ad8019053e00bc2b8848b095612a42428f4d1dd221341358185054208a411e83e30d1e11743768644811f373c91b407780ea009c03b808f1b2a072475181590a3e043c1a4809e811f1874047407980ea011401780270146396411680f7044d01de30e8075008a009c03c861d00ea0114013809b018a01dc251808711ca35f44064077808a026c29883430a3e027c1b080c5014e009c21880770686026c28f87dd008a00bc0678caf11ca32ac4188736819f01dc022809b02a2031401387dd005e0acc27484eb019e293424881c480ef011404d85310686147c04f836102a20314053802700ea072430e80770fba1aac35786a50d660584815876b101a2574499834f0db238843c6860116b62f3c18284151899029e3ee8045005e028c00686d5100e134432484af014e033c37686390c0e18b46e6876b1dbd033e67d8cc909ba32ba053c00d0c9215d42c480a3010e017c05387d10e31029e03b80450146029a062c027008a157c03240c3845208b40c29142814f12ac2548df104d60a8401b83250479027e30e87dd0dee1cf44ab8dcf12ba24fc0138d7f001626146bb838d001a3cda04dc02700ea072403b81ff0686150c0ad904d020a007c1b886f7048203bc04d89571b9e261424a800d1aed026e30e87dd00ea01140178027101a1cd40439292811f01d4022802700f101de03a8045004e187403b80798e0635ec4ae880d0a2101de03b837f0686187403a8045005e009c0e483510452144440689571b9e3b842968e5c80ef0114288861d00ea009c406895d12ae35ec6e787031a6e36548af4075811e01e41bf8387014611fc1c1807700ea099c37786450b8a114c022802f004e026c04f80c30cee0fa41e980a71c0235dc0f68ad714f62f7408f840e8187099406182a51c42359434740c381ca03fc52289fb0e16290a053c6230c8a180204fc60d0df23eca04dc08f00f20dfc1c383830b8a011401790730fba30ac04d8cff0692029a047c0a3090201e60518075004e01e4032908900ee011401784530b8a0df40728679141d01e62e28045005e114c03b8075004e133c35786b318ea12d420e84170842302c61c8b2902fa02fc09a8a0f029a03940b0407780ea17142298045005e009c05187df00be1bb40328267090231d42db869e80eb1714022802f014601dc047848107060dfc06186d5008a00bc2e280770146023c240838306fe01e45488075184501e6022802f0b8a01dc051808f09020e0c1bf80c3004e027c03c40c3954201d4614409f8372037405f8f5d00ea2c7203cc0a3011e12041bf838300ee1714022802f00f226b403a8a0080f3011401785c50146023c23f8079004e0394152827281372a8c03a8c2a811f01dc0dc85c508a60114017802718de2ca436a8c63099e032c05f80c5026a283c0bc80e5205901de03c85c508a601140178027014601dc2408c6f0daa023c6058d771872026c1568c750f42388463184cf013e079c3a9409b814601dc2408453008a00bc2e2808f181601e463786d50c8a026c3a687430511026e3b485c5008a00bc05180770902114c63786d5004e030c6bb8c39011e302c03c86451b2a1f7430e837102e6026c63a8625058e04143d086c70f2e16e40f340c3808a00bc2e28453014601dc240808f18160d943ee8c75021e31bc0138d9500f2030c63888270ed6423c3dc81e70b6616ec0ad40c3808a00bc2e28453014612041b287dd18ea043c36a80271b2a026c0ad81dd03ce1e846bb8c388137011401785c508a61f7463a86d5004e159c2a5815500ca1e8459486c103aa105461c408f88a6011401785c5014601dc2408c6f0daa009c6ca80790686023c087809b0fba31d4061815f02b2159c2a5806518a61e6405f84ed086d030e01787dd18ea31bc63888270e5e1dac8478c6d0f7214c40f3409b821e46da047c645005e103c1a48d77074230e418d8be106760cf41ea83d90c221a2203bc0790b8a011401780270146026c1c1847f06fe01dc538808f14ee2a8420783490daa0c6c1d0409b808a09640138d9500f21714229802f18de1b54322809b1816030c1c282ad18e231d4413815d211e1e640f385330ba60e848488571156a35dc2fc8485067e30e41ea868a818700bc60583890f021f741a48c75014f11f40ae91608137114c022802f0b8a31bc36a825904ce099403c80270146136c1c083591aee0ab4638876b187231d441387a1211e079c1ad87c880ef17142298045005e009c051847f070e0dfc03b8c2918561b544138d7703da30b203bc0790706))))) (q (q (q (ReplayFast.packedGroup 6 0x63c0d640f7a00203da0e9c173032601ac0b881c30fc20aac561859f00d6064c0d881ad801a3bda0b8c7e10556062c0d685810b1a05c44078ac2835b062c0f485730b7606b45614173821e05cc1c583110bfe456c1404173855605cc0068ef700b6038429084fc82e71f84155810f1d4614c40b9900109aa2ef20b9c7e1174603de1888705101d01ae9428193021e074c07b800d03f62214035817300b6009425f8f9522b905ce03580f701d700346f1406b81d6064c07b81fb0a0622140e9800d004e0e541cc87a9004e003401e802f00b6009425f80e11f2a01fc03e865108e60a0c0b9818500d612e403683f5039a0bf20fdc1d301ee003401e861d021e38dc44884a1072a00443d4865100b62bc405582a9036a0a0400d9220832f01fc03e8283030a0fba09ac50b0b1d01ae02d80271a4e01ac141828100fe0aa44428891234211cc0cb813483e3037c48741eda5261cd2075c0f7001a1ea40e980f703260094006865101c212fc02d852103da222403f80eb055213f20f6c0f703a60034706819a83cf252471b819a838305b42e18554824b05b409240f78382074c0f3918b1c42353c3008d4d1a923d5434486e501ee2a120f3c19303ce070437e870703ea07b20e0c1e70382074c0c9810f004e491c8c5878b0bfe1c1c2e081f503e21f2c28e41f5898a14720f8ce210d2a1a3c16f82a50322038474e8a4283cf18740f881e70fb200bc0e98193021e009c3ed835d071e462c6c285fd064a0c7c0de81f50356072c34c41ab8b8a06aa0fac6451c420a9487a8d650d1612ac25486dd04d507c6710802f03a6064c08781e7004e0d749238f6f23161bcc3b585ff007a480428f8fc90b8a07c40d582a5053a1a3c47d87a71df906ae071818901f628c44de817503e606aa0f8c0e31aca13140c480fb146226f40ba81aa83cf079c0f6cd491c42481a0f3ce21005e074c4c48193097a3594899802501c2135455c84a31a8623ec7068887127a243c03e9271039612e20eec6fd06521e0c39241d59a921b6c42f41d3a1da00340a041d1805e0374072847315fd071632286db0d2907063b4876d0dfa23ca0dec049058a09220d1c28d08b1064e0c99168833700f42528d451ba6126c28f81bd03e2009c3ff41938a26129401a819301c63e846a3819b001a1ecc302825b1a8a1bcc3b6913b11f5066e01a819301c6038406e90f500c2280a0c9c513094a064c00684d51a86186c8f589031af6031c44d895d1a8e066c15591270de61db42909158833700d401e877315e201646e0819d1ea1064e6a385130326009c0de91ed1af62574481889b0336144c0c98027037a47b4481889b007a068c6d6823e837b147c29086230fda07c20d1d1ed120635ec44d895d04b6066e30e8da51caa107c20e80ae832b00f4252864500e6351430e85210de61db44818d7b2402226c4ae8121083e36920c9c513021e0d743c783d71a7645740c1c035094a170c06391eb03e63c0c3a790f50f6645dc654417d86861cf2064c285019105ee01e913e82f31c147ba40ed8c220a4407641738506194413f4125831204920b0c05b0025057628f814682ab148c2894151868e148c8e2414d894647aa09ac02f045208bc0da916e825f0cd47a34013807a004a08fc3d107ca09fa07ac0df01ea284a08ec025020a410207fc10511dd03de12282ca81df1844076c0330479032e2f485ed11be250c065926b0d41039e1558d6e81b32ef413784d681ab353c33a4097805e025a067cd950c4e0db415d82488197063c56c40b78462264c0828893002602cc4698354816b0a1482b40a39a5e191c1ce8f14813f1d7c6fd87690a3e156204dc3472389025e2998570812700b40d28e6881231bf4191835108f9023e017857080f30d241a686fd24dd01de700847c80eb445c0594045871635dc00687c6804f0114013807700ea028c04d8e5900f2023c04b8451013e3b24049847b0082032c03284a906a60244151908907ed02460488d67014f003471f409f813e025c3d68451004e01d404d8e5900ba01141c6852d06321d9c46b8031016e3582049c09708a2023c01380750136396402e804500ee00bc0518ec908f608bc0c38d650126003405a408f8136009c03a8e59011e064a04bc0750136009c8bd408f813e009c03a809b1cb20114047802f014611443d6809708f608bc0d180a7019e303c6398a15150213ac09d805318a9029e04f80750136009c72c8045005e028c04b847b045e067418e81a30f5a11440478077014e0d1c0678be5211e0d0412e823b0dda1bbc8b64097813e1eb4228802700ea026c72c8077008a00bc051826704b21e0404b822f0712068c0ce833f019e423c37686ef00e5033e3e787d10f3a1f1a053c7ad18163034607881d0fa21e646084097808a01dc3c08079013e01d401780270706085404b911f081e0c6428780a6812f027c3d68045005e0c7404b8bd70b3a029a04bc09f063a1eb4228802700ea026c72c805d011e01dc1a38daf1c020c2c00c845b0716025c14184bd0786237449980ce80f3027c01380750136396402e808f008a01dc0178079045a089c81287810e1211342378383030a068c3d6831d014e0d1c6d88e0106160e2c1e288dd1266061c25e80cf9aca003436b860520f9029e3d68bd517a62f5c40e87d10f322f62044c4a30111026e04d809f808a) (ReplayFast.packedGroup 6 0x6a452b400b832601ac0be818f0142002c03380f7016a35dc288831d026a01440c5917880a3365402c917900a238d403186510f6d062e22780e5229504d600580a10a06133c2668c1307560ea409a417d814239ea07bc0a10326009473d40cda4a6228a005c0a11b2a043c30d800b1af6257428880b5019a072448b90e302b21f84379817c819b01ac0508d95021e113c0e680cd06ca46da066c19300d6144418e80f68017186c0508d9500d6064c08780b5019a062c0e4891721c605643f084a10686002c0008e7b031e144409486f324c5062e0c5851083a718343de8d4f1f69062e0e980cd016a02846ca80f70a663e4a07bc19300d6028473d81a9089e062c0178d95021e1f84752803703ce0d440af81590a6202fc07b81fd07062b420f3c44f03160d045658ac714aa080c23c82e113690796379919c83a701ac05a844f0399046617b8119046a03520e6c0a100ca064c035818b1cf612ac0d480e51376465c56e40cd816a009c035819306260c743c180cd038b183488041c38b6e400205ad06b0143028405a84c88377186c6d141b3836a072c07180aa832b128c6a240f59dfa23ea06cc7a70f5a071205ac0b5032a191406c80a106ba01ac0c9839f1bc6394c184827b05220a3418383410886110413283850fea072c3b5845501e9065605a80a100d6064c1cf86671a9e00940c7813380b600f426a80e1000a128c6a188fb1206221c44d807b1f2202b2074c2a904f503660508e01206102d607486d7001a0284035819301b218146f1818f01c212fc0648e4d016903a600680a106ba01ac0c987f501b20e7c3288e5310da0c24183827a81b31324050c06b0326009c05080e900b600940c78133063a038432881951112223c4a6893701b20a143d986050b2903660358027014203a402d8193004a063c0708651032a221471b80d909463514039419581921b6c710891c81b302840c980e9004a01ac0c780e10ca204cc02d8027007a036430e86f303661b6c7108195123a00bc4428e3712aa224425087730242147c210841b03d906ce18e818f004a066e30284bf050a1ecc04191510e2904ce2888613032601ac074818f004a016c05080270266191436d80730f7a2df430e8689097a368c1418d8f010504ce0508511032601ac074818f004a016c14280e10cc6066a074c13301221bf4050810f0062184c1268f451ee6010c024861f01d104ce06c80a100d61bcc099876d0366079c16841b38142009c36d864501b204cc3b686f30326066c47d8d650d2a247c6a541338142009c09981738db605c67108d6511f904ce050803d01b21874379819300d60c74013810f0f6618140b881730ca2093401881791e8a010c024813304d637c4772828f0d7e441c11e82ff0c0105e630f86df0c1644ba099c0a100d605c45468503004e064c18e80d90de6187401e87b30c0a05cc285802f02f21c543288133051e25248838f991c6e22441d480b10942163c0e6851f0fe616f20bcc06b0f66064c18e84db068211f45fb87050fa905ce01787890ae2147c3eb871482e3181403587b301b21bcc0c9831d0946351410488fa8267093408783ab02f2441c14784da81d309ac196828f04790366050802700d6064c700836500ee188c3f68d150ebe1df41a0823b21450286050861b007a0aac0358193001a13546a780d900b600940c780e115e2388444a88931aaa383444386271ba6368c3a5891d005e13740ab8bb681b300340878ef71e8a03640248f4881b336fc06c40a1821e03a41b080a1001a3bdc6df8f4901b3359c7a240a181d20d0c3f082ab00d6028422781bb085623a443c8f688143064c035818f0fc204cc06c80a101c22702050c0d9014204cc07483610fc201ac0c981710362162c0e1822d117603841a241718556009c2e885a51c7206cc0abc2d905950366099819300d6063c06c8157036215cc2bb880e82af16042c6880e81b303840f289ba814304cc0c9806b031e03a41b082ab004e11dc16580a101c226ca050c02705561f84074836108ee0b2c0b980a1108a00bc0358193042a05c40ab85710b3e128c0d880e70c823aa2050c19300d6063c5618bbd014206c42c083a901b105ce0748361004e11dc16581330fc20aac0b981b381c227da0b9c0e906c2009c23b82cb02660aac425884501c205ca0b8c06b0326043c0ad85b302e105ce4f789f30a9a269a099c19300d6063c01280e906c2043c06e8f4902e60864099417381d20d847a480dd032601ac0c780250556043c0b98132835b147c27e41738fc207341098ac3157a203c800879915760ecc560413380b61864155803d015a2254449889b1c1a221c4a284a100f604cc866922082e3203c2bb858d036103a630c82ab021e03a402d8171007a057c0ac851f036a42c4250417182e6064c03580e9031e05c4013810f00920b2c7b58f4905aa0b640d681d3036617442d28e38836706c40d983a91d1d074e3f084d515e506b60c7844f01be06a44db4173832601ac074818f02e2043c0bc880f0ae616042dd85ad0b6e16cc0d8816300920b2c7a482d51376037c11540e982e2043c01380e902e6353c6df8e211e8a359434580490dca0b2a0b9c6f3032601ac18e87b30c0a1c540b9894881d30034013860d0f7a03a449e8e0d053905ce49c813282e301ac0c9810f02e605c40e680f703a6)) (q (ReplayFast.packedGroup 6 0x383444d893d02221a7426a84ef168504ee30d81031a861984251851f027623dc2fa81270047008c012806b092d06f61558d7b0379070e3f687f105561f6447388e91c1a06f649f88791a861a74276811083570aac0df844d06260c6c18e8e0108e60e5418583431de638bc21541a9805e1dec42f409d834a00b404e41a386360d7c2e4419b88c63974535822901ba365a024c36b0092129491d853316e600bc0d585128093012425184a521ea181400583190dea08c41b585330a262dcc08283151292156c3f5404989461294289800b063601241b5853316e61bd41188ea303be075c87a80310a06181418a89490ab6188c3ff8eff02b236ac24b404986d614cc5b9803d00b60124289800b0dea08c4082831b004a3afc18a404986d614cc5b9923b005e012415a86230ffe06f42b781590efe1e040d58ab5002a010c1994049a476037c02d800b046200f40248105004a0fac6a040498a6600bc1b58ab50036010c02485710efe1e04150892a8327240c44d8d1b1d45062e30d805b236a44fa0bec1a5066105662fa8eaa80f3032c01387bf00f2184c0ee40798196002c0ac80791a8e4984065870300150566013877501960ca43df86130e4d04d68348e2d238d032e05a80ca81ef009402d8872819736d46a380b50196194401e813511f603dc2884135820a373c53383fc81ef032c067c61d1b45032e6a380b5020a35dc4c288d11af6486c83890e6816b003401b40a19af61c0a01bcd470a2204d406780a112ba00dc3f086190dee0d246d94037826a041411880f7019e009c3de860d0df21c94189803707160a5c0658d4f016a34cc06a805b007a03846a04037826a041405088d111fe00da09ac0f70142228c013800b038a0c4c19781030a22059c05a8126821f06d40df8e59044d03de06780a112ba009c3b487830eea1f8430c80f7155e002a07bc6f71d25033e01387bd0c1a366405088af0a22351c067816711da41a446183430df21dd401540cf81422344005803701970e346a640a18142144205ac0251aca074a053c1031b96229478781468147148425290e68143129405184a51af62db405040a38c3a14846bd84988143009c3de860d00161be43ba8725014244546cc86230fda00ac36d86451fd6176404382352252421c43084b106da0d6416983e109a63fbc13580c11a1502866a386f9004e1ef430687750e4a0c4c6bd861b0016041428380a71b2a129492f84990002147c6978f17014222740948127030a05b47508b670392063c25c815b0146481c2e58019090a4892053cd7b037500de05080270f7a18340058105130a1be43ba872506260bcc176834300161bdc44e86f1004e1ef430687750e4a0c4c2f68105005600dc3b087d9094a039c6ca80a7024e009402e806b030d029e0b690e08143009c3de860d0016041471b89390ece261437c87750e4a0c4c17982ed0a22009c37c8775068600ac2f485ed0f7a1834392800b006e1d8475a87d90bf6028445284230d421b3c79c840301960a52050c3130c1a002c0828027094a497c21186a100021b3c79c8129031e0a52048c6a10d361f648d64063831201ea01bc6f90a3e002c3ba802b00c600dc30980910f7a351c39283130142009400581050c36129424c88fb1c6e227c4828129024a06140e48473044a08a406e85bf09f21b3c14a40a1804a041430d818f0252227471b925881231be43ba800d005501de773812880c71be43ba802b00c601ae0068d6480c71be43ba802b001a074a028c4d523d500de005803d0c36147c25088fb00b6298c6a3400b8142002c73d402b8c461fb43af400b80a2184c37e80a1021e40c4830802700c61ef46a7800b0dc6251a005c0510142043c830802b014e018c15880b50c26024437e9031004e00dc3de846d050604d40c9806b031e002c19681a3019e0aec18880770fc21294256838b21ce019447d81c311b230645d88403078102d637e8d51091e189419640638142043c830803700a21bf48188d2f001636540358193001a0a140318e350ca2072413e8ac501a1029e050806b016a029c07b413580d60c4c09a8285016904d618980f780a21bf4087830d06ba184c00580a100d6064c6979061005600dc05a800d00c645e41c98f72816b02840879061006e00ac02886fd061a0d7401386130f7a0ac45598d5080a3002c0c9806b063a028408780b50506019c142900d20c238846a78027006e01443b686f300ee1f8430c8e5512ba255c49f891f0e26352c2f086890d9e25ca05ac00b032601ac18e818f01ee02846ca810f016a04a4092800f039205641b286f30336002c0c9806b063a028405a812503923654087818f02b20d0c1b2904d0a3e062c07b8d9f0252003c830803700561db40138d4f056205f426d86e30269062e379876d11ae236c4aa894d1c4e36920becd2f071635dc14087e10c321f1415481e512ba178449f90791dde020c273807a826b38840c7849111f102d60c9806b031e002c44089531142236c05a889d12aa0c74050810f20c2346401b80510eda1bcc38985df00ee1f146d28e551aee101c1e040778a42002a028c06b03260d9403b8051068102d60c9806b063a002c3d9860507921c5c1c5876d04bd018e0c7816d089e06a45298a5705b60a9a028c36500ee064c035818f001602846ca810f070605640e4816d089e) (q (ReplayFast.packedGroup 6 0x16c0c780251a9e02fc44e929704620e7c09940bf831e00941d840bb8676096419f405f8626017c05d8103031e009490a8d308177063c0128313002a002468c900d05620afc1488fef04ca09441ab83831af248ac0da81cf02ca3b3a054c5571bee049a046c6f5020a1c4486d8128811300940c788f500d73b546cf405f84623462010c3a52189005601080270ffe043426a80e700be039406e880109a2003432486d50fb200540358d950b090056073805f01ca037401080270ffe200408684d10b06162c26a800d0d22128c91280150b0901ae01f800d0c36497c706893d0d2e17b468c90c521820e2c6de909280bf008401387ff001a039c035810d09aa20042688575025a017c05f80bb0182192425b851311821442035c10d0042009c3ff84d5100213442ba812d00be02fc36a861b0b82129427c89051c6e2db424c836b2345017e0868021004e1ffc36a805f148201ac2528a1d010e0234708406b80be008401387ff10020434268800d0c9238840548a01011228ec2578a250daa290425b84d500d604f44e8843f218901ae01080270ffe076c6ca806b17020064254921c81531d4c3ab860080bf043401080270ffe200426884b709aa1a442e281cf00be034421a8f2280bf009c26a85c10b8a02a426884af001a19242c185750b1600540238041033e021c02f8e210e3212a434587d10541067e006922480bf1714013805f05c63c8a086c021004e1ffc0738005021a017c31d826105b20b94256802f033e238c06b8a310b8a073a0cfc021004e1ffc002810d00be098431d84ad005e0b8c17282df05b2128c36a800d01ce1f640708d691462277c5068d4f23860ee41db83b5106a09ec51b89bb13f228d42d2872d0e39043601080270ffe0034710800509461b54073819f04c2098c256802f021a336c07085c5146648ec16e8d4f10de09e20cfc021004e1ffc00286d501ce067c0708f051465067e01080270ffe1b54400810d0b822ddc66d410d8042009c3ff86d5001a388400284a30c361f640178cdb0b8a48ec0e7803f168a497c47d8e0d1b9e24f434b86410bda022468c90c519a6041c1c5813d05e9039e01080270ffe003405940b58daa1a72059cef7087a1f1a054c1cf042d02263aa87510c0101ae2998f1e8043008405987ed001a43d2010c0b301121fb43f887d90946351c2898021016a0c6430d91e11a2201ac15580e71ad2190c36780a8816b01ac0308293013900863f6808901661f9c3f7851300d6022c01685091f560084027800d095a18c478d40b38fe21fb40de80b5021a06fc02d803d0556067c059410d837e016c01e82ab005e1dec08680b3112a38342b8851f0cb5043602d84a300e902d60448513037a043405a80890fda1fc48e388fb1b9e26947398e01006a121c7528047039a18843ab830d03860c820e6c7f1016a04340de87ed238e23ec6e789a5039a00346a741cd811239cc01a8ea5008e121c88f87ed09c2070e00682b0837b02248b487ed007a1fc4155808915e2067c289410d81121fb43f88513021a45a4155803d15e2067e44a8e0d037504363f880890a2602d4193810d1082212c01f91c70a4623ec4818dcf1166461409dc6f5020e0bc417a814b06260e2c0dc8e5d07e504363f880890a260c9c01f91c70a46240c459810d020e4612086c14b036a06e40cf40b59a8e02263f687f1016a1fb4086803f0c3604ec8e384a124be00bc3bd8088827706f471087d90fe21fb4086813b11f638346e7889f127a47e4697831d17fe23547108f3900d61a3447e41bd801a1fb2086c7ed001a06f4000800b0fe2032c18d81050dea04ec3f687e70fde1f6480982f311a62294697810d1dae04a471081c9030a070c750410d8a66353c00580cb0636041437a901305e6234443c893f1b2a38840ee81e11a661a3414a868b075a01ac0e6810d09123a920dec00b0fe204ec3f687e70fde1f640de86410c8634bc0e988d11af624fc43c861b0942147c00580cb1c4207740f08d330d1a1a2c92f806b094607320dec7f102761fb43f387d9037a14cc006800b0196186c37a831b020a404c17988d1127e353c0ee81e11a661a820f0c00b1a9a2d9c1d641dd80160c6c08286f520260bcc3b388d711a6229406a87c70506353401284bb03c106f6006800b01960c6c0828e21035600940de889d1ff604a40e481c3831e12e44238294837b009408286f504621d9c43587e500b23c5a0d5cd9503b904ee3f687f10fb200f409d81ab001606ec06586f50c3623ec7068dcf14ce24f43f282391b72190408941aba38e38b4476413b8fda00f430d87f10fb2070c28f85330942040c0df81bd1c1a22bc49e8429029636e409d86430355070e3bd802f0fda00f43f887d90386079c005802f11a20794251857083cb032c37a82390fca350c07388fb0c82299c08941c38ef600bc3f887ed05561f640df81e50276070c216838b0ae200f415584a31a86039c481864311362bc43e341e78ae235ec2518d4283cb1fc40f2831b019507963f6800d0357380418987f10fda00f43bd802f0fb200dc0d5831d072a352418583f110d21d5c12541df8206032c1a38ee11ba23d9a0eec06b05f1075e01e82ce83a700dc37a8f170fc9073626084d100ca071601e82ab15e104ee1a187f1068e1fbc7008fcf0fda0aac0df802f0fb206f4451813b1206) (ReplayFast.packedGroup 6 0x34bc00a86f500460d0c1a381f9208e07a486282bf014e02fc1c588d30ece229446b81490782073c2268d7880471bd40818d2f002a0bc446987671b96235c834802f004607e482381e9218a02fc1c583c1079211343d387ad2361008e08186f505e2234c6e5906911a224fc6bd8021007e009c10f877b012e095430d925f024202ec33084a305762f5428f82508043353c03a8d2f0042008c86090eb10060d1c80986f5020e0bd446888d3127e372c077821f04a903be03a8d2f004643ac6a790c120261bd48e68020814f041c5ff8d9d05e5026e05388d2811343141c580888047008403a8023004e025c30d80ef0dea0c6480982132126234c25184a5114a026c87a40ef835e0a440ab832b01dd06be1398157863a074403a8023004e025c0108d2f0ed2055c0d788fb113e09e46b28031030e02e47ab427980ea34bc46a802082af01d40118027012e186c05f8021007e1da46df802502ae040c03b42778d1a219a0e8c0750046009c04b80211a5e353c13e8291024209cc18e81d084e701d4121d11f1ce60ac478d80350c42189c243826a83a31da403a80210046009c04b8ef7020600940c78077035f186c01f8157a38e497c33084a304ad04866a78d2f05020e2c77b861b0dea0c64109909311a61294452809b8a2600940c788a6812f38d41034023804201d46a790471abe431437a810706320e2c17988d11af609cc8e4402180ea34bc3b480150016026c011836b03f2411c010900d057e47740ed813d06320a446bc85350a6613443b8857508d2366c1048339035e06342e18aca8047026c30d80751a5e1da4011815722d20484252809682af01d469780230136186c25191690243009c6a4800b03a623446bd890b0932388414a92070d9e12f46b284f509e215140e8402380ea002c04d8d2f024245a471080bf00460922090c00b00ea026c30d8d2f0ed2128c8b481d311a235ec92f84990002147c09e83431dd202fe0c2818f03c1026e03a8e350136009c10340758ed2005403a800b017e1f1c09086230136009c36d920301e205d40f983ad03aa3524104847310c1048677b800b002a048401380b1005e14cc09e836d0596055c7ec40b19dee0aa403081bb11f6240c6e7889b03a602c40d6c19d03c1048626a800b0dea353c41d804906d600146a1813d11f614cc6e783ed02230784063819c817f01d4005803d002a016c05f84d502220aa4155804906d6017c0028d430ee223ec4818a671136031c0d98b6e8223002c01e8af1112a224c7068a670376144a05fc05b01c201d4005803d0ed2026c01386db040e0aa45788895112638844678a67052a07941a1813d035a144a04dc7691ca615bc10387710a6501d63b4807500e61bd4083809b017e394c10387710222033418c8d4d04150446469805b0462004c0128512819b479c17882f306860e2c09e91530b6225aa05fc0e1004e1b6c10382c1112a388446782130529026e083803d1a9e3bdc3e38dbf029e05fc4b382bd004e06fc1a3809b05ea147c468813d02ca426c43c836f1eaa3e2c77180b1024211d47964075817e033402580e109aa039c0df82ab022201d444a889b0946251438f91eb031e009481740e79c020e7c893835f0622039c08dc01f03f102fe05f80cd80b6012a05fc0bf00973bdc6b290f501163d14121804f009502fe08386f504621da400a80e1017e0a0c6a68319023603348e484a50c36148c47d909323c2401c27e817b1b9e0e2c32582a9026f06d41a1844a819b00940c780cd046d046e18c86f5020e08c401e811b11a235ec43b80252391046e26a861b01c2041c5ff82f1000a0d0c255813d1b52147c0bd8137135102fe118803d017e2bc444a88931c1a046c8e440bf820e1bd46a782a9238609ec18c838b05e623444698d7b114a02fc8e442759ad61c0a139c317011109c66a683910da109be140826d8036222a131c88112a61c4a130c7710119097e6a7828d055e09ea12ec32b1ce60e7c19083af05720c4414085fd21ad028630e834d0a521ce4050895c84b314a40bd42578a3e023a10ec5231ce63564023826b0642447c10e8daf0de618743b6822284ab003493d42538c0a38c205bc0b70195027e00a809e84a300bc13b424fa0ee002a125c319153509267e28036811b0c6c04641b38366076a08cc0bb0231091e29191ec848b00349384075807a01d2087c1b9021d074607081d082030afc08041d98c3a0762120c05b0e95029605280ca847f04141fe423b801a387a11cc03b1cc108d601d8fbe846718644ac40d98f660362117c0cb065d08ae4ae8d7b094108a630f8568844f194c13a421b8436032a110c34d0985087e4bc80ca843300ec7de4217802a1122109c9a5019506a600a81a882fb00b40be4179895205e2104cf03005d081e32285d8840b34bc3d84203802a0e8a069c0d30a1907fe375832683fb353c54241fb860e0f820f6c3550195044e1c6811283d30a1495141e78c52032a0f2cdb7019507860308ea0839b380424141c3802a37ea0dec0150ebd067e402801482d700543ae4159802a05620b2c0150e3504f600a8760821b00543b2405f86d600f400a853303261d846a180490ef1001e1898025031e017c0058231020a043401e805b000d043602f800b021a3fbc806410d83b60dac00a838302d5017e02f807301760e8202fc05f01cf)))) (q (q (ReplayFast.packedGroup 6 0x2dc317805301a31fd476240b79a9e02dc3fa8e53058644aa054c02f0f0e02a430c802f0a5205ec0da81b71fe10246011805100fa002c6a78d5f0076016c0708e73000e1bcc019809101a21da406a87f51ca61b142fe86170a521284110822281ab353c03e8d5f0016001c029c52909aa014c00240d1805e353c6af800b0152186429484d502f600140da81b700aa3fc2054cd4f0fea394c7f986c5036e185c12c4091804601f401982651a9e357c070800b000e1db429287910a7a129451f80551941014603e8d4f1abe0384011800701521b8c36d809100661db41328791016e015402840b789aa28d2054c07d073e097c6a78d5f01c2008c003876b015209a4303862d0c761b6431c80f923d61f6c52886010b6e1c140cf40a9800e1dac03e839f04be353c6af80e100461bb40198e5304ca07f413d878d0f5a19fc33e8191149d024603e8d4f1abe008c37186db00661354255800480670e7c12f8e731a9e09746c280ed075d00a61cf8e73005200cc86c407d80fa008c289407d800e1bcc005876d0141008e0058007004a040c011876d0a4a059c03e804921da0c7425280a88093038402d803b009101f60058007004614943b680251a9e357c1cf80e100b600ec03981f903fa007c1548897049d01ce02d80e102ce040c012831d031e08dc05492291102137448d8554804700940058d4f0046357c1cf80e100b601cc0c790a500f60a0c13d81331ca501ce0118d4f1abe3884005803b00b603840178025000e35340fc81fd0416005c15480ad112a224c7068887109e001490e8e77187601f423192508047002c0818025000e008c02c90eb063a063c03b87028097128c2804049837e0d340a588af10f202aa011c0070016040c01285290c3a008438190ed11f60c740c78728804303840df817a800f0084011803d0092012c070805b004a024405b800b000e040c3bd807301ce1354053899b1a8102de024804b004a008c02d80e1007a005405b80c1820a08c4012805b002603dc6a088d3112a0aa447a8ee101560e2c09b40b7807a029c05b40918092012c012802300b600f404880a715e222546fe80b711da002a048c0910046012c02d8049007a030406880e7001503460d18025002a04140588237024a04a41b581cb031e3c02058c10504624172048c04900960094011805b01c200f40138007046204144bb818f0f5a0982003c0271c020e7c0e6835f000e046c188404b80460244025800a81231f1c1c58dbf009200846a786f5063623d43b38e211aca2524701868e80d337bc78e405f96da148c7124049804602c4024814f0a26017c26a81110009017e04880b10092353c41d87c71dee10bc21d8439002a472c12540498092034401180210a26129429182470b82297a024c0d10046016c07080b1007a0dac024805f0c46394c7c391e70d9e1b640f980d50936147c2b781c302b21c040348ab50f02010c8698d7480d301a4695867f1aea2ad206ac9031c6e226c48281b309f2170440f405f81c21b546a1805f1c6e170481e40d1804602c401e8015018203441b5855109aa06ec0028903018e226c0e58d9b24162bc2068c0b1012202fc01186f5007a4724083805b01c223ec4818dcf11360bc41798af1043202ac1a1838b0552366c0da84408183394c10340bf86260c6413840b1804e024437a8023002a353c05f8ef70f8e36fc08980b10c461b6c90180f102ea0eb47aa8d490c22181c0d48151021205f477c8043119902c605f8091004602c428940bf8046029c01e8af1112a383405f84d5029a497a05fc023014e00f45788895129a3834710802701221bd401086db052a0c642898e271b45029e01382a90556081a048c023224e002c0df803d00e600d48e482ab1206226c77640238046029c048831b063a43b2053cd2f1a9e07e418c8d5e8123024437a9013239a45a2048ce21006a02fa011c0910046144a048c0231a5e353c2529169012207e46af86f5014e025e4688d7b16d90246010802322d2148c01f84a51a5e009c04b861b238e23ec4818e371b9e22cc48890111c4200d404891e1017f090c1488fa68123009c8758d4908e607fc09d40239a5e00846a7802300161bd471080bf094a022401381d3012e234446987670c3635ec49f887d1292497c7ea87131a9600040e485e1035609240c784611a9a0a542398d3310b20242044cd2f03f2022482340bf8046365469780150a6602fc1b581f9057e076c2a8923b027a03446bc878103dd02fe0118533005e00840058e211a5e00546a78027012e1dec0ee80bf1a92481c4318d6508e6047c1e68189159902fe05d80bf17ea2b347c5857f0b121342011c2b11a5e008400a8d4f0206008c6af8e0121da009c04b8f1b017e035409a802f0ef603bc764875b02322fec5fa8acd115a030423c8120818330140138be310c6219c20587c10cfa19ec5ce81b10182069a090c215162604e453a40ef804e1dec01f8015186a01d409e88fb1206147c46c88b30296103420c812081ab353c0118d5f004e025c010834300ea23ec71b8e0d11b2244449e80d5094a4a6206ac34321da353c6af8027017e38046978021002a00bc3bd813d01de04841c5841301aa0c2c0fd8c7e824338846a783c1078a0a0c3d3868f098a130429540ef804e1134203840304ed01d630d91c70cc21dec28f813c8047) (q (ReplayFast.packedGroup 6 0x3b843b3894900723994002404b8a26002c065803706923b844688049007208c430e85f3008e00143218d7b20da065412b8090808f00140058049019600e41188513006e0d2477088d10c3a17cc32188d3020a006c01281611c6a002c118810501960d2477088d3004a05846ca88d120f200144a0823b0e4500de00580cb0a26041400d8005005e009c11880150a661dec0b2813d021a0d0c1ac836d1dc223444699079001a05e404784ab006e00940b0823b109900de002800d0196009c018824d04d60a3c13f823d01760f6481b401b8a2601840128d2f003e016400d803700160414065823102be14cc009834902ed00de0308d2f00b2002c065823106860234289403391ea0c6c2d34029801a0012011c6450db60dda004c5250eda23ec6bd849312ba36940cc83431ce640ca003ce37007634fc003802502aa1282003c03b00b6001c08180090cde18146a3400980b600ec0038643020e040c4488e3700760864778825a800f179433785ef10d5001601b8009000e00146a340098046411a002c007000a0e8401b80051ca600cc0c780251a9e00246af8d77020a0c5c37b806b05e5002601b80051ca600cc0038e211a9e002413d8029110a222471b88a1023a002c37e85290e560242004c037000a394c019818f004a0e2c1cf8105062e1bdc7c64005800e486c30d8037000a43141c5900d0522353c86082b1057e357c003804b0012037407281cf0b0a3654023804120ca354c10b806e80970c5c08288851c6e1d9c24e849905da04fc8d240098c3600dc0028d4f2182063c6af8317020a07a4012807b001201dc24e4005804a00dc6a7805b01c200f426a80050946350c47d8903110e264c44d8029073e03a43b94037800e00da024c6f5019500e630280068053008c012805b01c20a0c7fb400180b6222444a80ad000201fa011c039127a00a40038037029e3bdc154861b00461a6a01cc007006e053c706921b1a85008e2f685e7000e00dc6a7883b0cce00f490d8023093a35ac1f64029800e00dc0a78dbf0c1a353c36786d50df5008e0038037029e186c90d803d093a38dc48289031136135400287c71dee10bc15480b3005a3bb40d680e3036e3c9406387bd0f0600bc43140078046001c01680611b7e3bdc6b281e121ea061c04c819d009e3d6c05c400780461f1c1c580070072411c333802911e900e6011802702e600e4003800b0fc2008c00386f3009643d201cc02700463bdc15480071a9e08fc468893f00721b6c3f0868c8073008c0b8402991a235ec14e4023800e008c01c805306923d3400380530092234449f8e21005209144014053804600e418d80290111012601c80291a5e008c47a81d31b3900e6014804922d100a605a8023005201f405f80530a3e016c0708049000e1bcc6a7803d007223ec48181931b9e226c1a182ef0ee606cc1c582a921a21e5a05ac07d01c200a40118007007a02a453387f511f613540ca800480fb014c02d8029004608c4003834900fa023601281051dc2004c469407d8692016c070803d0072148447d8903005e373c44d81e5015636b48b14053800e187407080490052008c0038053011a02d43ec87f500fa0d0c01e84d50316157c002407d8de601f439e40b5804600a40038053011a038428980a9807a0302048c03d0941023601786f3069201f439c873d0ed21f643f081d5007a3b640f2407d92ae373c0e340538052008c0038053069236944ae8957127e373c0f28e211a9a49c47aa405583962dba029c055000e1bcc3b680530e661f6439c834300b603840248029004600f427e80c102f60aa408491eb036a00cc07884d503063f4a02ac0070de61db402987330fb21ce41a1805b01c201240148023007a13f4060817b0552031c0da8b6e80a719744ae40518a320822024c0290046001c1a5810700a201542928049017e01f44ba8e6d00a501f66a786170c321b6c0684055800e0144011802900fa02fc4ba88d110f200ec1a58af105520154019407d80a2008c08385cd000d0146011800704ea014202acf4d0a25014e2928da480a334bc0838d4f092a0402014c023000e009c3b5802901ba03840728585072e3652014c0070ed6009c011802900660c6402889750ece3a2c4a489612156177c294819880a3008c013802900660144862838b00a61d9c47a916880a7009c0f487ad0632235c1e4818f22d10146013802900661eb40118319000e1dac3798d4f0c3a014401e8053007200940c7808c80a7016c47d89031af6373c533889b12ba0bcc08481b30716434481a4051820a1eb418c876b0de603d401cc61d1b46144a019cd4f1a9a4702014c0070ed6009c01186f305520afc72986190fb602d449e8943125222846e287350e662bc405783430696147c01c81b51132058c00f810901fe07e2011c0071a9e002c03e8d5f01c2016c01d805300460aa472987db015a382405a4023804601f405480331a9e0e7c12f80290122001c029876b00a2357c070800b03fa09ec3d6805523d621d405b8191066e1a1467e8d0309d232c205bca4f0d0a28a202ac0551bba12ac29e8a3e8153024400380530ed6014403e839f04be353c6af80e100161bcc13480f914921b54729912b05861f640ec4091800e014c011878b0a25014e028807d073e097c0058d4f1abe016c0708007012209a407c80a90eda) (ReplayFast.packedGroup 6 0x14940b38103031e0a140918ed111460d0c1a590790dfa0e7c0418311097a006424b40138002040c1318126801700040128103031e0b4486d81228003000400d81db005a207c005802d0a25002e00d80290002004c02e800b0dee00b48338e590cb20012016c01b000236540ed803d021246bc00980290002006c02e90671cb2170c2528e9101ba001405188fb1c6e247c48284f3005a04c201ec0130052000400d8d9500ba419c72c85c3094a037416481db001605b402180a3002a0dac311844b071600f448289090ece245447a86f9013d010e009801b000200a402e90671cb236542e184a501ba38dc482803d89e612f417c401b803600f201bc4970e020076263851c803700a400d862300020dac009800500163eb400e923b0a66154422a813d0406070c3d787690dea181418c85ff0e1e254c47083c31ca60184863401d803600dc084801d002600a40008f871e8a010c708401d800a006c01b8d470f66002c18c84a5021200a4009800106d600548f581f301e200743ea8be900c2394c3288f4504fa2dd41c283830ade054c6bc40378026002c082801b005200143f58db48037006c01b8512807b004c0148001210900de00d803d0c3a148425088fb123e351c016c01300c200a432880011ca609f4005876d1011006e00d802d006e038c01480010a92004c39891e30ee500de01780130002072c200402d803600a40058105002600143f585108037004c000802d01ba038c0e5801b053100b600980290002006c2a4852123c613f200dc00b00261bdc014816f11a235ec06740138036144c000801303b6006c40f800b0052000400986f7006e0394016403780263654000807100161bdc0148001002600b6926800b020a004c0028029062e063c6bb80c920f60bca009c01b0a26006c01e802d0002002c118810501ee222401b923b0dee004a01bc02500b6037c031402d800a0a1402640138036002c118802500b60414009802d007a03dc44488d3005e00040e58037009a118c061403780160414014831705e60bc4328838b068609ba00dc01b22d200a4000801b249a000400d81db00520b2401b801506d6112c1c58d79089a188c033800b062e063c1e088d70ca21d9c07940378052006c000924d003600a4290800b0dee041425283171aee0bcc4688d7b21cd006e00284bf0002016c070801b006e00541b58049094a001400081cb1d46147c8f684fd1c6e0aa44828e3b00a900de00d80e1006e012606380fb017a01448f540378036001401b803500161bdc7a3812f06261db43028713129225540168056806f00dc00dc0e100b600a4000800b046204140128049002a0dac311803d0036030428f86f903850126012800b020a038402d8005097e1bdc024804d00fe22144448955114200b46ad80578002118c0e580290722111c22087d90fea0d0c29091f0809b00a400080328093002c0828005097e00a4000831704822214444876711420bcc17880ff07160d0c0b69153039609b2023c51907b500de01e85210c3a128447d802d000a35ec4ae891f110e002c37b8029050a00dc06f818d010212f46a380d90eda18147024037800a00a4000800b0396351c3b68605215636941a18fd280670a0c105402d80520004729401d8af6160c269401b807a1b2c8f640039ff637dc7ea40018066000c0008061005a006c14984850139006e01680290ca2002c00d8003007a007400a800102123d140218037045212b201bc0010006042400580cb003600a40028f4500861ecc016817f03e605d407884ad075a1f541338593220d00b60148001049a0184328800b0036000c01e801d0c460054002802d0212009c8f5803705260694049827d013a1acc25884d303e616ac2dc8763008603f41bd4037800647ac002800b005200040bf801b01961ecc252817501e20eb48bb8c3c803b1874290822b006d0006019805b007a006c0058049094a038400083490c3a148402c8201083205ea000c00b003600a40198001004e007436d86451a92029c02384bd0d2900760148623002a002c00d80030066000407084a500b600f40848027097e011c154801d0ca21b142da86cf0dbe13d401a89051c6e22448f68dad0156147c72e84731e5e06d4112804d02b5011e005801b008e00a4001803300020384252805b007a01240658af109fa00d444a8891129a241427985c30a8a38547a34001894a032c1c68059000a194402b82850552000202bc0cb0f6612fc3118015071a015c36681f302ea42743ea83ad1881000625f80e100022534731405980920d2430e8521232200da019d169000700a4023801b001601240658027000a000c0198d2f1aee304c945804b11ea3b6c1e783dd0ed21db446880151216218443184a5097e1b3c2df84f0806700940658105046200f40b0805b14ce21ac4a888fb113a01a2001c651000a032c082806102261fac836821b05263e6446888d30ece35ec43c88a5129200cc02c800300d342ec8f64033830a06840b6803280b300c404a80dd0ee5014e28f83430385013e0348ee080970c6c74088f4808f002c01c80ca806f032c1a491888037002c0658513006e0d2477088d110f235ec30e801b007200140248027046217cc3208643008e013c149906d009609f47cc801101221e2415e80af0a3e0dc48da404f8a26002c06580370692))) (q (ReplayFast.packedGroup 6 0xd8c764800f000a188c3288c131a5e38d485185b504fa0c0c30a84e1054e01047a2401d8006000400e800f005212940218e011a8e39cc01a801f004e19446978e352146121c2da86150c16087200ec003000200a425280431c02059c0818623007e2db402f89030ed222cc019400f8006001401486230ca2003c021825b03c640ac07184bf0039003e00180010052007c0df803b000a003c32880270ef6188c08180431c0240ac108802b0f66181418e851f0686052c45788ab1af6247c8b88090801f000c00080431c02012400f81bf007600a412d844f02d2170c071820f117a396c4488045001e02aa021c001000a007c1098043019501260008003003e040c0b381df1c0201144578d7b0071011600080030052188c00f8f6700a6075a01cd1c70001004e0008003004e37f47068d4300ea128c1a18012803f000c0008029003e00e48938107000a1fac6a3402d8c8600b400040438ece25247314039803e00a46f18001000a00540148103003e1faa019c003000206f40b5834302b9008600190f50abe15b409e401f8006007c89380010006041c019802106321bd400282850c0a1ecc7c386cf097e19c449689310ece2534179870f1aee1da40664033803e144c00080210dea00143218039046200b630d8e1d238d00866a3801f8052007c00dc0031c020d7c1cf801b22a9007e0008015005200940c7801f113a0ec200fc001046200943b3929723ee23d200ac029000636d2004c0150007000401f85290c3a128448188b30012007c010800320da390c3d440218012007c84280038002007c0048003007e14a430e84a111f6001432180331bae08c47d1401f8002000c01f85290c3a12846bd895d005a0d3400f8001000600fc294861d094223ec6e7802d03ce39cc1a68009120622cc117854f037205140b4851480130004001803f0a52187425088fb1b9e002437580290086008403c86f30282041c08b40218002010c294861d00b60082021c029001249340008003007e14a430e84a10052394c00486eb1af62574022838f1b92010c2fe85ff0de21ce439e91e90ed61f6403684650d9a07dc2694045800200fc294861d094200a47298009120622cc06d83bf07221f640da81b71ffd00ce0018d4680130004001803f0a5218742508d7b12ba00241a68d47003f36942894009806600248a08001007e14a430e84a111f6373c106400980020014001803f0a521874250801f0011010e001810a803f00040028643000600fc294861d0942007c47d4033800214a430e805b004200b60008003005a00fc294861d09420014004c39f093e0024289402d800200fc294861d094223ec6e78dbd12e9007e11888831a8d007600e818d0191006630287ab0b82257c338400785060a1410540038002040c001802f000e00642518005003e009c1a6803f0a521c0c14d88fb1206373c46c88b3029606d40f6800d005a3964087822d0302061422680451c7e0f1c71a87b3010e035a016c00d11b2221c25f806708c238d40a0808101ba035c1168087089a0c743d983ca80330004003800300ca007c29487031af6257400c86f3014208cc3b484cf011e140c2a0401f8002001c002800d0e0623ec6e786510201001e00080070076040c294861d1dba25a2009c001037e00ec12b814a8017003432886cf0dae0342003c0050032001c000800d0206002a003c0190052001400084bf01c2016c01d8e53002622144478891126e007410583910506001c5ed80ab0f56118c0da8fa4803b00044478937110a1ecc14280068033000c2884013804a01fc0428032801700146f18f2b0fd60e42001c00100321db437980a10032010c009801d0002000c00c876d0a4a07ac81182fb1221000e000801900861db437980130a4a059c08180050cae002c00684bf071e0b2425280672466000c3fa85c6803300040b381030032007c2f140198002006401686fd071e0ca4185834324c21c0a016c00102ce414c00fce2d0e0500660098019000a007600691408037007c188401980020c5c13a89748027000429281670206004c1a686651ecd004e000803b0a4a059c081801309460064379876d0086155c48889131cb6255448f8ecd028e050c1a181b5003a0e3c2318441088a1f6472a88710bbe18647b7870d00361ac435b81150f4e1eac0fa8694803b012400240198002149400984a30076059c0818005001a006401686fd071e0ca41858343003900b60008005001a00642928013094600ec0b38103069600760a38e5b1222000429281670aae154c0958eb10b7e1efc7f0401980020014006803b0032378c000852502ce040c1a586f71bd605ba00cc00102ce040c02d84bf01c2063c9144013800200ec292816702060064379876d00860014006860500920e3c009801d0686051c4558e5b123e2444389870d03820c4c0d08de4803b00041c7803b02ce040c00e83130e2625244a88e5b10fa3b340a1855508c606d42e08fda803b0c2c6c28707003a022a009c001001a15243028103004a12fc070801324520c4c0c28de5005a45443864049800200340398de2808700042928167069600f618d809b1dc10066000803b020614940b380190cca051a016c02501c207c4231819680330004002834b003203aa00dc7f51d4d0066000800506961bf41a1803b00b648440008613004a) (q (ReplayFast.packedGroup 4 0x38402d852303e600e427e89031c6e0aa444d8905001616fc2d584f3025a12fc011400b8002003c008803b046a066a003c003001e002400891eb0052188c07080050722002c32891e91ca612fc00386c3002e01b48df8d470bf20064113846503ee011a008c00f002600a43d48001001e00a400d801301a606fc10d80111c15004e0008003003606fc013801d020600ec02d802501c2004c05588951126383407b89930bd638041ba809080270004001801d0036009c3bd8103038a004c44a401b801e000401d801d003e006c010802b801a4212010c00f0006068c6b290f5054a3884010856d0946157c1a1835f021a3b8437a868f11a21d9c3d38d7b129212742ef87148037002400f80e101520014006801a803f144400ec0010a46007433288ec803b003c00180010a4600740b3810306be0e3c3328001001e002401d82390286118c814401d8002000c0b3803b0462077c00280150c0a0c6c37a801d0a4600b431180310ed2007c01584a3007223ec71b891f122246ac1294031801e00040048523002a1bd4002860502ce077c0258f1d009e0e2c4a483431cb634d48b290288057000c01885f9006d007e0008003020606f401983431079007600080150076016c0128001063602c411b400f8086000c00f8027003a1dec0148e010056) (ReplayFast.packedGroup 3 0x1480050012002c0008007001e304c697820525160f3c43140018002000c005877a800f00bc000c00f000600348c2800f000e000400684a503fe025c00080050052005408380c4801b00040148005001e059c2918141000e005400083470079002e0138007801e0014014924c800b00040078005000e002c06981bf00223b4c0494005801e0004002800d0022002c0ff8007112a233c7d18651020e0292005c00f000a00ac003c00b0002001c0df80e100b600ec05588951c1a00e2003c007001700442894007800600a48f380030002001c25180290c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529932 : (runProg 6 (evenMask 217) (s529932,get4 s529932 0) p529932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h21 h34 h35 h39 h40 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3256,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z792,Z4833,Z792,Z792⟩,⟨Z1557,Z5582,Z1557,Z1557⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z271,Z3328,Z271,Z271⟩,⟨(R u85 (R Z1075 u81 81) 85),(R Z5010 u76 76),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1657,Z5752,Z1657,Z1657⟩,Z2777⟩,⟨⟨Z406,Z3649,Z406,Z406⟩,⟨Z1271,Z5206,Z1271,Z1271⟩,⟨(R u109 Z2122 109),Z5868,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u109 Z664 109),(R Z4017 u39 39),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1429 84),Z5371,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 Z2321 109),Z3088⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3272,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z819,(R Z4868 u39 39),Z819,Z819⟩,⟨Z1573,(R Z5626 u39 39),Z1573,Z1573⟩,(R u113 Z2603 113)⟩,⟨⟨Z300,Z3415,Z300,Z300⟩,⟨Z1120,(R Z5047 u76 76),Z1120,Z1120⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5776,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,(R Z2813 u39 39)⟩,⟨⟨Z480,Z3765,Z480,Z480⟩,⟨Z1317,Z5245,Z1317,Z1317⟩,⟨(R u35 Z2197 35),Z5889,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2990⟩,⟨⟨Z711,Z4693,Z711,Z711⟩,⟨Z1485,Z5441,Z1485,Z1485⟩,(R u109 Z2363 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3293,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z967 84),Z4894,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1600,Z5678,Z1600,Z1600⟩,Z2681⟩,⟨⟨Z336,Z3471,Z336,Z336⟩,⟨(R u85 Z1170 85),Z5100,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u98 Z1956 98),Z5803,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2833⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,⟨Z1340,(R Z5286 u39 39),Z1340,Z1340⟩,(R Z2241 u99 99),Z3028⟩,⟨⟨Z747,Z4767,Z747,Z747⟩,⟨Z1521,Z5500,Z1521,Z1521⟩,(R u40 Z2452 40),Z3198⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3312,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1017 84),(R Z4928 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1633,Z5724,Z1633,Z1633⟩,Z2748⟩,⟨⟨(R u40 Z357 40),Z3604,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1225 84),Z5146,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u40 Z2043 40),(R Z5831 u39 39),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2875⟩,⟨⟨(R Z563 u76 76),Z3857,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,(R u106 Z2271 106),Z3048⟩,⟨⟨Z770,Z4795,Z770,Z770⟩,⟨Z1537,Z5537,Z1537,Z1537⟩,(R u49 Z2491 49),Z3229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3260,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z799,Z4844,Z799,Z799⟩,⟨Z1561,Z5593,Z1561,Z1561⟩,(R u113 Z2550 113)⟩,⟨⟨Z286,Z3375,Z286,Z286⟩,⟨(R u85 Z1104 85),(R Z5017 u76 76),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u98 Z1751 98),Z5757,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2782⟩,⟨⟨(R u65 Z434 65),Z3691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1282 u81 81),Z5222,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5873,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z2946⟩,⟨⟨Z682,(R Z4157 u39 39),Z682,Z682⟩,⟨(R Z1443 u76 76),Z5386,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u109 Z2325 109),Z3097⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z826 u76 76),Z4873,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1577,Z5643,Z1577,Z1577⟩,(R Z2626 u99 99)⟩,⟨⟨Z321,Z3422,Z321,Z321⟩,⟨Z1129,(R Z5053 u76 76),Z1129,Z1129⟩,⟨(R u98 Z1858 98),Z5781,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2818⟩,⟨⟨(R Z484 u42 42),Z3773,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,(R u35 Z2209 35),Z3002⟩,⟨⟨Z718,(R (R Z4743 u39 39) u76 76),Z718,Z718⟩,⟨(R u85 Z1490 85),Z5462,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u109 Z2409 109),Z3163⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3299,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),Z4898,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1604,Z5701,Z1604,Z1604⟩,(R u113 Z2713 113)⟩,⟨⟨Z343,Z3540,Z343,Z343⟩,⟨Z1175,(R Z5107 u39 39),Z1175,Z1175⟩,⟨(R u98 Z1969 98),Z5813,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2837⟩,⟨⟨Z537,Z3842,Z537,Z537⟩,⟨Z1354,Z5300,Z1354,Z1354⟩,Z2251,Z3032⟩,⟨⟨Z755,Z4773,Z755,Z755⟩,⟨Z1525,Z5504,Z1525,Z1525⟩,Z2468,Z3202⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3316,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1021 84),(R Z4933 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1639,(R Z5730 u39 39),Z1639,Z1639⟩,Z2755⟩,⟨⟨Z381,Z3610,Z381,Z381⟩,⟨Z1235,Z5163,Z1235,Z1235⟩,⟨(R u40 Z2047 40),(R Z5835 u39 39),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2889 u104 104)⟩,⟨⟨Z572,Z3868,Z572,Z572⟩,⟨Z1385,Z5331,Z1385,Z1385⟩,(R u106 Z2279 106),Z3052⟩,⟨⟨Z774,Z4802,Z774,Z774⟩,⟨Z1542,Z5549,Z1542,Z1542⟩,(R u49 Z2496 49),Z3239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3264,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z803,Z4855,Z803,Z803⟩,⟨Z1565,Z5607,Z1565,Z1565⟩,(R u113 Z2555 113)⟩,⟨⟨Z291,Z3382,Z291,Z291⟩,⟨(R u85 Z1109 85),(R (R Z5031 u39 39) u76 76),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5762 u39 39),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z2786⟩,⟨⟨(R u65 Z447 65),Z3725,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),Z5230,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5877,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R Z2969 u42 42)⟩,⟨⟨Z695,(R Z4521 u39 39),Z695,Z695⟩,⟨(R u85 Z1475 85),(R Z5394 u39 39),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u45 Z2339 45),Z3102⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3281,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4878 u39 39),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5648,Z1582,Z1582⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z325 u39 39),Z3428,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u85 Z1158 85),Z5072,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u109 Z1905 109),Z5786,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2822⟩,⟨⟨(R u106 Z504 106),Z3813,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1326,(R Z5269 u39 39),Z1326,Z1326⟩,Z2222,Z3018⟩,⟨⟨Z722,Z4752,Z722,Z722⟩,⟨Z1503,Z5472,Z1503,Z1503⟩,(R u109 Z2419 109),Z3175⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3303,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),Z4902,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1610,(R Z5709 u39 39),Z1610,Z1610⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z347,Z3559,Z347,Z347⟩,⟨(R u20 Z1199 20),Z5114,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5823 u39 39),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z2842⟩,⟨⟨Z554,Z3848,Z554,Z554⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,(R Z2263 u42 42),Z3037⟩,⟨⟨Z759,Z4779,Z759,Z759⟩,⟨Z1529,Z5508,Z1529,Z1529⟩,Z2477,Z3207⟩⟩,⟨⟨⟨Z250,Z3320,Z250,Z250⟩,⟨(R u85 Z1057 85),(R Z4974 u76 76),(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1646,Z5744,Z1646,Z1646⟩,Z2760⟩,⟨⟨Z390,Z3617,Z390,Z390⟩,⟨Z1259,(R Z5170 u39 39),Z1259,Z1259⟩,⟨(R u40 (R Z2051 u39 39) 40),Z5854,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,Z2893⟩,⟨⟨(R u109 Z648 109),Z3886,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1389,Z5354,Z1389,Z1389⟩,(R Z2293 u76 76),Z3064⟩,⟨⟨Z778,Z4809,Z778,Z778⟩,⟨Z1548,(R Z5561 u39 39),Z1548,Z1548⟩,(R u49 Z2503 49),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R Z4860 u39 39),Z811,Z811⟩,⟨Z1569,Z5616,Z1569,Z1569⟩,(R u49 Z2586 49)⟩,⟨⟨Z296,Z3388,Z296,Z296⟩,⟨Z1116,(R (R Z5035 u39 39) u76 76),Z1116,Z1116⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),(R Z5766 u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,Z2809⟩,⟨⟨Z459,Z3730,Z459,Z459⟩,⟨Z1295,(R Z5239 u39 39),Z1295,Z1295⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5885,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u106 Z2975 106)⟩,⟨⟨Z702,(R Z4633 u39 39),Z702,Z702⟩,⟨Z1480,Z5417,Z1480,Z1480⟩,(R u109 Z2359 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z88,Z3286,Z88,Z88⟩,⟨(R u84 Z922 84),(R Z4882 u39 39),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1590,Z5658,Z1590,Z1590⟩,(R u84 Z2672 84)⟩,⟨⟨Z332,Z3456,Z332,Z332⟩,⟨(R u85 Z1166 85),(R Z5080 u39 39),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u109 Z1917 109),(R Z5792 u39 39),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2829⟩,⟨⟨Z519,Z3818,Z519,Z519⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,(R Z2237 u99 99),Z3023⟩,⟨⟨Z730,Z4759,Z730,Z730⟩,⟨Z1515,(R Z5484 u39 39),Z1515,Z1515⟩,(R u109 Z2423 109),Z3189⟩⟩,⟨⟨⟨Z194,Z3307,Z194,Z194⟩,⟨(R u84 Z1013 84),(R (R Z4913 u39 39) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1628,Z5720,Z1628,Z1628⟩,Z2736⟩,⟨⟨Z351,Z3599,Z351,Z351⟩,⟨(R u84 Z1215 84),Z5135,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5827 u39 39),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,Z2867⟩,⟨⟨(R Z559 u76 76),Z3853,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1377,Z5310,Z1377,Z1377⟩,Z2267,Z3044⟩,⟨⟨Z764,Z4787,Z764,Z764⟩,⟨Z1533,Z5520,Z1533,Z1533⟩,(R Z2485 u104 104),Z3211⟩⟩,⟨⟨⟨Z267,Z3324,Z267,Z267⟩,⟨(R u85 (R Z1070 u81 81) 85),(R Z4989 u76 76),(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1653,Z5748,Z1653,Z1653⟩,Z2773⟩,⟨⟨(R Z402 u104 104),Z3642,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1264,Z5186,Z1264,Z1264⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5864,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z657 109),Z3890,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u20 Z1411 20),Z5367,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u109 Z2317 109),Z3081⟩,⟨⟨Z784,(R Z4818 u39 39),Z784,Z784⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,(R u113 Z2508 113),Z3250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3257,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z4836,Z795,Z795⟩,⟨Z1558,Z5583,Z1558,Z1558⟩,Z2522⟩,⟨⟨Z272,Z3337,Z272,Z272⟩,⟨Z1076,(R Z5011 u76 76),Z1076,Z1076⟩,⟨Z1658,(R Z5753 u39 39),Z1658,Z1658⟩,Z2779⟩,⟨⟨(R u1 Z408 1),Z3651,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1273,Z5213,Z1273,Z1273⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5869,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z665,Z4033,Z665,Z665⟩,⟨(R u84 Z1431 84),Z5372,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2322 109),Z3090⟩⟩,⟨⟨⟨Z35,Z3273,Z35,Z35⟩,⟨Z823,Z4870,Z823,Z823⟩,⟨Z1574,(R Z5627 u39 39),Z1574,Z1574⟩,(R u113 Z2612 113)⟩,⟨⟨Z303,Z3417,Z303,Z303⟩,⟨Z1121,(R Z5048 u76 76),Z1121,Z1121⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,Z2815⟩,⟨⟨(R Z481 u42 42),Z3767,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1318,Z5253,Z1318,Z1318⟩,⟨(R u35 Z2198 35),Z5890,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u106 Z2991 106)⟩,⟨⟨Z712,(R Z4733 u76 76),Z712,Z712⟩,⟨Z1486,Z5453,Z1486,Z1486⟩,(R u109 Z2364 109),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3295,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z4895,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1601,(R Z5682 u39 39),Z1601,Z1601⟩,(R u49 Z2682 49)⟩,⟨⟨Z340,Z3472,Z340,Z340⟩,⟨(R u85 Z1171 85),Z5101,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u98 Z1957 98),Z5807,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2834⟩,⟨⟨Z534,Z3824,Z534,Z534⟩,⟨Z1341,(R Z5287 u39 39),Z1341,Z1341⟩,Z2242,Z3029⟩,⟨⟨Z751,Z4769,Z751,Z751⟩,⟨Z1522,Z5501,Z1522,Z1522⟩,(R u40 Z2453 40),Z3199⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3313,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1018 84),(R (R Z4929 u39 39) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1635,(R Z5727 u39 39),Z1635,Z1635⟩,Z2750⟩,⟨⟨(R u40 Z362 40),Z3606,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u84 Z1226 84),Z5147,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u40 Z2044 40),(R Z5832 u39 39),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2877⟩,⟨⟨Z564,Z3858,Z564,Z564⟩,⟨Z1382,(R Z5319 u39 39),Z1382,Z1382⟩,Z2273,Z3049⟩,⟨⟨Z771,Z4797,Z771,Z771⟩,⟨Z1539,Z5539,Z1539,Z1539⟩,(R u49 Z2492 49),Z3232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3261,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z800,Z4850,Z800,Z800⟩,⟨Z1562,Z5603,Z1562,Z1562⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z287,Z3376,Z287,Z287⟩,⟨(R u85 Z1105 85),(R (R Z5021 u39 39) u76 76),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5758,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,Z2783⟩,⟨⟨(R u65 Z440 65),Z3692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u81 81),Z5226,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5874,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,Z2959⟩,⟨⟨Z683,(R Z4221 u39 39),Z683,Z683⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,(R u109 Z2326 109),Z3099⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3278,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z827,Z4874,Z827,Z827⟩,⟨Z1578,Z5644,Z1578,Z1578⟩,(R u20 Z2648 20)⟩,⟨⟨(R Z322 u39 39),Z3424,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1149,(R Z5055 u76 76),Z1149,Z1149⟩,⟨(R u98 Z1859 98),Z5782,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2819⟩,⟨⟨(R Z485 u42 42),Z3774,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1322,Z5264,Z1322,Z1322⟩,Z2218,Z3005⟩,⟨⟨Z719,(R Z4745 u76 76),Z719,Z719⟩,⟨(R u85 Z1491 85),Z5463,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R u109 Z2410 109),Z3169⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3300,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u20 Z1000 20),Z4899,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1605,Z5704,Z1605,Z1605⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z344,Z3553,Z344,Z344⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨(R Z1974 u104 104),Z5814,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2838⟩,⟨⟨Z538,Z3843,Z538,Z538⟩,⟨Z1357,Z5303,Z1357,Z1357⟩,Z2252,Z3033⟩,⟨⟨Z756,Z4774,Z756,Z756⟩,⟨Z1526,Z5505,Z1526,Z1526⟩,Z2471,Z3204⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3317,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z1022 84),(R Z4941 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1640,(R Z5731 u39 39),Z1640,Z1640⟩,Z2756⟩,⟨⟨Z382,Z3612,Z382,Z382⟩,⟨Z1236,Z5164,Z1236,Z1236⟩,⟨(R u40 Z2048 40),(R Z5836 u39 39),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z2890 u104 104)⟩,⟨⟨Z575,Z3880,Z575,Z575⟩,⟨Z1386,Z5338,Z1386,Z1386⟩,(R u106 Z2280 106),Z3053⟩,⟨⟨Z775,Z4804,Z775,Z775⟩,⟨Z1543,(R Z5551 u39 39),Z1543,Z1543⟩,(R u49 Z2498 49),Z3241⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3265,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z805,Z4856,Z805,Z805⟩,⟨Z1566,(R Z5609 u39 39),Z1566,Z1566⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z293,Z3384,Z293,Z293⟩,⟨(R u85 Z1110 85),(R (R Z5032 u39 39) u76 76),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u98 Z1757 98),(R Z5763 u39 39),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2787⟩,⟨⟨(R u65 Z449 65),Z3726,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1288,Z5232,Z1288,Z1288⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5879,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R Z2970 u42 42)⟩,⟨⟨Z697,(R Z4557 u39 39),Z697,Z697⟩,⟨Z1477,Z5408,Z1477,Z1477⟩,(R u109 (R u106 Z2356 106) 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3282,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z894 20),(R Z4879 u39 39),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1584,Z5649,Z1584,Z1584⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z326 u39 39),Z3430,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u85 Z1159 85),Z5074,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u109 Z1906 109),Z5787,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2823⟩,⟨⟨(R Z506 u76 76),Z3814,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1331,Z5272,Z1331,Z1331⟩,Z2225,Z3020⟩,⟨⟨Z723,Z4753,Z723,Z723⟩,⟨Z1504,(R Z5473 u39 39),Z1504,Z1504⟩,(R u109 Z2420 109),Z3176⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3304,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),(R Z4905 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1616,Z5712,Z1616,Z1616⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z348,Z3560,Z348,Z348⟩,⟨(R u84 Z1209 84),Z5127,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5824 u39 39),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u40 Z2843 40)⟩,⟨⟨Z556,Z3849,Z556,Z556⟩,⟨Z1371,Z5307,Z1371,Z1371⟩,(R Z2264 u42 42),Z3038⟩,⟨⟨Z760,Z4780,Z760,Z760⟩,⟨Z1530,Z5516,Z1530,Z1530⟩,Z2480,Z3208⟩⟩,⟨⟨⟨Z256,Z3321,Z256,Z256⟩,⟨(R u85 Z1063 85),(R Z4975 u76 76),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1648,Z5745,Z1648,Z1648⟩,Z2763⟩,⟨⟨Z393,Z3618,Z393,Z393⟩,⟨Z1260,(R Z5171 u39 39),Z1260,Z1260⟩,⟨(R u40 (R Z2052 u39 39) 40),Z5856,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u109 Z651 109),Z3887,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1390,Z5363,Z1390,Z1390⟩,(R u109 Z2313 109),Z3077⟩,⟨⟨Z779,Z4810,Z779,Z779⟩,⟨Z1549,(R Z5562 u39 39),Z1549,Z1549⟩,(R u49 (R Z2505 u33 33) 49),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3269,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,Z4862,Z812,Z812⟩,⟨Z1570,Z5619,Z1570,Z1570⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z297,Z3390,Z297,Z297⟩,⟨Z1117,(R Z5042 u76 76),Z1117,Z1117⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R Z5767 u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,(R Z2810 u39 39)⟩,⟨⟨Z460,Z3732,Z460,Z460⟩,⟨Z1298,Z5241,Z1298,Z1298⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5886,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u106 Z2984 106)⟩,⟨⟨Z705,(R Z4637 u39 39),Z705,Z705⟩,⟨(R u85 Z1481 85),Z5418,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u109 (R u106 Z2360 106) 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3288,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z924 84),Z4889,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1593,(R Z5664 u39 39),Z1593,Z1593⟩,(R u84 Z2673 84)⟩,⟨⟨Z333,Z3465,Z333,Z333⟩,⟨(R u85 Z1167 85),Z5090,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R Z1920 u97 97),(R Z5793 u39 39),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2830⟩,⟨⟨Z522,Z3820,Z522,Z522⟩,⟨Z1337,(R Z5277 u39 39),Z1337,Z1337⟩,Z2238,Z3024⟩,⟨⟨Z732,(R Z4760 u39 39),Z732,Z732⟩,⟨Z1516,(R Z5486 u39 39),Z1516,Z1516⟩,(R u109 Z2424 109),Z3193⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3308,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1014 84),(R Z4915 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1629,Z5721,Z1629,Z1629⟩,Z2742⟩,⟨⟨Z352,Z3601,Z352,Z352⟩,⟨(R u84 Z1219 84),Z5139,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2029 u99 99),(R Z5828 u39 39),(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2868⟩,⟨⟨(R Z560 u76 76),Z3854,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1378,Z5311,Z1378,Z1378⟩,(R Z2268 u42 42),Z3045⟩,⟨⟨Z767,Z4788,Z767,Z767⟩,⟨Z1534,(R Z5524 u39 39),Z1534,Z1534⟩,(R Z2486 u104 104),Z3216⟩⟩,⟨⟨⟨Z268,Z3325,Z268,Z268⟩,⟨(R u85 (R Z1071 u81 81) 85),(R Z4997 u76 76),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1654,Z5749,Z1654,Z1654⟩,Z2774⟩,⟨⟨(R Z403 u104 104),Z3644,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1265,Z5188,Z1265,Z1265⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5865,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z659 109),Z3891,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u20 Z1414 20),Z5368,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u109 Z2318 109),Z3084⟩,⟨⟨Z785,Z4821,Z785,Z785⟩,⟨Z1554,Z5574,Z1554,Z1554⟩,(R u113 Z2511 113),Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,Z4837,Z796,Z796⟩,⟨Z1559,Z5585,Z1559,Z1559⟩,(R u49 Z2527 49)⟩,⟨⟨Z273,Z3372,Z273,Z273⟩,⟨Z1096,(R (R Z5013 u39 39) u76 76),Z1096,Z1096⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5755,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2780⟩,⟨⟨(R u1 Z414 1),Z3689,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R Z5214 u39 39),Z1274,Z1274⟩,⟨(R u106 Z2165 106),Z5870,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z671,(R Z4049 u76 76),Z671,Z671⟩,⟨(R u84 Z1435 84),(R Z5374 u39 39),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u109 Z2323 109),Z3091⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u76 76),Z4871,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1575,(R Z5628 u39 39),Z1575,Z1575⟩,(R u113 Z2614 113)⟩,⟨⟨Z308,Z3418,Z308,Z308⟩,⟨Z1122,(R Z5050 u76 76),Z1122,Z1122⟩,⟨(R u40 (R u35 Z1823 35) 40),Z5779,(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,Z2816⟩,⟨⟨(R Z482 u42 42),Z3769,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1319,Z5254,Z1319,Z1319⟩,Z2199,Z2994⟩,⟨⟨Z714,(R Z4734 u76 76),Z714,Z714⟩,⟨(R u85 Z1487 85),(R Z5456 u39 39),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u109 Z2365 109),Z3153⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3297,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z4896,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1602,(R Z5683 u39 39),Z1602,Z1602⟩,(R u113 Z2708 113)⟩,⟨⟨Z341,Z3473,Z341,Z341⟩,⟨Z1173,Z5102,Z1173,Z1173⟩,⟨(R u98 Z1967 98),Z5808,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2835⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,⟨Z1344,(R Z5288 u39 39),Z1344,Z1344⟩,Z2248,Z3030⟩,⟨⟨Z752,Z4770,Z752,Z752⟩,⟨Z1523,Z5502,Z1523,Z1523⟩,(R u40 Z2455 40),Z3200⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3314,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1019 84),(R Z4931 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1636,(R Z5728 u39 39),Z1636,Z1636⟩,Z2751⟩,⟨⟨(R u40 Z368 40),Z3608,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u84 Z1227 84),(R Z5149 u39 39),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u40 Z2045 40),(R Z5833 u39 39),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2881⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,⟨Z1383,Z5325,Z1383,Z1383⟩,Z2274,Z3050⟩,⟨⟨Z772,Z4800,Z772,Z772⟩,⟨Z1540,Z5540,Z1540,Z1540⟩,(R u49 Z2494 49),Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3262,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z801,(R Z4851 u39 39),Z801,Z801⟩,⟨Z1563,Z5605,Z1563,Z1563⟩,(R u113 Z2553 113)⟩,⟨⟨Z288,Z3378,Z288,Z288⟩,⟨(R u85 Z1106 85),(R Z5025 u76 76),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5759,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,Z2784⟩,⟨⟨(R u65 Z443 65),Z3694,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1285 u81 81),(R Z5227 u39 39),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2174 106),Z5875,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z2967 u42 42)⟩,⟨⟨Z685,Z4269,Z685,Z685⟩,⟨Z1448,Z5389,Z1448,Z1448⟩,(R u109 Z2327 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3279,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z828 u76 76),Z4875,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1579,Z5645,Z1579,Z1579⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z323 u39 39),Z3425,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1151 u21 21),Z5058,(R Z1151 u21 21),(R Z1151 u21 21)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5784,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2820⟩,⟨⟨(R u106 Z492 106),Z3810,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,Z2219,Z3006⟩,⟨⟨Z720,(R Z4746 u76 76),Z720,Z720⟩,⟨Z1496,(R Z5465 u39 39),Z1496,Z1496⟩,(R u109 Z2411 109),Z3171⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3301,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1007 84),Z4900,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1606,Z5706,Z1606,Z1606⟩,(R u113 Z2718 113)⟩,⟨⟨Z345,Z3555,Z345,Z345⟩,⟨(R u20 Z1187 20),Z5112,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2019,Z5815,Z2019,Z2019⟩,Z2839⟩,⟨⟨Z550,Z3845,Z550,Z550⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,Z2261,Z3034⟩,⟨⟨Z757,Z4775,Z757,Z757⟩,⟨Z1527,Z5506,Z1527,Z1527⟩,Z2473,Z3205⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3318,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1051 85),(R Z4950 u76 76),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1642,Z5738,Z1642,Z1642⟩,Z2757⟩,⟨⟨Z384,Z3613,Z384,Z384⟩,⟨Z1256,(R Z5168 u39 39),Z1256,Z1256⟩,⟨(R u40 Z2049 40),(R Z5837 u39 39),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z2891 u104 104)⟩,⟨⟨Z578,Z3881,Z578,Z578⟩,⟨Z1387,Z5341,Z1387,Z1387⟩,(R u106 Z2282 106),Z3055⟩,⟨⟨Z776,(R Z4805 u39 39),Z776,Z776⟩,⟨Z1546,Z5555,Z1546,Z1546⟩,(R u49 Z2499 49),Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z806,Z4857,Z806,Z806⟩,⟨Z1567,Z5612,Z1567,Z1567⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z294,Z3385,Z294,Z294⟩,⟨(R u85 Z1111 85),(R (R Z5033 u39 39) u76 76),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5764 u39 39),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,Z2796⟩,⟨⟨(R u65 Z452 65),Z3727,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1291,Z5234,Z1291,Z1291⟩,⟨(R u106 Z2178 106),Z5880,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z2971 u42 42)⟩,⟨⟨Z699,Z4605,Z699,Z699⟩,⟨(R u85 Z1478 85),Z5413,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u109 Z2357 109),Z3104⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3283,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z920 84),(R Z4880 u39 39),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1588,Z5651,Z1588,Z1588⟩,(R u84 Z2669 84)⟩,⟨⟨Z330,Z3434,Z330,Z330⟩,⟨Z1164,Z5077,Z1164,Z1164⟩,⟨(R u109 Z1911 109),(R Z5790 u39 39),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2827⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨Z1333,Z5273,Z1333,Z1333⟩,Z2234,Z3021⟩,⟨⟨Z724,Z4754,Z724,Z724⟩,⟨Z1511,Z5477,Z1511,Z1511⟩,(R u109 Z2421 109),Z3186⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3305,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1011 84),(R Z4907 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1622,Z5715,Z1622,Z1622⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z349,Z3561,Z349,Z349⟩,⟨(R u84 Z1213 84),Z5128,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2026 u99 99) u104 104),(R Z5825 u39 39),(R (R Z2026 u99 99) u104 104),(R (R Z2026 u99 99) u104 104)⟩,(R u40 Z2848 40)⟩,⟨⟨Z557,Z3850,Z557,Z557⟩,⟨Z1373,Z5308,Z1373,Z1373⟩,(R Z2265 u42 42),Z3042⟩,⟨⟨Z761,Z4782,Z761,Z761⟩,⟨Z1531,Z5518,Z1531,Z1531⟩,(R Z2482 u104 104),Z3209⟩⟩,⟨⟨⟨Z262,Z3322,Z262,Z262⟩,⟨(R u85 Z1064 85),(R Z4976 u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1651,Z5746,Z1651,Z1651⟩,Z2764⟩,⟨⟨Z400,Z3619,Z400,Z400⟩,⟨Z1261,Z5180,Z1261,Z1261⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5858,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z653 109),Z3888,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1392,Z5364,Z1392,Z1392⟩,(R u109 Z2315 109),Z3079⟩,⟨⟨Z781,Z4811,Z781,Z781⟩,⟨Z1550,(R Z5563 u39 39),Z1550,Z1550⟩,(R u113 Z2506 113),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,Z4863,Z813,Z813⟩,⟨Z1571,Z5621,Z1571,Z1571⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z298,Z3412,Z298,Z298⟩,⟨Z1118,(R Z5043 u76 76),Z1118,Z1118⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5774,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,(R Z2811 u39 39)⟩,⟨⟨Z470,Z3756,Z470,Z470⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R u106 Z2185 106),Z5887,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z2985⟩,⟨⟨Z708,Z4677,Z708,Z708⟩,⟨(R u85 Z1482 85),Z5428,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u109 (R u106 Z2361 106) 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3289,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z934 u81 81),Z4890,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1594,Z5670,Z1594,Z1594⟩,(R u84 Z2674 84)⟩,⟨⟨Z334,Z3469,Z334,Z334⟩,⟨(R u85 Z1168 85),Z5091,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1924,(R Z5795 u39 39),Z1924,Z1924⟩,Z2831⟩,⟨⟨Z531,Z3821,Z531,Z531⟩,⟨Z1338,Z5281,Z1338,Z1338⟩,(R Z2239 u99 99),Z3025⟩,⟨⟨Z738,Z4763,Z738,Z738⟩,⟨Z1518,(R Z5487 u39 39),Z1518,Z1518⟩,Z2433,Z3195⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1015 84),(R Z4919 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1630,Z5722,Z1630,Z1630⟩,Z2743⟩,⟨⟨Z353,Z3602,Z353,Z353⟩,⟨(R u84 Z1220 84),(R Z5140 u39 39),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u40 Z2041 40),(R Z5829 u39 39),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2870⟩,⟨⟨(R Z561 u76 76),Z3855,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1379,Z5312,Z1379,Z1379⟩,(R u106 Z2269 106),Z3046⟩,⟨⟨Z768,Z4790,Z768,Z768⟩,⟨Z1535,Z5527,Z1535,Z1535⟩,(R Z2487 u104 104),Z3218⟩⟩,⟨⟨⟨Z269,Z3326,Z269,Z269⟩,⟨(R u85 (R Z1072 u81 81) 85),(R (R Z5004 u39 39) u76 76),(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1655,Z5750,Z1655,Z1655⟩,Z2775⟩,⟨⟨(R Z404 u104 104),Z3645,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1267,Z5189,Z1267,Z1267⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5866,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z660 109),Z3892,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1422 84),Z5369,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u109 Z2319 109),Z3085⟩,⟨⟨Z788,Z4824,Z788,Z788⟩,⟨Z1555,Z5577,Z1555,Z1555⟩,(R u113 Z2512 113),Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3259,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R Z4841 u39 39),Z798,Z798⟩,⟨Z1560,Z5586,Z1560,Z1560⟩,(R u113 Z2549 113)⟩,⟨⟨Z285,Z3373,Z285,Z285⟩,⟨(R Z1101 u21 21),(R Z5016 u76 76),(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨(R u98 Z1750 98),Z5756,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2781⟩,⟨⟨(R u1 Z420 1),Z3690,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1277,Z5220,Z1277,Z1277⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5871,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z676,(R (R Z4089 u39 39) u76 76),Z676,Z676⟩,⟨(R u84 Z1438 84),Z5380,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2324 109),Z3095⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3275,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z825 u76 76),Z4872,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1576,Z5640,Z1576,Z1576⟩,(R u113 Z2616 113)⟩,⟨⟨Z314,Z3420,Z314,Z314⟩,⟨Z1128,(R Z5052 u76 76),Z1128,Z1128⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5780,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,Z2817⟩,⟨⟨(R Z483 u42 42),Z3771,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1320,(R Z5260 u39 39),Z1320,Z1320⟩,(R u35 Z2206 35),Z2999⟩,⟨⟨Z717,(R Z4736 u76 76),Z717,Z717⟩,⟨(R u85 Z1488 85),Z5459,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u45 Z2394 45),Z3158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3298,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4897,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1603,Z5699,Z1603,Z1603⟩,(R u113 Z2712 113)⟩,⟨⟨Z342,Z3531,Z342,Z342⟩,⟨Z1174,Z5104,Z1174,Z1174⟩,⟨(R u98 Z1968 98),Z5812,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2836⟩,⟨⟨Z536,Z3830,Z536,Z536⟩,⟨Z1353,(R Z5290 u39 39),Z1353,Z1353⟩,Z2249,Z3031⟩,⟨⟨Z753,Z4771,Z753,Z753⟩,⟨Z1524,Z5503,Z1524,Z1524⟩,Z2467,Z3201⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3315,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z1020 84),(R Z4932 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1638,(R Z5729 u39 39),Z1638,Z1638⟩,Z2753⟩,⟨⟨Z380,Z3609,Z380,Z380⟩,⟨Z1232,Z5151,Z1232,Z1232⟩,⟨(R u40 Z2046 40),(R Z5834 u39 39),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2887 u104 104)⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,⟨Z1384,Z5329,Z1384,Z1384⟩,Z2276,Z3051⟩,⟨⟨Z773,Z4801,Z773,Z773⟩,⟨Z1541,(R Z5543 u39 39),Z1541,Z1541⟩,(R u49 Z2495 49),Z3238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,Z4854,Z802,Z802⟩,⟨Z1564,Z5606,Z1564,Z1564⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z289,Z3380,Z289,Z289⟩,⟨(R u85 Z1108 85),(R (R Z5030 u39 39) u76 76),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5760,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,Z2785⟩,⟨⟨(R u65 Z446 65),Z3696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1286 u81 81),Z5229,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u106 Z2175 106),Z5876,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2968⟩,⟨⟨Z688,(R Z4481 u39 39),Z688,Z688⟩,⟨Z1474,(R Z5392 u39 39),Z1474,Z1474⟩,(R u109 Z2328 109),Z3101⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z829 u76 76),(R Z4877 u39 39),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1581,Z5646,Z1581,Z1581⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z324 u39 39),Z3427,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u85 Z1157 85),Z5062,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u109 Z1899 109),Z5785,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2821⟩,⟨⟨(R u106 Z495 106),Z3811,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1324,Z5268,Z1324,Z1324⟩,Z2221,Z3009⟩,⟨⟨Z721,(R Z4747 u76 76),Z721,Z721⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,(R u109 Z2412 109),Z3173⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3302,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1008 84),Z4901,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1609,Z5708,Z1609,Z1609⟩,(R u113 Z2719 113)⟩,⟨⟨Z346,Z3557,Z346,Z346⟩,⟨(R u20 Z1193 20),Z5113,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2023,Z5816,Z2023,Z2023⟩,Z2840⟩,⟨⟨Z551,Z3847,Z551,Z551⟩,⟨Z1368,Z5305,Z1368,Z1368⟩,Z2262,Z3035⟩,⟨⟨Z758,(R Z4776 u39 39),Z758,Z758⟩,⟨Z1528,Z5507,Z1528,Z1528⟩,Z2474,Z3206⟩⟩,⟨⟨⟨Z247,Z3319,Z247,Z247⟩,⟨(R u85 Z1053 85),(R Z4961 u76 76),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1644,Z5743,Z1644,Z1644⟩,Z2759⟩,⟨⟨Z387,Z3616,Z387,Z387⟩,⟨Z1257,(R Z5169 u39 39),Z1257,Z1257⟩,⟨(R u40 Z2050 40),Z5853,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z2892 u104 104)⟩,⟨⟨Z590,Z3885,Z590,Z590⟩,⟨Z1388,Z5352,Z1388,Z1388⟩,Z2285,Z3058⟩,⟨⟨Z777,Z4808,Z777,Z777⟩,⟨Z1547,Z5557,Z1547,Z1547⟩,(R u49 Z2501 49),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z807,Z4858,Z807,Z807⟩,⟨Z1568,Z5615,Z1568,Z1568⟩,Z2575⟩,⟨⟨Z295,Z3386,Z295,Z295⟩,⟨(R u85 Z1112 85),(R (R Z5034 u39 39) u76 76),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5765 u39 39),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R Z2808 u39 39)⟩,⟨⟨Z455,Z3729,Z455,Z455⟩,⟨Z1294,Z5238,Z1294,Z1294⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5881,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R Z2972 u42 42)⟩,⟨⟨Z700,(R Z4625 u39 39),Z700,Z700⟩,⟨Z1479,Z5415,Z1479,Z1479⟩,(R u109 Z2358 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3284,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z921 84),(R Z4881 u39 39),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1589,Z5652,Z1589,Z1589⟩,(R u84 Z2670 84)⟩,⟨⟨Z331,Z3455,Z331,Z331⟩,⟨Z1165,Z5079,Z1165,Z1165⟩,⟨(R u109 Z1912 109),(R Z5791 u39 39),(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2828⟩,⟨⟨Z518,Z3817,Z518,Z518⟩,⟨Z1335,Z5274,Z1335,Z1335⟩,(R Z2236 u99 99),Z3022⟩,⟨⟨Z729,Z4757,Z729,Z729⟩,⟨Z1514,(R Z5483 u39 39),Z1514,Z1514⟩,(R u109 Z2422 109),Z3188⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3306,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1012 84),(R Z4910 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1627,(R Z5717 u39 39),Z1627,Z1627⟩,Z2734⟩,⟨⟨Z350,Z3598,Z350,Z350⟩,⟨(R u84 Z1214 84),Z5133,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z2027 u104 104),(R Z5826 u39 39),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u40 Z2854 40)⟩,⟨⟨Z558,Z3852,Z558,Z558⟩,⟨Z1374,Z5309,Z1374,Z1374⟩,(R Z2266 u42 42),Z3043⟩,⟨⟨Z762,Z4783,Z762,Z762⟩,⟨Z1532,Z5519,Z1532,Z1532⟩,(R Z2483 u104 104),Z3210⟩⟩,⟨⟨⟨Z263,Z3323,Z263,Z263⟩,⟨(R u85 Z1069 85),(R Z4986 u76 76),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1652,Z5747,Z1652,Z1652⟩,Z2771⟩,⟨⟨(R Z401 u104 104),Z3620,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1262,Z5183,Z1262,Z1262⟩,⟨(R u40 (R Z2054 u39 39) 40),Z5863,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u109 Z654 109),Z3889,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1393,(R Z5365 u39 39),Z1393,Z1393⟩,(R u109 Z2316 109),Z3080⟩,⟨⟨Z782,Z4812,Z782,Z782⟩,⟨Z1552,(R Z5564 u39 39),Z1552,Z1552⟩,(R u113 Z2507 113),Z3248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3271,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z818,Z4864,Z818,Z818⟩,⟨Z1572,Z5623,Z1572,Z1572⟩,(R u113 Z2602 113)⟩,⟨⟨Z299,Z3413,Z299,Z299⟩,⟨Z1119,(R Z5044 u76 76),Z1119,Z1119⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5775,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R Z2812 u39 39)⟩,⟨⟨Z471,Z3763,Z471,Z471⟩,⟨Z1315,Z5243,Z1315,Z1315⟩,⟨Z2189,Z5888,Z2189,Z2189⟩,(R u106 Z2988 106)⟩,⟨⟨Z709,Z4681,Z709,Z709⟩,⟨(R u85 Z1484 85),Z5438,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u109 (R u106 Z2362 106) 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3290,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z936,Z4891,Z936,Z936⟩,⟨Z1595,Z5675,Z1595,Z1595⟩,Z2675⟩,⟨⟨Z335,Z3470,Z335,Z335⟩,⟨(R u85 Z1169 85),Z5093,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u40 Z1940 40),Z5802,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2832⟩,⟨⟨Z532,Z3822,Z532,Z532⟩,⟨Z1339,Z5284,Z1339,Z1339⟩,(R Z2240 u99 99),Z3026⟩,⟨⟨Z741,Z4766,Z741,Z741⟩,⟨Z1520,Z5499,Z1520,Z1520⟩,Z2435,Z3197⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3311,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1016 84),(R Z4922 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1631,Z5723,Z1631,Z1631⟩,Z2745⟩,⟨⟨Z355,Z3603,Z355,Z355⟩,⟨(R u84 Z1221 84),Z5143,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u40 Z2042 40),(R Z5830 u39 39),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2871⟩,⟨⟨(R Z562 u76 76),Z3856,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1380,Z5316,Z1380,Z1380⟩,(R u106 Z2270 106),Z3047⟩,⟨⟨Z769,(R Z4791 u39 39),Z769,Z769⟩,⟨Z1536,Z5530,Z1536,Z1536⟩,(R u49 Z2490 49),Z3220⟩⟩,⟨⟨⟨Z270,Z3327,Z270,Z270⟩,⟨(R u85 (R Z1074 u81 81) 85),(R Z5007 u76 76),(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1656,Z5751,Z1656,Z1656⟩,Z2776⟩,⟨⟨(R Z405 u104 104),Z3647,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1268,Z5197,Z1268,Z1268⟩,⟨(R u109 Z2121 109),Z5867,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u109 Z663 109),Z4013,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 Z1425 84),Z5370,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u109 Z2320 109),Z3086⟩,⟨⟨Z790,(R Z4830 u39 39),Z790,Z790⟩,⟨Z1556,Z5581,Z1556,Z1556⟩,(R u113 Z2515 113),Z3255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
