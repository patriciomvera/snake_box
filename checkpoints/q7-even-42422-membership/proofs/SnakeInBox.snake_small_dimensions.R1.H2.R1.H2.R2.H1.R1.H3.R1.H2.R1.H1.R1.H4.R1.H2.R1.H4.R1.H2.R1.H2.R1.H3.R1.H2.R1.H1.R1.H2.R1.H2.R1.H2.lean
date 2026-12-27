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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686273) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 1135020365459718160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638307647519) (lf 1117005970976735308) (lf 34638307647519) (lf 34638307647519)) (lf 16175145189)) (node (node (lf 81000833945388945089052676) (lf 3309875) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12684992677) (lf 7084324430306089467934) (lf 12684992677) (lf 12684992677)) (lf 15571026121) (lf 140203773452495)) (node (node (lf 792721505079361672) (lf 3162487) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (lf 122610110881943) (lf 113039213253971786519593014)) (node (node (lf 12550660251) (lf 711647907975200784) (lf 12550660251) (lf 12550660251)) (node (lf 12819325083) (lf 900825491073138746) (lf 12819325083) (lf 12819325083)) (lf 17114587343) (lf 139104664527037))) (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 1008894837821505680) (lf 1008908577555300376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911309487) (lf 1117015866715603040) (lf 105015911309487) (lf 105015911309487)) (lf 2056427)) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 7527136360068471586846) (lf 16040468655) (lf 16040468655)) (lf 130305886871693) (lf 141303419363565)) (node (node (lf 29138736029715) (lf 113262785069072) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424645268) (lf 1144027566727741486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1549304248486510616) (lf 9150697582724241866934)) (node (node (lf 121506572181645) (lf 900806796556615696) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 1144024269400817728) (lf 68723570810909) (lf 68723570810909)) (lf 1013431976714764448) (lf 141304358953199))) (node (node (node (lf 122887) (lf 3211535) (lf 122887) (lf 122887)) (node (lf 15503646887) (lf 1117015860944044056) (lf 15503646887) (lf 15503646887)) (node (lf 70922862567457) (lf 9372081019704308629600) (lf 70922862567457) (lf 70922862567457)) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 3342673) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 1008919576832639006) (lf 11879702673) (lf 11879702673)) (lf 7583932433) (lf 16846332147)) (node (node (lf 47832447000599) (lf 109964250431534) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 927847088434708532) (lf 135801968418983) (lf 135801968418983)) (lf 1810635) (lf 136905775456473)) (node (node (lf 88521357582479) (lf 6862999522521609830416) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 9150666030031676768320) (lf 139100906021037) (lf 139100906021037)) (lf 1925349) (lf 70927023841393))) (node (node (node (lf 1006739467) (lf 3326231) (lf 1006739467) (lf 1006739467)) (node (lf 1908873) (lf 9297969746852769595420) (lf 1908873) (lf 1908873)) (node (lf 9445602264933595545760) (lf 2015350) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 110621361578709332567834670)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 900818893063749676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14832836757) (lf 16712114419)) (node (node (lf 963870386419851410) (lf 13826064579) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526453) (lf 9298023804341949300790) (lf 12953526453) (lf 12953526453)) (lf 15101305037) (lf 2072701)) (node (node (lf 1318945) (lf 9371810759746200797200) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 138552291164284) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 70926620958785)))) (node (node (node (node (lf 90119) (lf 141303956119745) (lf 90119) (lf 90119)) (node (lf 87046201075363972785569808) (lf 9150593946049359642640) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96111964126363120197550110) (lf 8855446073854818779212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16175145161)) (node (node (lf 81000834017453136398098436) (lf 3244349) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906349229) (lf 9297942726354516951070) (lf 15906349229) (lf 15906349229)) (lf 127557845983368) (lf 9372026984762366017742)) (node (node (lf 3422740499) (lf 3277175) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 9371783754641110941742) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568621101266) (lf 113039213249465437307715638)) (node (node (lf 33537319477269) (lf 113259361533968) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 1008916280176803898) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843297) (lf 9445872513900345131196))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 1008911880453062800) (lf 13826064408) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200551866527) (lf 1135039061318140016) (lf 140200551866527) (lf 140200551866527)) (lf 68727060930637)) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 8855301933377975222302) (lf 16040452263) (lf 16040452263)) (lf 129756131049612) (lf 141303419347177)) (node (node (lf 10182836931263069331474) (lf 13423370264) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 65424633258007) (lf 9298239972726016966702) (lf 65424633258007) (lf 65424633258007)) (lf 14564384969) (lf 70926621139061)) (node (node (lf 8117414157133615939732) (lf 9297870661063897497616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714830349899919687708) (lf 9150503900445091135552) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1153045214430691488) (lf 140204578889967))) (node (node (node (lf 10134610055) (lf 3326223) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 7526983236581629083676) (lf 1515687) (lf 1515687)) (node (lf 106115691389089) (lf 1146892) (lf 106115691389089) (lf 106115691389089)) (lf 139104127590573)) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 8855446048566051340318) (lf 16174686381) (lf 16174686381)) (lf 184725470281744) (lf 16577880275)) (node (node (lf 84023517546408279848181778) (lf 109964250579008) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802505322647) (lf 1008916279774150708) (lf 135802505322647) (lf 135802505322647)) (lf 1827019) (lf 141303956185305)) (node (node (lf 122606352326799) (lf 9371756716550672252944) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 9372081002112122585152) (lf 139101174472885) (lf 139101174472885)) (lf 1990887) (lf 70927023808577))) (node (node (node (lf 1155211) (lf 3178785) (lf 1155211) (lf 1155211)) (node (lf 102266259734666) (lf 7527136358968959959068) (lf 102266259734666) (lf 102266259734666)) (lf 1663171) (lf 13503584176538450182190)) (node (node (lf 2214731789) (lf 3244399) (lf 2214731789) (lf 2214731789)) (node (lf 102816619585683) (lf 927847087897837612) (lf 102816619585683) (lf 102816619585683)) (lf 120960776290452) (lf 16712114405)) (node (node (lf 18143619768341) (lf 136352865214584) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 7896125297933001785398) (lf 1531963) (lf 1531963)) (lf 2072797) (lf 68727329366077)) (node (node (lf 18144022437905) (lf 1008916277358231568) (lf 18144022437905) (lf 18144022437905)) (node (lf 35738356211759) (lf 1117010368754810966) (lf 35738356211759) (lf 35738356211759)) (lf 1892455) (lf 141304359002337)))) (node (node (node (node (lf 9518673074317735018500) (lf 9482770506747171569856) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 106113677910161) (lf 9372026932528314974224) (lf 106113677910161) (lf 106113677910161)) (node (lf 96114251527134608588390430) (lf 9372026965513663807564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7449976939)) (node (node (lf 95117487743109) (lf 3162431) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 7527091324072197799966) (lf 130303739076749) (lf 130303739076749)) (lf 15772278987) (lf 9372026984762097385646)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 9371810776238875213870) (lf 134702859493557) (lf 134702859493557)) (lf 1108007568553951382) (lf 140204444672183)) (node (node (lf 86322065875085) (lf 6420169578360718196752) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 1080977172749746234) (lf 68723570860077) (lf 68723570860077)) (lf 8657838113) (lf 9445872510601273245884))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 139651399532568) (lf 15369347237) (lf 15369347237)) (node (lf 9371810785588751548574) (lf 1144052857642664060) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 110016824881924623630630956)) (node (node (lf 9961376916589078724614) (lf 3260743) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131404458746023) (lf 963880282023968798) (lf 131404458746023) (lf 131404458746023)) (lf 131406606491791) (lf 1153054011731837104)) (node (node (lf 10537312389) (lf 113260166930460) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 8264961099116549947444) (lf 135802102669491) (lf 135802102669491)) (lf 136903762043081) (lf 113643749955258445950812216)) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 1080977173152399424) (lf 106115557187765) (lf 106115557187765)) (lf 827427) (lf 140204310257855))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 1515685) (lf 6862972507520915324956) (lf 1515685) (lf 1515685)) (node (lf 141300197728441) (lf 1310752) (lf 141300197728441) (lf 141300197728441)) (lf 9298240007368016167084)) (node (node (lf 113811198697607) (lf 3228003) (lf 113811198697607) (lf 113811198697607)) (node (lf 8855301943827497320592) (lf 9150666011339979096094) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1761491) (lf 2007157)) (node (node (lf 100615985488019) (lf 1008913531800387648) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1008919578309034036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056403) (lf 9445854496202495295672)) (node (node (lf 105014031999119) (lf 927843787483856912) (lf 105014031999119) (lf 105014031999119)) (node (lf 103915996946589) (lf 1080976074177642572) (lf 103915996946589) (lf 103915996946589)) (lf 1990851) (lf 70926889590897))) (node (node (node (lf 13624270987) (lf 3326241) (lf 13624270987) (lf 13624270987)) (node (lf 128655344124042) (lf 918844285615964188) (lf 128655344124042) (lf 128655344124042)) (lf 178127595208708) (lf 132507192058063)) (node (node (lf 88520417992841) (lf 3342703) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089971177462849682) (lf 9150449846254446313516) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 134155184308372) (lf 9298276040563618513076)) (node (node (lf 84628054252196339615170568) (lf 1080976068271767587) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105016045559963) (lf 1080977172481310774) (lf 105016045559963) (lf 105016045559963)) (lf 16980353181) (lf 139105067245757)) (node (node (lf 18143888220177) (lf 8265060158517142978576) (lf 18143888220177) (lf 18143888220177)) (node (lf 69823350956079) (lf 1144037464077221984) (lf 69823350956079) (lf 69823350956079)) (lf 16040927463) (lf 141304358969537)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 1008893184392282136) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405471) (lf 1008923978100375638) (lf 106115691405471) (lf 106115691405471)) (lf 1941739)) (node (node (lf 112710479093893) (lf 3326271) (lf 112710479093893) (lf 112710479093893)) (node (lf 61027123585039) (lf 9297978755151535980574) (lf 61027123585039) (lf 61027123585039)) (lf 893005) (lf 7584211053)) (node (node (lf 14161436819) (lf 878307490117713936) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 1144024268192858158) (lf 134702322458773) (lf 134702322458773)) (lf 66526426882073) (lf 135805189939383)) (node (node (lf 121506840682645) (lf 9371648630159615164432) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 918844288031883328) (lf 35738221912093) (lf 35738221912093)) (lf 123709890961569) (lf 70927023726655))) (node (node (node (lf 11074183301) (lf 3260685) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 123159127523352) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (lf 132507057873101)) (node (node (lf 9961448981879698046982) (lf 3211601) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477615) (lf 7896125284738862252062) (lf 4362477615) (lf 4362477615)) (lf 1071978770998050958) (lf 7986913395)) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9371765743541136310324) (lf 105015642841255) (lf 105015642841255)) (lf 136904298930377) (lf 136905775554745)) (node (node (lf 34636696870927) (lf 7527055287578597376016) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665325) (lf 8855446067257749012544) (lf 103916399665325) (lf 103916399665325)) (lf 942187) (lf 9445881521099197104318))) (node (node (node (lf 13490004101) (lf 3211543) (lf 13490004101) (lf 13490004101)) (node (lf 1450121) (lf 6715425576528734748700) (lf 1450121) (lf 1450121)) (node (lf 141300197695649) (lf 1769560) (lf 141300197695649) (lf 141300197695649)) (lf 9298240007367613317292)) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 9372080983420424912926) (lf 63225878470707) (lf 63225878470707)) (lf 16443449555) (lf 13724936103172250681396)) (node (node (lf 118209782210711) (lf 1144021520621748288) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639513) (lf 9372026952319524274228) (lf 8120639513) (lf 8120639513)) (lf 2056347) (lf 17114816755)) (node (node (lf 8191210140627843104918) (lf 8265006115321614434320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 117661570236502) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 893029) (lf 70926889525313))) (node (node (node (lf 42333143932939) (lf 3162419) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532865973856010252) (lf 1080977170736480284) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 21878194182) (lf 132507191861423)) (node (node (lf 720655664502898824) (lf 3228021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834773) (lf 113263120842796) (lf 33538661834773) (lf 33538661834773)) (lf 65426915254295) (lf 69827109511223)) (node (node (lf 10537361547) (lf 136353267867768) (lf 10537361547) (lf 10537361547)) (node (lf 12685107355) (lf 9298167919530025418806) (lf 12685107355) (lf 12685107355)) (lf 15101321375) (lf 141304224719037)) (node (node (lf 35736342700049) (lf 963883579619328016) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216705591) (lf 1144050658216755320) (lf 69823216705591) (lf 69823216705591)) (lf 16577781927) (lf 141304224751857))))) (node (node (node (node (node (lf 90117) (lf 141304224555201) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820312) (lf 1144027564714475536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216672815) (lf 1135020369486250060) (lf 69823216672815) (lf 69823216672815)) (lf 16712016101)) (node (node (lf 81000834017446539126980612) (lf 3326259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 9297933719155262193694) (lf 11611185293) (lf 11611185293)) (lf 14497161352) (lf 140203773452463)) (node (node (lf 1204243) (lf 3211639) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 9297978763947629002798) (lf 134702591025331) (lf 134702591025331)) (lf 135804250415255) (lf 113039213253971786519461942)) (node (node (lf 6862900449933387776138) (lf 810727101253746704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16845889723) (lf 927847088837361722) (lf 16845889723) (lf 16845889723)) (lf 14966972575) (lf 139104664395965))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079196) (lf 109964048203800) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 105015911309471) (lf 1135030265225117792) (lf 105015911309471) (lf 105015911309471)) (lf 1925323)) (node (node (lf 7527046286980976582794) (lf 3227973) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403519221903) (lf 927847086958313502) (lf 131403519221903) (lf 131403519221903)) (lf 130306960629901) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 1116999919636250640) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (lf 12691900407449987498008) (lf 9372063017957162926262)) (node (node (lf 121508719730837) (lf 7526983229984559317008) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 927853686309879872) (lf 68723570745373) (lf 68723570745373)) (lf 9445746397716005191840) (lf 141304358953183))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 1144046255204073496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96718788228421268019740704) (lf 9298276037806919712880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 3178841) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 1080977170870698014) (lf 16174686383) (lf 16174686383)) (lf 7584096273) (lf 16443662547)) (node (node (lf 47832446984199) (lf 113262785314862) (lf 47832446984199) (lf 47832446984199)) (node (lf 135801968418967) (lf 9298023803242437673012) (lf 135801968418967) (lf 135801968418967)) (lf 2056413) (lf 136905775325369)) (node (node (lf 105014166282391) (lf 8264952072126085890064) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021021) (lf 9298239982621621616704) (lf 139100906021021) (lf 139100906021021)) (lf 1990885) (lf 70927023841377))) (node (node (node (lf 1812062219) (lf 3490073) (lf 1812062219) (lf 1812062219)) (node (lf 8560118009300832780424) (lf 7527109337371195686940) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9445602264933595480224) (lf 2097280) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13503521126143666995246)) (node (node (lf 18143082831885) (lf 3342701) (lf 18143082831885) (lf 18143082831885)) (node (lf 92487031319406406267060242) (lf 7084369473998944649260) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 16443449493) (lf 16980549875)) (node (node (lf 963870385950048390) (lf 117661167542358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 9371810780636921724982) (lf 16711622837) (lf 16711622837)) (lf 16980386013) (lf 70926889558125)) (node (node (lf 18144022470681) (lf 918844284810657808) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356244535) (lf 139651802792062) (lf 35738356244535) (lf 35738356244535)) (lf 15906676901) (lf 70926084087873)))) (node (node (node (node (lf 155655) (lf 141303419248833) (lf 155655) (lf 155655)) (node (lf 88521357631633) (lf 9298167898639304491024) (lf 88521357631633) (lf 88521357631633)) (node (lf 96114251527134608856891438) (lf 9150593979034708475980) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16712016073)) (node (node (lf 112709673787531) (lf 3277117) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218125) (lf 900818892124225566) (lf 15906218125) (lf 15906218125)) (lf 13893214411) (lf 9372026984762366017710)) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 900825490267832366) (lf 134702322573477) (lf 134702322573477)) (lf 999917878962176150) (lf 140204444672243)) (node (node (lf 33537319477261) (lf 963849490866044944) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 1135017069743407162) (lf 1548349) (lf 1548349)) (lf 8657838169) (lf 9445872513900345000124))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 117661166649368) (lf 417827) (lf 417827)) (node (lf 140200551833775) (lf 1144046260572897392) (lf 140200551833775) (lf 140200551833775)) (lf 68727060930605)) (node (node (lf 17043571204107) (lf 3162439) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226767) (lf 9298023791147809767454) (lf 12819226767) (lf 12819226767)) (lf 1062970472097464460) (lf 141303419347121)) (node (node (lf 10182836929063844724740) (lf 13826023448) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65425170161687) (lf 9372026949020989390894) (lf 65425170161687) (lf 65425170161687)) (lf 16711885015) (lf 66528440393817)) (node (node (lf 8117414157133615939724) (lf 9371657637358869921808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919622172) (lf 9298077853035035983936) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 843877) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3178773) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 9371657643955939688476) (lf 1368201) (lf 1368201)) (node (lf 141300197744825) (lf 1163278) (lf 141300197744825) (lf 141300197744825)) (lf 130307497500845)) (node (node (lf 113810124955787) (lf 3514795) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 9150593953745941037086) (lf 12953460881) (lf 12953460881)) (lf 1513271053890715664) (lf 16577880243)) (node (node (lf 84023517546404981246148614) (lf 918841539252813888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 1135017069340753972) (lf 135801968320663) (lf 135801968320663)) (lf 2056415) (lf 9445854497302812360888)) (node (node (lf 122608365609119) (lf 927841588460568592) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557073053) (lf 113263389507660) (lf 106115557073053) (lf 106115557073053)) (lf 1892547) (lf 70927023743073))) (node (node (node (lf 13624254603) (lf 3211553) (lf 13624254603) (lf 13624254603)) (node (lf 128655344124076) (lf 927847086824095772) (lf 128655344124076) (lf 128655344124076)) (lf 1728707) (lf 132507192090831)) (node (node (lf 79724190736521) (lf 3260783) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 7896071249239915102252) (lf 133603213631667) (lf 133603213631667)) (lf 1098999269854691476) (lf 16980549861)) (node (node (lf 48929945346069) (lf 138551888470140) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638710399027) (lf 9371864823832450269238) (lf 34638710399027) (lf 34638710399027)) (lf 1810589) (lf 141304224768245)) (node (node (lf 35736342749209) (lf 1080973871396290576) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 1080987069293920352) (lf 35738356211743) (lf 35738356211743)) (lf 7986864231) (lf 141304359002305)))) (node (node (node (node (lf 1106053) (lf 9482770506746634698944) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 9372062961325334003728) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251522628260181950494) (lf 9298276018015710412876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16040960235)) (node (node (lf 112709673787525) (lf 3211583) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884109) (lf 927841589400092702) (lf 130304812884109) (lf 130304812884109)) (lf 13893197963) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 918844286823923758) (lf 134702591025301) (lf 134702591025301)) (lf 1777753) (lf 136905775308983)) (node (node (lf 103914386186381) (lf 7084252365015470014480) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 9150593969139103825978) (lf 35738221977645) (lf 35738221977645)) (lf 141302345490649) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 963882476215304216) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588751483038) (lf 9371954913417183887446) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 110016382146554406048989228)) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 1008916278297755678) (lf 131403384938639) (lf 131403384938639)) (lf 130856783569098) (lf 1153054011731804336)) (node (node (lf 12147990677) (lf 878307491057238046) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 8855256909476329340980) (lf 105015777091735) (lf 105015777091735)) (lf 15101272265) (lf 141303956300021)) (node (node (lf 18144022421519) (lf 8855211853688846254096) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 1117005970171428928) (lf 106115557187757) (lf 106115557187757)) (lf 876647) (lf 9445881521099734106334))) (node (node (node (lf 9731907719) (lf 3293461) (lf 9731907719) (lf 9731907719)) (node (lf 1351817) (lf 7084333436405832597532) (lf 1351817) (lf 1351817)) (node (lf 106115557105825) (lf 1458226) (lf 106115557105825) (lf 106115557105825)) (lf 8855504637150434525356)) (node (node (lf 113811198828687) (lf 3260771) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (lf 1990867) (lf 68727597867061)) (node (node (lf 118209782145171) (lf 1080971125838446656) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1080977172347093044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728667) (lf 17114833147)) (node (node (lf 122606218043535) (lf 900825488254566416) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 1117004871196672076) (lf 139100905906333) (lf 139100905906333)) (lf 1089999768121016514) (lf 70926889590881))) (node (node (node (lf 1269899) (lf 3457325) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 113263120711708) (lf 1417261) (lf 1417261)) (lf 21744091140) (lf 132507192058031)) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376486105234) (lf 9298023798844391161900) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1761367) (lf 2023543)) (node (node (lf 84628054252200188107210760) (lf 1080976073842098252) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107379) (lf 1144027567264612406) (lf 12685107379) (lf 12685107379)) (lf 15101321431) (lf 139105067180221)) (node (node (lf 53328528777241) (lf 8855355968876922372112) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956063) (lf 1135039060915486832) (lf 69823350956063) (lf 69823350956063)) (lf 16577798375) (lf 141304358904033)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 864785690750451736) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200686117051) (lf 1080981572138434646) (lf 140200686117051) (lf 140200686117051)) (lf 16846282987)) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567662002214) (lf 8264979101420431556638) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 630797) (lf 8657969263)) (node (node (lf 7748434236364146507923) (lf 109964250185744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 8855355985369596788782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 66526963769369) (lf 9372063017957968363734)) (node (node (lf 103914654638221) (lf 6420178585559972954128) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 113263121006656) (lf 68723839311917) (lf 68723839311917)) (lf 141302345474209) (lf 69826975227967))) (node (node (node (lf 738671712145571973) (lf 3293453) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11745419399) (lf 131955220676632) (lf 11745419399) (lf 11745419399)) (node (lf 35738356260897) (lf 9372026976508780085344) (lf 35738356260897) (lf 35738356260897)) (lf 139104396091621)) (node (node (lf 113809185431691) (lf 3244369) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477613) (lf 8855355976573503766558) (lf 4362477613) (lf 4362477613)) (lf 130856783569038) (lf 7852679219)) (node (node (lf 47830433718291) (lf 1144021518340046878) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642841239) (lf 7527109350565335220276) (lf 105015642841239) (lf 105015642841239)) (lf 1117015867454570696) (lf 141303956300009)) (node (node (lf 34636696838159) (lf 927837190413991952) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665309) (lf 9150593972437638709312) (lf 103916399665309) (lf 103916399665309)) (lf 942115) (lf 9445881518900173848766))) (node (node (node (lf 13490069641) (lf 3227927) (lf 13490069641) (lf 13490069641)) (node (lf 1908913) (lf 7527082315773431414812) (lf 1908913) (lf 1908913)) (node (lf 141300197630113) (lf 1933420) (lf 141300197630113) (lf 141300197630113)) (lf 1957999)) (node (node (lf 7600842271574581174410) (lf 3195245) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 92484965266054652776169490) (lf 7084333445201925619756) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14564352149) (lf 13724918087124272316468)) (node (node (lf 118209782145159) (lf 112163608428579) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639157) (lf 8264979114614571089974) (lf 12416639157) (lf 12416639157)) (lf 9224371956932425629850) (lf 17114816699)) (node (node (lf 8191210140627843104910) (lf 8855301925681393827856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 123159128375392) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 958565) (lf 70926889394241))) (node (node (node (lf 24740152582149) (lf 3195187) (lf 24740152582149) (lf 24740152582149)) (node (lf 12685025453) (lf 1144027565519781916) (lf 12685025453) (lf 12685025453)) (lf 21878325254) (lf 140203773485263)) (node (node (lf 792713258540826760) (lf 3277173) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325524299827) (lf 1135017068803883052) (lf 64325524299827) (lf 64325524299827)) (lf 7986667543) (lf 66528440148023)) (node (node (lf 12550643867) (lf 139651802751102) (lf 12550643867) (lf 12550643867)) (node (lf 16845873339) (lf 9371954895824997842998) (lf 16845873339) (lf 16845873339)) (lf 14967038159) (lf 141304224653533)) (node (node (lf 53328528744465) (lf 1008919575893114896) (lf 53328528744465) (lf 53328528744465)) (node (lf 34638576082975) (lf 1144052857240010876) (lf 34638576082975) (lf 34638576082975)) (lf 16175145191) (lf 141304224751841))))) (node (node (node (node (node (lf 155653) (lf 141303956250849) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 9150548910053085855760) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216672799) (lf 8855401037858544992332) (lf 69823216672799) (lf 69823216672799)) (lf 15638241481)) (node (node (lf 81000834017453136398098442) (lf 3178813) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15906218149) (lf 7527055295275178770462) (lf 15906218149) (lf 15906218149)) (lf 15570903176) (lf 131407143362735)) (node (node (lf 1543675923) (lf 3228023) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 900822191732899886) (lf 103915996995733) (lf 103915996995733)) (lf 135804116164759) (lf 113038991888536552793096246)) (node (node (lf 1286173) (lf 864770297587499024) (lf 1286173) (lf 1286173)) (node (lf 12550824091) (lf 8265006138411358617658) (lf 12550824091) (lf 12550824091)) (lf 17114587295) (lf 139104127525053))) (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 1135012667535654936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911243935) (lf 1144037464479875168) (lf 105015911243935) (lf 105015911243935)) (lf 1941613)) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 7896071241543333707806) (lf 12819226791) (lf 12819226791)) (lf 129757137707210) (lf 141303419363561)) (node (node (lf 83417800140907063963435012) (lf 85764256006168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680279) (lf 9371954891426951331886) (lf 34638307680279) (lf 34638307680279)) (lf 1549304248956297240) (lf 9372058511608756486326)) (node (node (lf 6936696433977169445004) (lf 927828394320838672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95507501207548606221221916) (lf 8265060184905422045248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1153045214564941984) (lf 141304358953151))) (node (node (node (lf 9597689991) (lf 3260687) (lf 9597689991) (lf 9597689991)) (node (lf 1368229) (lf 6420178592157042720796) (lf 1368229) (lf 1368229)) (node (lf 106115691421857) (lf 9372063014101892137072) (lf 106115691421857) (lf 106115691421857)) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 3211609) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 1135020366399242270) (lf 12953460909) (lf 12953460909)) (lf 184725470445644) (lf 16443662515)) (node (node (lf 84022336846697872777953286) (lf 918841538447507508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 918844287226576948) (lf 105015642742935) (lf 105015642742935)) (lf 1810587) (lf 141303956283609)) (node (node (lf 122606352326807) (lf 8855247882485865283600) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 9372026958916594040896) (lf 106115557138605) (lf 106115557138605)) (lf 1876163) (lf 70927023808625))) (node (node (node (lf 9597722763) (lf 3473693) (lf 9597722763) (lf 9597722763)) (node (lf 12550791341) (lf 8264979100320919928860) (lf 12550791341) (lf 12550791341)) (lf 9445602264933327044768) (lf 13503584177088541573166)) (node (node (lf 1140973581) (lf 3162479) (lf 1140973581) (lf 1140973581)) (node (lf 102816619602099) (lf 900825490133614636) (lf 102816619602099) (lf 102816619602099)) (lf 16443482261) (lf 16443662517)) (node (node (lf 963870386419851398) (lf 123158725681248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711688377) (lf 113263120924726) (lf 16711688377) (lf 16711688377)) (lf 15101304989) (lf 70926889558077)) (node (node (lf 35736342749213) (lf 113263120613392) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244511) (lf 1008923977697722454) (lf 35738356244511) (lf 35738356244511)) (lf 16443547813) (lf 116061638510497148659695680)))) (node (node (node (node (lf 286727) (lf 9482770506747171700960) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 9371954874934276915216) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608856891422) (lf 9150666036628746534988) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 9150666052579048063176)) (node (node (lf 112710479093899) (lf 3309885) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 927840489888448542) (lf 130304007577741) (lf 130304007577741)) (lf 15772262603) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 3342711) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 927847088032055342) (lf 134702322573461) (lf 134702322573461)) (lf 1108004270019068054) (lf 136905775538359)) (node (node (lf 33537050976269) (lf 1008885487810838544) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 1144024268998164538) (lf 35738222026781) (lf 35738222026781)) (lf 6510288929) (lf 9445872513899808129212))) (node (node (node (lf 106501) (lf 3326211) (lf 106501) (lf 106501)) (node (lf 3557138469) (lf 123158724870168) (lf 3557138469) (lf 3557138469)) (node (lf 7084410014100092207262) (lf 1135043459364651128) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 62129722466349)) (node (node (lf 25840603766799) (lf 3211591) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040583343) (lf 918844285750181918) (lf 16040583343) (lf 16040583343)) (lf 129757137707148) (lf 1153054011731837160)) (node (node (lf 10182836931262867980292) (lf 878307490923020316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091763) (lf 9298276001523035996206) (lf 105015777091763) (lf 105015777091763)) (lf 123709622509769) (lf 70926621139033)) (node (node (lf 8117414155484147122316) (lf 6862963493724590800912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 95509714816837451367415836) (lf 9371864829330008408128) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 876645) (lf 140204310388959))) (node (node (node (lf 11208417415) (lf 3195157) (lf 11208417415) (lf 11208417415)) (node (lf 1908903) (lf 7084324429206577840156) (lf 1908903) (lf 1908903)) (node (lf 141300197744801) (lf 1212436) (lf 141300197744801) (lf 141300197744801)) (lf 139104127393965)) (node (node (lf 96217938911367) (lf 3162467) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817457) (lf 9298167906335885885470) (lf 16174817457) (lf 16174817457)) (lf 184725470445584) (lf 16846315699)) (node (node (lf 84023517546408279848181766) (lf 113262785462336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010591510958326464662) (lf 8855355988668131672116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826971) (lf 9187586568371679461560)) (node (node (lf 87421577519247) (lf 8264961079325340647440) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 963882483865796684) (lf 139101174472877) (lf 139101174472877)) (lf 1990891) (lf 70927023743041))) (node (node (node (lf 10403045515) (lf 3244321) (lf 10403045515) (lf 10403045515)) (node (lf 128654538801290) (lf 8855301932278463594524) (lf 128654538801290) (lf 128654538801290)) (lf 21744091212) (lf 132507192090799)) (node (node (lf 88520417992845) (lf 3285391) (lf 88520417992845) (lf 88520417992845)) (node (lf 837769598330101906) (lf 8265006130714777223212) (lf 837769598330101906) (lf 837769598330101906)) (lf 134154915823764) (lf 139104664461493)) (node (node (lf 48930482233367) (lf 139651400097918) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559987) (lf 963883582169464886) (lf 105016045559987) (lf 105016045559987)) (lf 16980353229) (lf 141304224768237)) (node (node (lf 53328528793625) (lf 1144024266179592208) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823350956087) (lf 1117015866312949856) (lf 69823350956087) (lf 69823350956087)) (lf 909415) (lf 141304358969585)))) (node (node (node (node (lf 1138821) (lf 9482770504547611443392) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 864777994168942616) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 9372062994310682837068) (lf 106115691405495) (lf 106115691405495)) (lf 16846266603)) (node (node (lf 112710479126669) (lf 3244351) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 8264961087021922041886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8634004080183119200394) (lf 1974385)) (node (node (lf 12013723795) (lf 3178881) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 113263120859182) (lf 103915996881045) (lf 103915996881045)) (lf 66526963769431) (lf 140204310421687)) (node (node (lf 88521223348365) (lf 7526974222785304559632) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 9371954898024021098554) (lf 35738221977629) (lf 35738221977629)) (lf 123710025179297) (lf 70927023792239))) (node (node (node (lf 10000375941) (lf 3195149) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 1080976068271767576) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9371810785588483047582) (lf 9372026971011221946454) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 110016824868412175078228012)) (node (node (lf 9961448981879765196810) (lf 3342663) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131404458745999) (lf 1117002669354844190) (lf 131404458745999) (lf 131404458745999)) (lf 122059683872910) (lf 1153054011597586608)) (node (node (lf 12147925125) (lf 109964250300446) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 9150404814656219037748) (lf 135802505339063) (lf 135802505339063)) (lf 16711950553) (lf 136905775554793)) (node (node (lf 34636831121431) (lf 6641611572038928285712) (lf 34636831121431) (lf 34636831121431)) (node (lf 106115557187741) (lf 1135020368680943680) (lf 106115557187741) (lf 106115557187741)) (lf 942183) (lf 9445881521099734106302))) (node (node (node (lf 13490004103) (lf 3326229) (lf 13490004103) (lf 13490004103)) (node (lf 1908901) (lf 9297942725255005323292) (lf 1908901) (lf 1908901)) (node (lf 141300197728433) (lf 1540156) (lf 141300197728433) (lf 141300197728433)) (lf 9298240007368015970476)) (node (node (lf 6420178585566483398790) (lf 3309923) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32439284441139) (lf 9372026940224896368670) (lf 32439284441139) (lf 32439284441139)) (lf 1728659) (lf 13724936103172250681444)) (node (node (lf 100615985488007) (lf 1116999922857476160) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1144027567130394676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056395) (lf 16980599027)) (node (node (lf 122608365592719) (lf 7527136352371890192400) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 1135019269706186828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1876069) (lf 70926889590849))) (node (node (node (lf 1663115) (lf 3506477) (lf 1663115) (lf 1663115)) (node (lf 59927477723149) (lf 8855355975473992138780) (lf 59927477723149) (lf 59927477723149)) (lf 178127595208708) (lf 140203907735759)) (node (node (lf 97317584773261) (lf 3178869) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376620322962) (lf 9371810775139363586092) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7986683991) (lf 66528440377431)) (node (node (lf 10671595675) (lf 123159128334432) (lf 10671595675) (lf 10671595675)) (node (lf 103916399648923) (lf 8855446061760190873654) (lf 103916399648923) (lf 103916399648923)) (lf 15101321423) (lf 141304224719085)) (node (node (lf 35736342732817) (lf 9298077826646756917264) (lf 35736342732817) (lf 35736342732817)) (node (lf 34638576148527) (lf 1144046260170244208) (lf 34638576148527) (lf 34638576148527)) (lf 16577847527) (lf 141304358904001)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 113261777682456) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372719) (lf 1144031966921736278) (lf 106115691372719) (lf 106115691372719)) (lf 16040943819)) (node (node (lf 6346382602072256233604) (lf 3473729) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8855274911780210950174) (lf 12819243183) (lf 12819243183)) (lf 7315496973) (lf 8657969261)) (node (node (lf 1220629) (lf 918841536031588368) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1008919577906380846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1549304248956297302) (lf 9372063017957968363702)) (node (node (lf 121506840682637) (lf 6715326490739862650896) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 1008916280579457088) (lf 68723839311901) (lf 68723839311901)) (lf 141302345441441) (lf 141304358985975))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1008923970718318616) (lf 15503581351) (lf 15503581351)) (node (lf 70922862583869) (lf 9298276029010826690656) (lf 70922862583869) (lf 70922862583869)) (lf 132507057823949)) (node (node (lf 87420906365063) (lf 3260753) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 9371864810638310735902) (lf 11879702701) (lf 11879702701)) (lf 7584096333) (lf 7986896947)) (node (node (lf 30238650343447) (lf 878307491996762156) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322675) (lf 927843789899776052) (lf 135802505322675) (lf 135802505322675)) (lf 1827037) (lf 141303956299993)) (node (node (lf 88521357615255) (lf 8855220860888101011472) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 9298167925027583557696) (lf 139100906021045) (lf 139100906021045)) (lf 13060808272824844976162) (lf 9408965512754617893054))) (node (node (node (lf 900799099506311300) (lf 3277079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515657) (lf 927840489754230812) (lf 1515657) (lf 1515657)) (node (lf 7121298999747529801888) (lf 1949806) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826572574767)) (node (node (lf 7600842271574581174406) (lf 3244397) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 92487031319406406334308386) (lf 7527055302971760164908) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 16443400341) (lf 13724936101522781798452)) (node (node (lf 819742003734659206) (lf 112163609403468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (lf 8389369885) (lf 16846315707)) (node (node (lf 8191210140627843072142) (lf 9150449830861283524624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 131955221397616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15906709733) (lf 70926621089889))) (node (node (node (lf 24740957921293) (lf 3227955) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686285) (lf 8855446047466539712540) (lf 11879686285) (lf 11879686285)) (lf 179227241136134) (lf 140203773485231)) (node (node (lf 792721505079378060) (lf 3309941) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 64324987412501) (lf 1144024268058640428) (lf 64324987412501) (lf 64324987412501)) (lf 135804250415315) (lf 69826975031351)) (node (node (lf 10671579283) (lf 1135024766928781398) (lf 10671579283) (lf 10671579283)) (node (lf 12819325107) (lf 9298239977124063477814) (lf 12819325107) (lf 12819325107)) (lf 17114587351) (lf 141304224653501)) (node (node (lf 53330676293657) (lf 1080977169931173904) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823216705583) (lf 1008919579919646796) (lf 69823216705583) (lf 69823216705583)) (lf 16712016103) (lf 141304224751809))))) (node (node (node (node (node (lf 286725) (lf 141303956250817) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 8855446040869469945872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216607263) (lf 9298122895628379537484) (lf 69823216607263) (lf 69823216607263)) (lf 16712081641)) (node (node (lf 81000834017453136196747268) (lf 3195197) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992653) (lf 927837191353516062) (lf 12684992653) (lf 12684992653)) (lf 127557845983368) (lf 140203773255855)) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 927843789497122862) (lf 134702859460787) (lf 134702859460787)) (lf 135804653068439) (lf 113039213253971785714155574)) (node (node (lf 18143888187405) (lf 918813493921251344) (lf 18143888187405) (lf 18143888187405)) (node (lf 16845856947) (lf 113263120957498) (lf 16845856947) (lf 16845856947)) (lf 9371954918370892693662) (lf 9445872513900345131228))) (node (node (node (lf 873778601320824964) (lf 3285391) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1008911880453079184) (lf 112163608428568) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551866543) (lf 1117024662808625264) (lf 140200551866543) (lf 140200551866543)) (lf 68727060930667)) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745419407) (lf 8265006123018195828766) (lf 11745419407) (lf 11745419407)) (lf 120960038027404) (lf 141303419363505)) (node (node (lf 10182728842672787832836) (lf 107215269134360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65425170161715) (lf 9150666020136072118318) (lf 65425170161715) (lf 65425170161715)) (lf 15101272279) (lf 2039929)) (node (node (lf 8117288054694580748428) (lf 8264852992934283558928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899919687724) (lf 8855355995265201438784) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1153045214564909216) (lf 141304358887615))) (node (node (node (lf 10134560903) (lf 3293455) (lf 10134560903) (lf 10134560903)) (node (lf 1450151) (lf 7084261378811794538524) (lf 1450151) (lf 1450151)) (node (lf 141300197744829) (lf 9372081028500401651824) (lf 141300197744829) (lf 141300197744829)) (lf 139104127590605)) (node (node (lf 113811198713999) (lf 3227993) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 9298122870339612098590) (lf 11879686289) (lf 11879686289)) (lf 184724396539920) (lf 16846348531)) (node (node (lf 84023517438318590189256710) (lf 113262785380406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 113263120908340) (lf 135802505322663) (lf 135802505322663)) (lf 1827027) (lf 136905641107641)) (node (node (lf 105014166282383) (lf 9297969740255699828752) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 9298276011418640646208) (lf 106115557138589) (lf 106115557138589)) (lf 1925351) (lf 70927023808609))) (node (node (node (lf 10403029131) (lf 3490077) (lf 10403029131) (lf 10403029131)) (node (lf 12550791307) (lf 900825489059872796) (lf 12550791307) (lf 12550791307)) (lf 9445602263833815416992) (lf 13503584177088541540398)) (node (node (lf 2214731791) (lf 3211631) (lf 2214731791) (lf 2214731791)) (node (lf 102816485367955) (lf 7527136367765052981292) (lf 102816485367955) (lf 102816485367955)) (lf 134155184308434) (lf 16980582645)) (node (node (lf 7896026205551422750854) (lf 131954818703472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1116998273120780468) (lf 1008916279908368438) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1810637) (lf 70926889492541)) (node (node (lf 53328528793629) (lf 963880281084444688) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956091) (lf 1080981571735781462) (lf 69823350956091) (lf 69823350956091)) (lf 1099008067021611172) (lf 116061638510494949099438144)))) (node (node (node (node (lf 155659) (lf 9482770506747171700928) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 9298239956233342550032) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856825886) (lf 9298239989218691383372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1925227)) (node (node (lf 86321394720901) (lf 3326269) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 7084369466302363254814) (lf 103915460010125) (lf 103915460010125)) (lf 13758980235) (lf 9372026984762365821102)) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 9298023799943902789678) (lf 103916265447573) (lf 103916265447573)) (lf 1108007568621101206) (lf 140204444672215)) (node (node (lf 85837127663781805736280076) (lf 6346382602065745772560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 1008919578711687226) (lf 68723839311931) (lf 68723839311931)) (lf 70925010280481) (lf 9335178535360133824700))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 12148121765) (lf 131954818023448) (lf 12148121765) (lf 12148121765)) (node (lf 9371810785588751548590) (lf 1144050658619408504) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 110016824881924623630630988)) (node (node (lf 81604190059559036492267526) (lf 3227975) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16040452239) (lf 113263120728094) (lf 16040452239) (lf 16040452239)) (lf 131405532717199) (lf 1085498367919587504)) (node (node (lf 10182836931263069331460) (lf 109964250284060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957911) (lf 9372080992216517935150) (lf 101717107957911) (lf 101717107957911)) (lf 136904298930391) (lf 70926621122649)) (node (node (lf 8117414157133615890572) (lf 7084324422609508073488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714830349899516968988) (lf 1008919579114340416) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 942181) (lf 140204310388927))) (node (node (node (lf 747680011046158471) (lf 3227925) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1450149) (lf 900814493943431196) (lf 1450149) (lf 1450149)) (node (lf 106115557171361) (lf 1228822) (lf 106115557171361) (lf 106115557171361)) (lf 9298240007368016167116)) (node (node (lf 113810124955783) (lf 3195235) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 9371954882630858309662) (lf 16174686353) (lf 16174686353)) (lf 1513271053890715664) (lf 16309182643)) (node (node (lf 84023517546408279781031942) (lf 963877535526600768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 9298077846437966217268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1728715) (lf 9445854497302006923448)) (node (node (lf 105014032031887) (lf 9371765723749927010320) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 1008918480139583564) (lf 139101174472861) (lf 139101174472861)) (lf 1925315) (lf 70927023611969))) (node (node (node (lf 1171595) (lf 3277089) (lf 1171595) (lf 1171595)) (node (lf 128655344107658) (lf 9371810766343270563868) (lf 128655344107658) (lf 128655344107658)) (lf 21743894532) (lf 140203907735783)) (node (node (lf 97316511015053) (lf 3309935) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089973376620331187) (lf 8855301941074556616748) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 134155184259220) (lf 16980549813)) (node (node (lf 48930482233365) (lf 113263388491811) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819341499) (lf 1008919578443251766) (lf 12819341499) (lf 12819341499)) (lf 14832738461) (lf 139105067245805)) (node (node (lf 35736342749201) (lf 927853683088654352) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356146207) (lf 1135030264822464608) (lf 35738356146207) (lf 35738356146207)) (lf 974951) (lf 141304358969569)))) (node (node (node (node (lf 1204357) (lf 9482761497348356702400) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 109961766223896) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405487) (lf 9372081008709192351820) (lf 106115691405487) (lf 106115691405487)) (lf 15906726091)) (node (node (lf 112711552868493) (lf 3277119) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 8855256897381701435422) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 70926084202605)) (node (node (lf 12013756563) (lf 3277185) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 1008916279371497518) (lf 134702859460757) (lf 134702859460757)) (lf 53332287348761) (lf 140204310192311)) (node (node (lf 103914654638229) (lf 927827294809194512) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 9372026955618059157562) (lf 68723839311925) (lf 68723839311925)) (lf 141302345474265) (lf 70927023792191))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1144026463994478616) (lf 1368103) (lf 1368103)) (node (lf 9371806279240076607646) (lf 9150666047623862812768) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 110016824881924623227781164)) (node (node (lf 9961448981879765196806) (lf 3178833) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715618958) (lf 1144024267119116318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 130855776895118) (lf 1990771)) (node (node (lf 810733704834072708) (lf 113262785183774) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 9297978767246163886132) (lf 135802102669463) (lf 135802102669463)) (lf 16711885001) (lf 136905775554777)) (node (node (lf 34636831121423) (lf 7084333429808762830864) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 1144027567935701056) (lf 139101174472891) (lf 139101174472891)) (lf 843811) (lf 9445881521099733975230))) (node (node (node (lf 9731907717) (lf 3162391) (lf 9731907717) (lf 9731907717)) (node (lf 1515697) (lf 9371729701549977747484) (lf 1515697) (lf 1515697)) (node (lf 141300197728417) (lf 1556542) (lf 141300197728417) (lf 141300197728417)) (lf 9298226494919463764140)) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439150206995) (lf 9372062969021915398174) (lf 32439150206995) (lf 32439150206995)) (lf 16309215443) (lf 112434676557187077582389300)) (node (node (lf 118208171532423) (lf 1135014321366990912) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 8855446060660679245876) (lf 4362543129) (lf 4362543129)) (lf 1663131) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 927847086018789392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697964) (lf 1144026468960944204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7852630117) (lf 70926889525345))) (node (node (node (lf 1155085) (lf 3457327) (lf 1155085) (lf 1155085)) (node (lf 11068532865974057410572) (lf 9371864809538799108124) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 21878325334) (lf 140203907735727)) (node (node (lf 6493974569610265067656) (lf 3195253) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482805) (lf 918844286689706028) (lf 1482805) (lf 1482805)) (lf 5973401623) (lf 69827109511255)) (node (node (lf 10537361555) (lf 131955221356656) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 9150593966940080570422) (lf 138001394393267) (lf 138001394393267)) (lf 17114603743) (lf 141304224719069)) (node (node (lf 53330676293661) (lf 9371864802941729341456) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148511) (lf 1135043458961997944) (lf 34638576148511) (lf 34638576148511)) (lf 16040911015) (lf 141304358772929)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 1135007169977434136) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200686117023) (lf 1080987069696573536) (lf 140200686117023) (lf 140200686117023)) (lf 1958123)) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702671) (lf 900825489194090526) (lf 11879702671) (lf 11879702671)) (lf 7315496973) (lf 132507192107241)) (node (node (lf 15944596496403) (lf 113259361624080) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 1080977171944439854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1549291054346977304) (lf 9372063017957968232630)) (node (node (lf 103914386137229) (lf 7084261372214724771856) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 1135017070146060352) (lf 68723570810925) (lf 68723570810925)) (lf 1153045214564942040) (lf 141304358985919))) (node (node (node (lf 1543626759) (lf 3162383) (lf 1543626759) (lf 1543626759)) (node (lf 12282290311) (lf 1080987063388209176) (lf 12282290311) (lf 12282290311)) (node (lf 70922862583841) (lf 9372063005305799114848) (lf 70922862583841) (lf 70922862583841)) (lf 132507057823917)) (node (node (lf 96216999387271) (lf 3293521) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460911) (lf 963883580558852126) (lf 12953460911) (lf 12953460911)) (lf 6510190609) (lf 16577896691)) (node (node (lf 47830836387863) (lf 1135014320024813612) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 8264979113515059462196) (lf 100617327796375) (lf 100617327796375)) (lf 1810643) (lf 141303956299961)) (node (node (lf 88521357615247) (lf 9371729694952907980816) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 9371954901322555981888) (lf 103916399599773) (lf 103916399599773)) (lf 1892581) (lf 2105473))) (node (node (node (lf 1138699) (lf 3293463) (lf 1138699) (lf 1138699)) (node (lf 1908921) (lf 8264952078723155656732) (lf 1908921) (lf 1908921)) (node (lf 9445602264933595545776) (lf 1998964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13503584177088541573222)) (node (node (lf 7600842271574514024582) (lf 3260781) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 92487031301390908245950482) (lf 927837192293040172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443482329) (lf 13724936103172250566708)) (node (node (lf 963857191810515078) (lf 13826064419) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (lf 1843421) (lf 9372081034555501134010)) (node (node (lf 8191210140077751713934) (lf 9298023783451228373008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 136353267908728) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443580645) (lf 70926621089857))) (node (node (node (lf 80999653353768227677749252) (lf 3277107) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906250925) (lf 9372026939125384740892) (lf 15906250925) (lf 15906250925)) (lf 179227241136134) (lf 131407411798191)) (node (node (lf 792721505079378056) (lf 3342709) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 64325524299797) (lf 8855355984270085161004) (lf 64325524299797) (lf 64325524299797)) (lf 135804653084887) (lf 113039213253971786519593046)) (node (node (lf 10671579275) (lf 1117015865977405536) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610995) (lf 9372026953419035902006) (lf 138001528610995) (lf 138001528610995)) (lf 14967038111) (lf 139104664527069)) (node (node (lf 87045020344130017658339344) (lf 1117005966950203408) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705567) (lf 1080977173957705804) (lf 69823216705567) (lf 69823216705567)) (lf 15638257865) (lf 141304224686305))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e448888849b0b00fc6c24dc384e60e92155c2ab189537060d881d10386312c628806101c602c26dfc3270e01106620c8c569b7b00cc023805c9b770b2c2334119822e04642ad4db98d8a174a6c6c81b1b1936de40d887905c11476461851c9b6b20bc4414447888e315a6a4cd4918b936ce392889e91f3241c47c4849905e2122352c6a518b936c66cf86da9a7321e440d8d38908b209c4224daf86f60de42ad448d891a122c3444dad8376312a6d5c68918b934ce69988789b5321e440d88f50db5369e2f08781062e1bc2003c007000a0bdc1868c5306d60b6a6c9c5771afd043e087830d1b25219e39986bf062e1de4378419788ae065c11148319062219a6d2c69b0f2a30ea0c8c1911891368e191832b0652346e62b8d1b18a5368606b8c4a9b3f229447688fa9b3b043c6294d2f8e4a2362358c6c51a5d1ab6358825b0d591c9640d88788d971b2c39248ff91061b5c41788fe9b372404488889e90fb241c43e4d99833e31226cbc84511da225a6cac63711bf209c46f4d9386fa0bca6c8cd1d1205361e3b485d70d76361a6c7c19718a118661b480690c320a2c1374d8d913e11b2182c10f0d960c141784d8b8d7e1ccc38e4d898ed2361e17d86dc9b0b06cc0a24287850e31526c1c91110ad36060768c4a9aff15842cf4d7d8f261e843d28c5d18ae18e462d8619051631cc2f087750cce1a543284d7b8bb611b26bcc6b90e561bfa156cc5d055a315a6bbc60f195533ce35c8cf29ad717b434d8cdc98d306140cb808504ea3152037c27300de35aa31cc6990c22197a03dc0e1005209cc03d8c4900ca31a2144c6190efa0a2432840dd8c8a18e413640db81b6006c06e4d75810a20ee47088c9107535ce0da81469ae3123424586929adf20044058bee9adb0abc1398275189201946b5c61f04d935a62c584c69acf0a5c30f868c9acb187c3444d638b16358634e84c49abf17b430886990cc5357662d86150ba5242e0e88c5690bf217c464890a9027204c6314815902a318a698cd31115d34266848c569ab701940768195013d356648888aa9aaf215c4888868917b23b445e4d55855e312a088ccd9098d0436088810d0ab5354e15780d89aa3332c42e47378e6e3162695c369055e34aa6a7c8b7107f244441f4d4d80d2009a6a5c521115624444614d498f4e315a415c8b30b7a20ac46a4d4798aa0c1462944878c12121a6a2c8431a87241c4574847908e23244774d418d96314a69fc6330c5e09cc3b083de9a2b043c68a4d299a523122392c33d0e49216e483885a90c320bc4304d3d8e4a318267bc007000a33da69dc4f30e3534e647a86dc886b0cd422484349a6f34ac6244d3592121c22699c91111e934c648388e8995301a41438ca899ef1aec67b4d2f821e0c141b682f29a1f17d46874d2d86fa34ae034861f04e134a603482709a4f1ae42eb8d25903e233c2de4d238bd211ea690c007000a1af41714d1f90b23476489887a9a37043c182836d05d93466415885e826704cc6264d178c3232aa68ac6cb05e9344e00d861906fa09ba688c82b108d343e3d786929a1b0184685c28b189134262d685ab0f261e9432f869b18c5341e08482f902d604aa682c5ad0b561e6c14c866898ef05ac0828c769a070dac16e4d0182d6041427b814a99ff16bc2d584f50e1132ee2d885af06d632ea67ec01d06460cac67dc2f10d96318267cc32b029d33de17d82e099eb244c4204cf38e561c1265dc1091975331600d8cc499d333a46274cf18b161cb428e4ce381da071c113412f8092312c01e801d01ce02c40d881b719c504a60978005025133be1b4827099db113462844bb8e7a318225bc4b70a9212ea675c6130d421942674c0491895339e096800f010d33960a0812a99c7058419d8c56905b20bc4164ce18aee169266fc69b0cbd337623d84c519b333644554cdb859e03ea66cc911116d2ece66c8bb318421f7c5d74bb38fba1f8c5d94cd9984e307c3f08bb099af0bb46294cd5859e0b2c58f87e31619331e6638c5c99a704140964cd1915611ea667c709199b2424665c8ed1161332621a8c56998f184c350868e809b01346274cc58c3209b2661c59d18a132fe1608cbe998327942618bda997f014c05f80fa997b204c29c880e99770c941714cb9922622b21b9cc5306e6315265bc0e5016532d600f85f5194132ce181830b04c532c60158010995f10f43b283a6995b00b4644849f1152021c41ec82f107932ae03782ab06fa09c2654c36f04d1329e0c38126994b314c0878026994709d40434ca18d96174a64fc6bf0bc2174a64ec287051231246448c5a9937174c64cc61918b5325e2938c58992b0a2462a4c938012003c0a748238316042401581690e0f0be4092414d88262254411885b02930524005814c8e071c0c2da87069923316c3be8c54991f17bc646c04108f5322e27a847c991300b424f85d908e1321e2d585b30c6932162d785b90c69320e191832918a61b14640c30d021e0bc263fc33b022a059a63ec6b9020604540858c53189a08ac17e832705bd31ee2ed8c79893611b263bc4f7028d31d6308869918c931ce14b829918e309b4637c06f189531b617d82ff18a631340878035004d31ae1bc807304dd31a60ca809c98cf10ec0db840e811309d40c68085810a000c04440b7836e02d605a8009016d31962ec84990c5d) (ReplayFast.packedGroup 6 0x31623d3c0e101690dfe629837f18ad1df66c1884a85e30bc4629473d807e04140b4871b8366051a0fbc5eb0c7103b6374852b09d9035e04d819f0052175462d849908ea228440f88b9113e206c46688ab1bb6170c2df803501da035c1588bcf098a318c34c8c5d03ee149c38d86e90a6a13b2293c55f09a2149c27441f792b61e843f487ef18c22f545e985ef0c4e11dc37a85bc81db026c0cf80290baa316c24c84751142207c45c8ddb0b8616fc01a803701c202442648af70d3a18ac34c8c6317aa31742b486eb0bce13bc30185470a9e134425a871b018e03143d387eb16262ab462b83ef1731035e04d819f18b612646ed80d713c6130c5e840d78b12026c0cf80290baa316c24c8475113e206c47288ab1bb6170c2df8037002a004c3008dfd0bce1ba406b80ed0d5e19d433c81f71896035438d84f308ee11e42f7804318c2313c0ac871c8e372f5c5e9871b179a1bdc63041f78082323c23c8d3b18c1067e2b3848b094903b616686a7102231743c985ed0c71035e30085c1002a1ad416482c304d9026e6ed803701da318c0fb809b0b12035c6fa82af1bfa1ad45f082cd0fb62e6a06bc58913ca37d425f863d1795026e0768c630baa00a46ed85bf08e6228440f88b9113e206c455809b0b86170401a8037006200545ed80d7189601046478de312be11e46308c5d09e60abc1588c5b0bc2317c27685350e4209bc1368e0b05420da4131819f0d130cc462942b189323582157c6010bba2f7434e8c5a81af376c00985d5005211cc44f881b115603b40fb80150136383c5ed82af18c6035c0e0820f189e028c02184971ad631740fb82b08b3b18f435a42af8b8616fc00a80130b4a0abc2d485730af214d438d80d718c2323c62541f781da17540148ddb002611cc450881f1172026c01a80370062024c0fb42af8abe33820fbcc630b8216fc5e5849918b617842ee84ed03ee2f7432a869b097a15a462e8bdb0d1214d42bb8bdf0b4a1f7c10e8b9a83ef038463185bf0d2a37f416784cd17c21acc3e987db0f862f7c5cd8be306ca19dc3a582630e22090a076c5d50052376c23988a5104e2144450881f1172227c40d88ab013600d46268037055e0384047809314e62f2c24c8c5b0bc2317c276859d0d2a37f435084cd17c231742f68de308f6312c00580ed18a207dc0f98b9b0256201c3698bde8b3b2f2c5ee8655097a1df45ed8c550b3a0624628453f820a010c27d84c182d235ca157cddb055e130429f8c61002a026c707803509da1ba4708453f855e376c01a853f09da13066fa89e517ba16742608a2918a22f2c0f8809914e514fe00980150baa00a4239889f103622ac6478c4b01b20a5c47285e118b60ac46af8c5c856300540098d52855f1754014801308e622944138851113e206c47288ab0136005430082b118c2323c62580d901ae0a5c161853f0bc20abc357453f8c0200dc00a8c5f0bce18f435080a318ba14fc32c8c4f0f36242a158c03505621ba439e84ec8563005404d8e0f0baa00a42df8473113e206c47285c3006a0ac438e87211afa134427742b1802a026c7078e11006e37f430085d5005216fc0098473113e206c47288570b8600d46268031064637cc31e84a50bce35f438d84f30a4e140c4088c4f059a0d7470686af04c6315c1588d709be717540148ddb08e622944138851013600540518e130bc237ca709c601006e00c462f85e70a7e1aac62783370696098a708c5d5005216fc239889f103623942e1803509da13a4268871b1afb1e846be85ed18b9383e2b58567014538360828043029e06c40dd8da09b17362c6304e0b802a0aa413643df87be315267dc32319f538261a2833304c5381e30886970c5d381635d810705fa1b7469982e09c07244440c4e018e3a31826ffc16f1459106e20d8c569bfb1804375863b0bcd026e6ed809b051637ce6f98c5a9bf72d1c0918a289bf331746a98c4a9bef0e7436e4df599822f726f9c499179537c638d8c609bdf184434b87670c6137b63908c609bd70be41704de98bde11ea6f3c4d10a5213a2179c2f318a5376e3028dda9bcb14dc37484ec9bc717b46464de18d7a16f2212c42518ad058e0b18c4e882f105c62b4ddf865e0cfc13143dd87ba315229fc035189a04140148019002a004c0c28127025a05a46368c5103363152278c03f002113b6278853f09d936de26a810d09dd067e35d8029006a11cc626889f020e0bf46db40a5805200bc052819f1899377630286090ca5376e01884848cb317b434a8666852731541498c488bff17fc304868a80df0abc03740fd81fa096407c41af80e605ec13741a5835e15140d246558cb2170432a4dd9802e008404e40cd85ca0d32064c0cd0192009a6d6c323064a367467d40498092019401342ed86760bb2391c5c70b9a1c6a38fc71f0b921c8a226c1b1032a088c110844d01da36b462b4cfb864a0cac67d8c528d9f135436782f082c316142be81609baf122c2c0855a9bab150c29e87b90bea1eda525c3650fe2117a523c6c50de129165238a4514ae0fbc5254a4587e20fcc5224a4794de294c2038a4682f305e40bd82709ba70cf41774dd182c2313a6e7cdcf181a1f846044dcf8fbe1f8c6054c459b9a31143e78c369b9b1f843e48c3a9b9706c406d8c4b13fa02b458f416182c200740b24dc9814a31226e3c3a71b8b)) (q (ReplayFast.packedGroup 6 0x12ce32d84b2818b031462540c18182312a065c0cb1895031e0638c4a81a3034462540d981b2312a17ac2f518a50bbe1778c52886710cc62b4cc798c6331c62d468b8d163172347c68f18b91a4e3498c5c8d231a4462e40db81b6312a662ccc518b514de29b8c588dcf1b9c62f44e98a26047427446e38dc6317a375c6eb18bd1ba63748c5e89bf317c26f8c5889cb31342728c5e826b04d462644ed8a261b4408e84ec89bb313426e8c5e89b7313426d8c5889c331342708c5889df047436884ee89cf1b4428984e689c7313462f84e318b1136662f84d918b11bbe3778c5e8e3f1c7c63047178e2e318238cc71918c11c363868c608e231c4463047158e2a318219bcc61066e313a1a8c6f302720b4c1f083508d131a24630415582aa313a0adc15b189d0d3e37983e105a60d3a1aac13907c21bcc169835485cb0b946294415882a315a175c2eb18a50cd6630833518ad0cce62b8333189d0cee62b8c4f0676314a211c42318ad0ce662b833918a50d06630834118a50d1e630834718ad10862108c56885710ac62b415382a6313a20ec41d18ad203e4078c6281d7312c0758c4899c731446258c5719c631220e3cc5718a2071c62542b598ae317415a8c4a8097012c6254045808a312a1a9c3e10de604e41a9434d82720f84169834c86370b4c1c5811d06350c7e169838b0da2047418f403b823a01dc01d445b98c6116c62846ab98c61aac62d445398aa114c62842a398ba0a8c625429d853a315a07acc5101ea3122077cc4901de312a22acc6308aa315214fc29f189504de09b8c4c9023204463146f18de2317a675cc6318ba33ac62d43db87b631521ecc3d918a90f5e1eb8c548ca3194462d46578cae316a321c64318b519363268c5a8c8b191462d428185023152142c28518b509fe13f8c5a84f709ec62a427d84fa3122146cc5b051a3122147cc55051e3122141c28318910a46624829118b50a4e1498c5a993b327462a46e58dca317a184cc5306123132186cc53189a0c3462f430798aa317c1838c529967317c6598c52860331341808c52863b0b4c368838b06390ef61de8c54878f0f1c62a432187160474368832087770eec62a431798be315418b8c4c87a30f4462a430f989a0c3c62a431598aa0c5462643c5878a31521dcc3b918a90b9e1738c528397315c0e58c50889f31442278c54889331442248c56832b31446268195189136066288d811891082e1058c5083373154624819b18a1363e62a8d8f189905760ae8c4e82bf057c627416582ca313a3a6c5130da21bcc3a645e78da218942f344818a261202244c513091117ce2f98c608beb31742fa8c608bf317e463045f78bee317235fcc5f0d7e3182706ce0d18c135066a08c608f5f318462b87af18b932d662e8c61196a314a281cc4f18c2140c62c4349989e315c1a48c608e6f317c39b8c6086eb31541ba8c52865f313c1978c52867b318462b833d18a50db662a8c5306da315a6a3cd47189936766ce8c4c85d30ba46294c7f98ae313c63f8c528d1b1a3462e464f8c9e316a32ac65518b5194e3298c5a8c7b18f462d44a39892128c62d464b8c96316a323c64718b512ae03b8625095512b603b86250959024e0498c488943316c2508c48894b189425242958c4a01dc1c582948f771efc32d86f307c21eea25bc0a90cb612da027c1390152013a241c513090531ae6358c54992b325462d437d98a60df462b4cab98ae314c6558c4a86df31541b78c5685570aac62b4287850e3122685cd0b18b5187e30f8c5c825f313c0978c529c2f17bc70ac0431ac1383e1ae82268687005430f83429bb704140a2877d024d090612082630be60d4a6c2c105036a05a40a2481b820a05a46c247f18bde13ec23f46618bd61e6c330432d86720cb4131471d852e035606a8c4a86630cc41a082628a77041c17e8e1301db207c09640d79222212a04dc0ed0646035c2f08c5f0bba17542e08035189a00dc0188029002a11cc44f881b10f2384c629809b189e010c6b085ef0bda318462e83310682098c1468343854209b204dc035189a035c2f08c5f01da0c8c2ea80290b7e376c38e8473113e206c43c8e1318a622ac27685dd0136170401b8031002a0cfc197834304c60cec630828d191e312c0778e0f09de151c2a7855109661a8c151868b05a21edc3fb87f10a75384e11581070d760bf416f471d806a035c2f084ed0baa00a4279871d189e140c63088558bde37ca38ec5d509e600a40218473051734ec23c40ed806a035c2f0809b0b8616fc1458e1309a203b427785410e3a15ec00b801302ba074425a482f905e215238ec57b0a2212cc3d7871c9c27005c01a8c4d0b86035c2f08c5f104e17542df802900261c82145c017006a31342e180d70bc2317c41385d50b7e00a4009828b0e41209e17b82fd05e11c8623988a5104e23ec7088d610b6a17bc36d8c610e4e1c82708c04302c50a2e62b80d70bc200d426884ef094615a4708828b0ca9384606b85e1006a1344277854101da317c04d8ddb0b8616fc70886a10cea318c38e8c610e521e5c5fc4e118af612ca706cc4f0686314a705cd5108fd059e0b38c4e9be711cc6f0cd3b08ed20364068c629afb08ac6f04d738dd2180c2f34d6188e6354e23d8d3b9ab2227a670c22b0ed23812485c88308fe215e41788b4903f1c9442547eb8a76) (ReplayFast.packedGroup 6 0x312a3cfcc630f3e315a3cecc610f3a318a3d4cc5d0f5231823d5cc5d0f56315a033c067189101c60388c4a80db01b4625406b80d631221bbcc5506ee314a1c3c38718a50e161c28c5286f30de462a43838706315a1c0c38118ad0dc662b837118a90dee1bd8c548cef19dc62e46838d063172213c42718ad14166308505189d05660ac8c4e89fb316427e8c608e1f1c3c63045118de604e4288452f8a5e3162296c52d18b1055e0ab8c4e8a13144c37985088a1704e4289850a8a1f144c09c86f30a1d10be2178c568ea3144c36887bf0ea11d2e3df86f30da21d2a3a7c7bf0de6144c3a747ef8fde318a3fdc7fb18c520164028c628e271c4c630470b8e16318229ac53518b114e629c8c588a5714ac62c45318a62316263ecc53189a320462f46c18d82317a361c6c318bd1b863708c5e8e8731643a18c608e7f318439f8c62862731341898c5e862331541888c5e8607317c1818c528e73318439c8c5e8e8f317c3a38c588633317c18c8c4c8617314c1858c5e807300e46264037806e3122359c7bf0cb61aca15bc65b01520f8415b4199989a06646284191832231320d0cc4d034231221dfc3bf18a90676628819d1891068e62681a318a9064e62a8193189104c60988c4c811b023462447ff8ffe318a3b6cc630eda316a3c5c7bf0da20e2c3c5477198aa1dc462f476b98c61dac62f476f98be1dbc62d477f98b61dfc62f43c3878631523bccc5518c61de462f478398be1e0c62a478598aa1e1462d43d387a631523c0cc5518b61e0462f477398aa1dcc62d43c187823152053c0a71891028e0518c48813b027462440a18142312208bc11718a50f5663e8c4e8227044c627410b989e042c6264115989e045462941db87aa31520ebc1e101520f840ed41a783c204e405483e103ad01de08e807703c2069a0d2c11d00ee0e2c0f081a4867f313c19f8c5285530aa462e42a7854e312a1a2cc57068a313a1a5cc610696313a159cc5d0566312a3a0cc590e82318239acc5f0e6a3182018c0311891011e0238c4e806700cc62645338a663162294c52918b1327e62d8c5f193e3182364c6c918c11b1e3638c608d9b1b3462946c598be1b14629466f8cde317234fcc5d0d3e316a320c64118b51ab63df86250cb61ab235ac7bf0c4a1ad2376c6ed18bd18ee31d8c5a8bbf177c62f45e58bca317a2f0cc5f0bc2316a324c64918b518fe31f8c5a8bbb177462d45e38bc6316a04fc09f189135566268d9918a9025604a8c4898db31b4624408f811e312204cc099189100d66268035189102460488c4880d301a462440659896019462445f18be23172339c67318b91a9e62e86a718c51a8e62e86a318b50a861508c5c9a93355462e4cfd9a92318a336c66d18b919ae3358c5c854b0a9462b4c8399fa314a169cc4d1906317a08dc13905a6047408d46af8c4a196c35747878f7e189436887868f131efc1c586d10c4a1e2233fc67f18b919f633e8c5c8cf719ec62e461d8c3a317230bc61718b5185630a8c5a8c37186c62e461398ba184c62d44678f7e0e2c0f0846687970f2c62a43cd879a31521d9c3b318a911963df81e107c21192403c80718c520264048c6287930f2462a43b18762315220fc41f18ad117e3df83e10716117a106c20d18a1085610a8c508897315c2258c628fef1fdc63143b7876e315222ec1e107c20e2c22e44618f7e07841f0838b08c1118e3df83e10716078423143cf879e315210dc21b18a1111662a8c51088a315a10ec21d18a11146631845118a90ed61da8c548feb1fd4631445998c61164628480b9016318a401c80318c51ff63fe8c628447088c6284227844e3142112c22518a108a61148c508443088462848019002318a40bc81718c51e866318c5d0f4231823bdcc5b0ef6318a352c6a518c51fb63f68c629987318c6618c588ff31fe4631445798c6314422b8c548d53318c3548c5a8e67318c630873318bd1dd66318c5b0eea317a3a2cc6318b21d1462f477798c61ddc62f473b98c61cec630474998c61d2462c47a598ae318c3d28c608977318c25d8c588d43318c62e86a118b533b66318ced18ad111e631844718a932466488c62885b10b462b40df81be312a27fcc6109fe31623d1cc630f4631823d6cc5d0f5a3182280cc590a02313a0e2cc51038a313a0e9cc4f03a6312a283cc4f0a0e31823d8cc570f6231820eacc5703aa312a2cacc590b2a31420e4cc510392312a2c9cc630b263162254c0770c4a12a2286c1390de6144c28647918f7e1b441c586250f211e363df862507161e32275c513023a1b44275478f8c4a0e2c368878e894f01dc2534217842e314210cc21918a1030e0618c4a817b02f462540bf817e312a108c21118a103de054807703c203da07fc1e1015203fa080c07703c2040207ec1e100ee02a407e40f9815201dc0f080f881f702a403b80fa99b702a403b8cda997f01dc65f40f398a203cc62440f198a203c46254097812e3122045c08b189102ee05d8c4a997b318c65e8c58886310c462b4437886e315a0d5c077071607840d541ad823a01dc1c581ac83530e2c08e81e103510e261f0838b05a60e22340c68118b919d633a8c5c8ce319c462e44af98ba12bc62544b198ba12c462546878d0e3172069c0d3189519e633c8c5c8d0b1a1462e44b5815212d225cc0a90cb612e2067c0cf1895))) (q (q (ReplayFast.packedGroup 6 0x2bbc0ab8ae309722b9433c866b00b6336c526415782ae03842458589092e03e429e857b0b0616045758a8104462bd428b813f030a02540af8165022a12ac042810b064619044198af312221f0c43c88111c261d12368caef15d2130c4d7805b1baa122c2c4853901f224f429b8567033e2bc425387dd012a022c0498815102e088c01385850ea61b443ba4c53920e228c23847ef95d6145c576855f0a322bc4572816b01f213a42768d8b0a8e153c26a86e71ada12940af87ef0e6633ac0e1879b15e9313e674804b06a52b8e29c8d8115d2122c0628c52949b022c13645398a7226bc0abc15700b62b9229cc0f903e207ec5268aed0aca2b8c6dc415782ae14e457681ed1b7514e60ab853915d12b6e0858035009114e629c8575018a031c5408adb03c629342b285a5189e1fa42038af49b772a040628ae88a7314e42b08ae9018a122c54081e3149a129c04a4ae382da05bc0ef810b0ae615e40af453998a2158c5748ae50aea37020abc0fd01fe0b3c577815715da14e42bc8ae318a2158c6dd4dc183be14ca571c5791b81055e0f984bd149a025457340f982ae2bb4572805515c607ec0f681f3135e2a0452680bd01f203fc04a82cf15ce12f45774ae395ca01540ab8aed15c626bc2618cd1890a18245774ae39bb22b8c6748ae915ca01540ab8dd30916334425a85830445374e6ec8ae319d22ba425b815715da006c57384bd1ba62bba668c0e1030a12dc01e8497091615bc04a84b5095632fc66d80850b02184c419868b122217a46684dd995ca01540ab8aed1bab146c244860b15e12b8e5728ae315ca01540ab823f1baa089c02780c115d1375611f8ae515d2015402780ce9ba719ac33c826c9b7b1d9436f4ae395c605042948aea9b6f20740084691802232e440e468f8d22171c3474c5195de2b9c57986290ca9055e0ab8db700a6314400d801301fa03fc1678aef0a7215e46de8dc91b8336bc5744dbd8aca36ee0ef8db98a662b9229cca81036e078c5268ae90aca15d42d2853882af36dc0ab8aeb19d202f409f8a809b6f31444d781e91502039c6dc4157992e15cc628816d02ae2a040f18a4d0aca077a628cc511b6e33a46dd8aeb0ae636b46dd8c9715d536ee6288db719d204fc5408db9819e2ba2628c21915d2006c0098575018212d42458c511b9136de00d8013135e03940508ae90aea36be24584b49b5b13442854da78a2e286a6d1c8d508e235ce46488a698c71afc6f84c5d808611ea627ca810aea078c29c8a4d15de15943f4880503be2bd45788c971502317457545398aea286c54081e3149a15940ef8c4f19fa2bd4572852d0a722bac62e8af098c3122c2534c4f8aea286c54081e3149a15940ef8ae514362a042ba852d0a72313c5758af115ea317609f86f718af0d246e84c5389362b9c25385610ade088a628c49b15cd313e34a81ed15da1ed434c86551893122c25943e185920b1440b43439c1e3142120c34318b904e609c83e104810cc6630833118a50cb662b832d18a5026e04d8c48989b314c6ef8c4e8c4b18946b942ed98ae313c1768c528f7f36b4626444d98a2318c626844d1891033609c83e101991b3e3678c528717318462b8dd318a505860b08c4e83c31efc1c581e11b7517fe2ff8c5c8e471c8c6304d998f7e0f846ea4c5b9bba316a62acc4f1b82315a052cc55014a312262fcc4f1b7a3132625cc571c12313a2cec7bf0b391b463688db6819303246254049989e312c0248c48948f317c5238c528a4f3764624406f98ba01bc625419f8c4a067a08ec11d0a4d364e08e8de694970e2c1f08a4a9b1704746f24d7f98a636e462f4ca198a63284630410d821a31326bbcc5f1b16318a0cbcc5118c631340cb8c549ae331546d18c4c860b31346298c61060a3152358cc4d18aa314c62f86b118ad037606e8c5a8513318c62a828918b5043e6298c4d18ae043c62f407b98a2312c03d8c4c9adf315c6258d7718a512362468c5c8a271efc2898d92823304646294d6d8a261efc6bf46cb98c2315c3658c529acf313462a8c5f1b4e316a30ccc490c32316a6b2cdaf18a9219e62a8c5f18c231344338c6298d331346348c50800f317c0038c4c9ab735c462e4d2b989231746958c4a9a1b343462d443598c2315c21a8c50890f144c2434d15989a314c68a8c609a1334246304d4d9ade318a652cca5189934fe6b28c5c9a6f31446268c491ab6312a696cd4d1891346e6258d6d18b9343e62b8c611a1e317268bcd6718b9344e62b8c5318ba34b46244ca99a6e3172640cc55189232a462b4c599a7e31523f9cc551a3631323dbcc5718b6312c68b8c528de7314c62b8d1318b516a628981e10f7e16a2107c20f18a1084e1098c508387314462b81c3189d07466278c5703a2312a0a8c151189d07066288c4f0382312a2d2c7bf03c216922cfc5130f7e167a2d1c7bf03c2144c2d145a783c2144c3df85a68b431efc37983e10f6d07660f0813907c207620efc51303c21682054c13907c202a40ef41dd83c204e41f080a903b9166e631859b18a1166662c859918a1165e62c859718c5087e10f8c508fd31fcc63147b58fd2318a32dc7bf0cb60f8437987b48f7b196c1f086f30f791ee63df865b07c21ee23d9c7bf0cb61bcc3d944298852315a0e6cc4f039a312a0e7cc57039e312a0decc51037a313a0dfcc51037e) (ReplayFast.packedGroup 6 0xb7c17182f906d23afa782c1c31ba131f63628c7c9e070dcc1374f0185420a0a05bc0e7016d3bfe0738efd836602c277dc24d04be0d3a77cc7811b4d0d566858ef886a30d4412483549df317843bf84a30cad3bde68586569deb1e043784ed382ae174a412c7810ca113c603086bd0456042401f832909e2207440c8825122624444768841106621fc05980831da60b8a779c1750ab6075c0cc4ef189ca156a777c3691cdd3bb63b08eeb85ee1b72689c2ad1a253ba617b82ff06da335a773c0351b3a3554772cd47026d3b8e156826a89b7138426d4ee1852e01a41364edf830e020276ec11502c53b6e08581369db30bf46d84ed7831204b276ac1951cd93b4e1b48ed1852e09cc1354ecf8ef2115c40b4ecd82f60e22765c37304d137066e086b29d5b1afc3c987991d593b2644f8ec792222392668c49b01ca3acc6688c890d3a38f2762c56709493b0e143826c9d83137c26c855a9d7f0a1c1374ebd85861aca75dc613193d3ae62ba8d6c9d6f23bc45fc8c9117d3ad630f85d29d671afc3998eb18f4237c2757c6bf0cea1ad4756c7331be13aae0dd84990d3a2aec05481811a513a6e01a8e9a9d530af415b44d389a637c2278c22b021213c2681c6bb04560bec6814ea7836e038c05a4ea5807e06ec0a24ea385560352750c61f0d153a7e12382570699357608686c71ab93a7617d8d388d871b0c4264a19931a031450c4e9b9b3a34b274cc0e101ce3a5e03280a09d2b372404e849701c2131a749cc9119d53a3e0158e8e9d230384072819b0a4d3a3e0c6853a9d1b0a1411a4e8b8eae1e3a744cd8f026d3a1e07280b09a73175c35d822b06d61da469c82dc9d0b00ac29d4e838aea157c0ef4e818aa2139a73fc0e51c7b228471e84c89cd700d473548ff8976186447f4e7d9932342c6394e7b9b0206540e382209cf332646394e778ec6381a333c2990d361e64332c6650b66199a652c035194939d624b8dc89ce7032c0134cf599ea21ea147c315051e08d2141c06904da09f41414e7181c2087a737c2ad195139b607080e704410a46146829104c5136e26d855a9cd735541498dc89cd31a6c2c884cc9ccf241c451846c89e301842784e65845631e4451890711ba228448988b9113e244443c849b05c60b7c1b4836b05ee395c308869918ea18cc264876104e603a46c783dc9caf326472b4e63807e06ec7184e6186e60bca72fc1d102cd397617e8d41104d396e35d82fd0db5396625d8ae71bda0c946a04e5786d20dac72acc9504dd36c601785db1b6211ca729c907114533862eb8ce09ca300bc2ed812b1c9f11cc726cddd10a1392e000812a9c93160c065817f03ad391e2c68035093603a463d8e45898e390e71e88a09c1f160c2498e0e9c8338f446d4e3f98f2126c71dce3b114138f648988b89c77244c45c84c49c73016c07d4e378aea077a71acd55013d380e0088e03113d38ce01a8d2c9c6331e403080e5114233d40584e2f9a1609b247fc22b0e4e1cdc35d82fb0eca176c47f82e09c5b0b343594c9b8bc2326a715c0b50172038407380e500be3434714c19501390a0e14182629c4f1a543314e2583020e22711c2ad0d15388663780269c3f31841494e1d805a342a70dc6bf0e6637b2429c8c910a5386641280109c1f12e40654e0986d210c26f3c5db005e384c6f2cdb308e5377e081810902c5377647688a49bb3066c0514dd5838e087a6e9c2930cad370616782c301a936ee64a86549b731aec11585db0db623d447d891111da21e445282df000a11ca6d3c5e10c9d334664c8c9e98a315d4576c55f0b3d2bae117831c95d315a42734ae789761e9438f4ae599da3322571c4f7008611e2540c1c1044d293608581629437363c114450f8a8e143a49ec911119a16f246bc7870c251a062df85c11b55029e340867b0ba5028e0518015014d1fee46b85bc8fdf010c23f411b8a8e153408d46c3922621aa360c56d095514e606080bb004d055e36186c081f3004c00d809c811b286c29c808d15da1fec5728ae902ae03e45268c5081f31fec0468aed0ac22ba424584a702ae2bac5728a1b0a7203e449e8213011614cc0498a810fde2b8c0134a4d8fde14ca3fdcae515d2023457687fb0a65023650d8ae7135e02345748a4d15c92b9e25f8ae7011b02345744c519436314424d8ae715d202342458aed0ac2129a628ca1b0a7200d40ca806901392bc608a815e95df016c2424a4d8ff6016c5738cd1097a2932402c10b02bd1fee573815715d620145778c51097a2bb42ba85630b3e286c3fd851915e120160ab8aeb100a15d46d3480582ae2bac4028da79b4e2bb2402c55f15d6167c4028af10a32286a66dc49109652bd60328483892612d20abc15715ca120624082610905055e66d8157135e12fc57a4cdb992e2bb257acae7011a286a370c6e10ba5055e57a815715ca016c243852895eb2b9402d84830a592b8e09f810a82af2bb457784bd15ce130c4d78157143529362998aec8c7b2324470459d8eea1942045c08b091e129a26ac6010b39026648888cd0bda16f2046c58902ae26bc0fd8229044e160c0ba848b09862bbc2b7818501f224f425284a70c7a190404c8195011a135401346c18d82156a26ac103005e2b9424b846f1b26135445287ef0ab613bc47685370d822144368c6f105ee04b20abc1570d2a1b4457241578916)) (q (ReplayFast.packedGroup 6 0x17843ba86f1061a00bc299852905ee17b448a86950c12121402a805900b6336c48388e90856199432f82970b5a183c70b8c6f022a058c172827088571e4c3cd8811085633b427d8169131628f425f8a3299b700bc457884f114611ec237800b093604b40328185013d24563ba85e102ee193c2c08cda8fcb046c36285ed0fca0c1c46d86110d2e245432f87950f320db41c549158bda23a448388af08f6010c08a8e6091b717843c085370de120b6416801091a3244c46d47e589c6046c2f6802f1b4614a43f28497091611bc259889f0b061604488891511563b7423d47e58a5214dc271802f023617b43f28edd08f6358445785ad120e23a44688cde9dbb00f40218c359c1a3b723f2c11b186a184434b87670bb21f9261acda31ead245634d8795186a13ec472c1151ebd23463c98799067a1c7a3f2c5ed0f2a197c47488e5120e244445788d1122a11ec23b803d001a010c27986150b7a10f437a87e49b4718246d14f1f9e3e16f26d1cda30d653d7e674815e9973213c4838888914f32e443d463d8bb2322424f8275114e18f431a40d781ae22aa71ac065006a38d269bc0351a6d3d766858f369eb707340ae4f21845e0c6a74cc6bf02be057438b871906920cdc64d8799087a117c4ac4d07805e341a677cc9918de29d61558cee92e717b435e872d0f2a243e27a86ff1197333423b488384560dac19282da8e0f0624383486384720d3a42bc3490e3d1cc667481cd0226057a1acc88310ae11ea0f8cf210cbd05962f08c990c9d046e08d8dc1090205920b8c1c102e105ce2ba84b30a82167a0b2c52902361bf40b2417181c203520b2c16502363d6c028c7371eaa1a6435f85ed093217644b98c0d0c821214028805900b627cc51a83590e62243c465886302e2302427181fb005e38540b941718bda16242ba8cc30b2e38fc66e84b303f23a640f880430aae2e9c53a817103520f2a7adc1650e6e046c34c85ed093230345a687d30f8e31d431c8ec711b12d362ec84990562337445d800118a5190630285f30ba5046e240811a878f325432b411b8a52059439b811b0c12178435f8f55169a122c32086450ace12cc37885750b02138c38f848518c20d6c12c825300b2016c032809d06361acc1e38810969b18242f08b4d0d661dd4378865709c608bc242825d063632525a6c6091b45046e24085290235224645b84cc8237059439b86bf169a125c2458567096631842ba85830b02019438f8df102ee0c8c2e585f30d361214622805500b2016c01380d5052e138c017811b08de0d2444f87991cae2444448840a969b059439b8f55169a3c627aac4910e4616042594b4d82ca1cdc35f869b1eaa3d6c2e385f31b4e121402d85330f02138c37782f916ae271425f8b4c9eb737c46f6858106923d6625985550f713d5634d81650bda010c23d88af120e23a4456891310f6042439b822b09c600bc6b085ad0b5e197c3c9871f0e460c8c6d382df05f21e020b2c48102c907de30486af04b2121a0b2c16503ee370630486af1b47096424241f78a5205940fb86fd891612cc29e84a483ef059434c849903ee368c60286fd000a3d020b2c48102c9369617c818d0259338e0e8815c883b1e4c40841778eea1d1440641659eaa33a40bb848b096614f42ba857b0b063184032841d0c1219046e084850e8a092c12e805b02ca0d3c215441d9eaa05dc24584b30af6160c29e8c6100ca16042ba854d0a961784671841d1932342c137865107121e02671c05b1b0212143058da5128910760328ce901aa10743a2869b0f2a338c5218c3b03f6284220ec9450d361e546228c3b178a164420e8f04928b1dd440641779eaa33a42f08c990f3e3d5c30486b3090a1dd4129825d00b2195c6858c950936138c18d82f9031a251452d84df1c4205dc0d64f57993217846d386530ede1dd4685869b0f2a126c60885810f6510ae0e88ce902be059401080d5083a10ac4084da58b2236927aac6bd045617b427d810906521fbc45688b1122623b443d890905be1c1438487270f261e543cd87750902138c29982f9088e20427a9c28706e609bc2e682f29ea3045419d8f4f86fa0bd27a6c1b1086139fe24c8e7f19113d2e1be82689e9322a441e808298ff0654110479f98de326414f827f04d918560e88c7e86ff1854366837f0eda1e7c3af452182d61482480c91112013d1e0b481269e8b0e141c384da9e870a1c04e4f418d32184435e822b0bd612642ec8da31afa00b401788cd11a6244447688d910fe31d431982df05c61d84139839f05ee0da46aa83dc9e7f325413544f181ca126c0168c9909e13cf66378e569e7716340b685229e730be40c681249e6f0aac64c8c709e6b1034751c91111210dc60e38ea283271854760418380ca073c0c9837103053cce40f81249e6317ac34d8f2f8f2a197a796c75b0f79329e0b78ca69e5707040af4f2980fe063464a4ce383a2374420e8ce29b4717ac30884990bb2368c6be4f2799da2052792cced044d3c8e73e866886ab32641aa41f78bd618442ec81f71afa3c864748f1f920e234278ec87d11293c6e2b08c609e331dd46d34f1799323c5664a826c9e271a543454f11837a057a787c8b9106b244c41a4f0d857e2052292c58d02de1492772cd9d1b1e3b92785ccfd15c9045e054811703020bd2784c18103ad3c1e03481070456) (q (ReplayFast.packedGroup 6 0x178402886130ee21afc2fa87371afa01b425a84690ba535f62bd85811be11dc62408770988b0ab464049158c263be23a7c60b0e9d1dde3c987cd18891dc63bb8770919f1af41158041020e00bc48a80110526017c783826f064e0dba3bbc06d008217bc23d88ad1226233c43d88ab1222227c35e80510bb232246be860f00d21ddc143826d055a0c9c78384e28eef227c64480690ece1dda714c36b1ddd236e17083271ddd1dde44f8c890bb2236445b84990d3a0ac423884c90c6e1644014802f01c209cc71447718bc20144309806d008217bc23d88ad122620744558911113e08ac1ba878109c6041c017891508de0a4c24b865686eb01b402085ef08f622b4489887b103a1af4271822b020e0be448a861905c105c6034826e80db01440b885f5090201b42948eb280db05c402884810e6e1ddc24c85d91dae1afc25884af0d3a236c4aa830700da17140128a4705e61dc41ba8ec080db3b5c0288171090212c42578f750c0a121402a80590a521cdc2fa86bf1be21ea426f8ec1023201b40134f7582e21cdc76b80510bea1afc6bf80a70a521c8a4aacd1b12a71d9c31b48db8932176473388dc8eef3b5c02881710bea1afc24088db0eee1e8475986a10a5a05da46dc30711b51dde02881710bea3aec41c84810e6e1ddc713843d08be25544a98f738a6625424a9c7c70fba256433a89529073096441c4f71804205727b7c7570f193db63d782b50d153b5e02881710bea1afc25884af09021cdc76b85031be21ea43988ec09ed315b43c64e7b8932176402184810bea1ebc7008df1064613cc2968479115622c448888ed113e22dc42e8471029e052c0178e7b03da07a42634ed780a2389c3b7817109021cdc2fa86bf0eee0d342948dec9c4f097412f84848eef120439b85f50d7e1ebc2948df08edf092c126848486ef17d40128eba82e305c43bb83070ede1b1402884b1095e120424c8e27022a0bcc1ba83771d81389e2ec8e26914b1e5c380477780a21dbc68d85ef0eee322444f8911115611ec23b803d0012010c2798cad031a062c451c1c110091dde3b78051093217642408d1b02e217bc25884af00ca389c08a8ce909c600bc238889f11462294488890711da22ac46e885108f611dc00584f31ed2136429b8777148e057c17b8ed703813da62e2860500921f9602c84848eef12642ec87610c6a18dc307869d1a9209c43bb876b0fc9389e2f780431c2f11ec6c6cd8d11551dbe0b886c50ede0c1c24088da929f010c082869108f51dbe713876f031a05c4028848109361edc4a7811519d2137c6c98c610e62057c0d680c5038203a44ca494f8bde010c27d832b08f622ac458891111da227c42e890918f236142d78f688edf389c0b880510902253c70b8ce9022a014424085e1096212bc26f84d91b2614dc398815f02c6156c069876f148e0b946544e17805e17bc02184fb065611ec45888ed10ba242429f8f690b5e385a7b5c7270e8a1e5c3814f698e121c143c987970e4e1a846618944929f05c44a78f5f822a338e674833b19c5253e02882b500ca389c2f0861302e217bc258804309f611ec45888ed10ba3b4c7af848504be17c42ff8d7f19fa007c23580d50a2236040f08441129d3d7e02a805b01a93b4e08281b1038e05a40a3487999f211ec1b488ad12262074008805f03e3187c7af417190f2389c01585ef00a2126c7b08ce903e23224037889f1146244448388ab106e11ec0048cad010631bc6a4818702e107c643c848103e2137c6304b6b98de352478a483984b612120f8c0510bde1af443c8e270936184c0f887810bc23d8424084b1095e369c33a86090ce21a84242824b04ba016c5b58f2f09be20e25b5c3270f2e0d3c5b54839804601b476941f18056041c11582f9031a31bc6a4826d04e209cc1b482e110f621fc48988ed115a20e40f84f6790fe3d9647688389ec703a40424f61805a08ac2f78109008633e423d8369115622b44888913113e207464480110c26017c7afcd4904e13d5e30f8deb9a923b0a680c5f7048523360218d0090f31af411585ef00a2389c083802f1eae176424c8471113e244443c88cd0b7a183c6a48f0719520c9c1b48deb06dd3d5e03280510c26342c6a4826c9e5f33a40e882b501a939ce24b846e9c4f12042714da3887611744a54cf98d7a08ac2f781090652010c1ac82e280a312dc0284cdf8a061c7a66dc1bb19f132c630886971e5d303627b84e2980b06cc0a44af18f4a215a51ec5e1131528d602f8d0d014128ce0178d608e0f041c383498b9932342c329491580c232c2457c6bd09f60ca438447e5870a156a028c48100a11bf66748e208deb04540ae442b9c1a04546748e7302cd046e706811500f733a40b140518a52046c3f2807b0856370437e805088571d1436285ed0bc21dd4378830d0a5214cc0178edd08f6358445588af0b5a2444483889f11d211bc21584970bda126c48a8e7d1c4d10ae19e8ae680f710ac37e807a8c2b33a430a407b88561f943a2807a83e311ec004808680f7370424c85d90d3218442f68c0d12e207c423b8c05115614b44888a351812227c45b88d908e21324319802f03f601ea0f8c6f50dee07c42de442b8fca1d1408d86c50bda17843ba86f1061a14a4017842b092e122c23784b3113e160c48888ab08f600f40218af08857046c3f287450d8a) (ReplayFast.packedGroup 6 0x13cc01e86111aba034c0af4f7f870e0bd2493c79b124d301e2e682f483431bec77381a100a2176c24c8c071b1b36346474da3836e02c266dc04109f6336a603c6fb1dce068424c88391c4e1dbc0288769006a36742f785db00ca241c2588d1b033e3b9c3b48d371b4613ec7bf85590a8a154c3c78511180d368e69b8ee7006a36747af8da300913dfe2f784fb0fde22b446886351ade0d4c19581d91ddb06d4548490798ea241c45988e092330a5c6ae41a18df601442ed8e271072246445688a10342256624b846c825f3bfc097880483431bec7138839123222d442488ad11a6256430980351b3a014435c85db1efe068402d80ff090a06543028609026e3bb432747ab8ec21b720d0c041006a36740288a351f16039c77f80b1016606c40db82970676057400d8055013e12140d087aa9f1700d40ca809f0a6601ac1108f858b0612d27bfc9591ee7184c01a8d0b1baf316c74b80eb0909249e19587088f57184c30286090bfe193c3d5878b19f9246601a8d9d0bde11ec23b8c8f007a010c2798065004e3d7c40280c5038210ec22e8927123207ec7b94959806a1bec6ce84b71c4e20e40328d5d1932342c3db80d1018e09bc74b879b004e02741c28387094611ac0ca8dd7087611744ac4907896e11ec23b803d008613cc013815f113711a40e984b28df7014435c85ef0bb6226c17e8de7005e36c437d8df2913700d4483889b1aaa138414380691b923de624584a49c33349441488ad1ae611ec4bfc00108e5226e48380510bb60bec3b4897f0c2238a42ed876f1c4e126444d8c8f115a34744508cf708e125fe11586b90bde349449e85bd115a23d443f847b08ee1b5c00586fb05bd241e4838e190526355430980510bb625fc7ba8c8f092e36327bacc5b15de028a4bfc2931aaa184c01a805100ca12bc2588e6b013a128c0758d810182121430286090c16194464887730e5216442d2810d12fe009a70cc90700a238a470c4e2f8ca6193c1398761075938662ed876f1c4e226c64788ad1a3a228467b8472913733e444d4db7864e340a668c09d1227031c6ae49078c3233e425b876f1c4e226e294837599d2042c4028163069e0742036cd5908f611e42db84f3103237b40828e0c80a3014448985f5113601b402083750d8a1204483873708f235f427984b508d23342482c07f120a0202489c06d008217bc483847a92230eac1d7836905ee0bca483c8ed1135241613984970ca523b645688a1005a232624d846e915706ec63b489b890222aa44cc89b1131223e44d888e90e3226c438401191920042459c8c9116516f647685bc91ef23b470c48eb91da23aa410c9071041231e48388c6909f241c42748f3920e241246ac9131b6d234e48988f69143244c45048879226221a426c91310992066488881890ef23cc43b487391e621ca2dec8d30b7920a646a85bc802320a400848219042004240cc819002135760348c991c5d00960128d5c9dab039476a41938c2e064a5decbbd102d3dae7b587369da73b4c0e84e5986463962634cc690329196632c86a09a1334243d742af8c0a0aba702c22b1c09001e00383169163010c458444d8bc21132658c5eb196128d60308a34915f17bc4574ee98212220a147c039051d3ab617e8ee89cef175c73b4e918f363ab26e6c0e71d210bb608a82ec814b00b405240cd86b603323efc7df1b9931de0218c769a2f0a6468b42e184560b8216dc22b05b50b7e11582de85bb08ac16e42e384560b8a755cd411d553ace30f8f789d5f17d47594c83864a320a24ac46909293aae2fa833d1ee922ae2718f8500a217d41ba86c50e6e35f47bf806d00823e0c25a8e1f1072227c23484910926244432088ab090a11e402a805909e6009c6f88eb31d5e04543d786871d553e2617982f106d20c8c2054f8785520a841314f8580da01042f7847b09c622ac488889f1efe3e0e24c85d9005e11c27bfc4810bc2014430983750d8a01b47bf85f50e6e32847c0cd7d08d212d27bfc06d008217bc23d84e3005e22ac488889f1ce63dfa104c591088208227bfc5e100a2184c1ba898b0c1219c42428d7f00b2016c0118d0b01413c6602a815e9d772034408869508ae039c2644dd3891612d429e84aa928b1a5440648b182120ca443dc4fb029520762fa8eba8ee31a8440e444d8f02374a1bac06d00a21dc41ba86bf0bea1e843998eb31c020c8c43d88cf0902010427984791156244444f8c890bb221ec45888ed10ba140c084814f03661134017849908e1233e350894490f71204296437589020dd240ec6131e310dd603680410bde11ec456891310f6207402883751efe184c46784e286eb01b402085ef08f622b4489887b1156244444f805106ea322427188db820e0be446d4f7f8bde01b4020847b1df317644558911113e3b5e24c846c91b71af411588db05bd387e24584a50a7a12d23b8c48100a21dc435f87370bea35f476b8e1f00da1a7425a8e7f08d212442458493050e1904242805900b6028270fc4810f02178402886130bea1afc39b84df0a5237c433a89151c3e194276bc4811dad2ef65e18bbd0fba2f1a76bc0510ee217d435f806d0e6e35f477c8ed69efb17d41918f771ef7140c6f64f798bea1ebc7114f778bea0c8c1928f758f5e380277cc7671072126434e84b50aaa1504245878d181e3bbe30486b49daf))))) (q (q (q (ReplayFast.packedGroup 6 0x176c0128eb118f2228445c889f0e4a22a424d83750bea00b43098e5b19d2140c40280d3038203a426484c70d2a1644776c7a10d15396e30986bb0456010c084882d00be35241368271192a0da417d82e086eb009401680510bb617bc75d85ef1d62009402885db1ec21dbc7138c7906ea396c44f4eb180a2009401685db0bda3ac475dc0411ac1108e35d82fb08453ac602885db004a1aec7324e9b84e609b274acc9918de39ea732c5ed18f2227c6ac847708f613cc01e800b008631bc4028a4d03a20c8c7324e8b991218446b988289cf70aac1384e6d82120ca416f4e5b9ab2387e2798476804b12040124519820e0bf472d85190255386602084f70e3705b438d46cf9b3a176c2f786b909ea1cac23d88ad1996234c48486db19e60bdc19181370d9e15ac2734e1189e63b726ebce291b1234cc67b4d898d763622413c5ed1c31068647a87ab0ca9016630c8cf6804b01442ed81a1004a00bc239889f1bba356447d80591bae140c70f8d41022a38344138e110bea1c846f687630e4e1b7a708c5ed1bc611ec6748e109c3f176c01784731bba23ec44f87251d8e1aec08382fd1bce396c17086dd06461c9c3b1871f15e21e4c3d083f50bda385e30886689baf016402885db004a00bc2398e5311ba227c6ac81a10086358423c8d230b6617b427985391a821c84632c7630d3a3192390c7a1097637c202cc0510bb600940178473113e1c946ac88a9034201640208de31ac211e469186130b6a16dc27987211542350408a8e0d1bda209c3938db09543041c17e82e1105a0da402f8d0d04dd1c8627986130bb600bc23988a9020a14e44168d4100be34344898f0280b301442ed8025005e11cc44f8d59034201642818ce91542350408a8e0d104e1c847088d22954301442ed802f08e6227c39286bb020e0bf44e0c61905c1016602885db004a00bc23988a9105e227c6ac81a10086358423c8d230b6a17b427986130a723504489829313822a8400c805919cb19042424aa180ca01442ed8025005e11cc45088b90342027474a80eb018e36042c884850f4217fa4e0c105030a3d1c0cd49138bb600bc2398ddd11f60bfc6d886dd0e4e1d947584539820a176c0178473115220bc17e8ce51bcd00960d080251a82367429c8e0d0a062934178805519d2013418084b70bea34f46f686870cf6182c14145398a7206840128ee7154212dc29885f51a821dbc71388390932387c48989c100b61214027860b1f023a6a697cde31232334645a884901712a8629c80251dce06846a08e27107212dc2fa86130a62244c6858f75094212d429b8d7c922706ec0c8819501ce069c22e843b133e241e02d80fe8a7301940128ee71b3a00d40d080511c4e20e429c87690932241c298819f00ca34dc22e843b036a2a844a580cf1949241e2f689068a7314e44898065006a2566685809c8a7314e424b804300a2176c4ac8b3b8bda385a4acc195032220e47138065004a3b9c0d08d410962184c4ac85318bea1ebc75585310d9514e60128d9d006a342c6eb8e970b9e14e24acc45d087606d40ec8933194a1904022848488471d9436b402592b235542118025006a387c1438a3580d237224e0c035013e01ac7c584b501ce06cc2c189a292b301442ed822b0d76009402084230df638a402882fb1c4e126470f8959063a094c7c649598ed22cec5a784e11d151bee2f686111055108e01280510d7600d40d085db096e184c2118d5505263dd437d84970942042c28184b5026e14dc2c0858305ee11b438f8805113e0c8c1a4801b0e4a395c16e46fb88460a4c6aa8025096e184c02081a10ede389c41c8f75092e128425a857b0b02160c2ba86fb00b603fc24282230c1611141a6871e8df735547368293006a027463f805f03663bfc4d3883f0b2222dc25d8c911d75108e37d81a10a06009425b86131a16108c25084b50a9615342c188051ba2006c1a4838904dd108e02881a1004a00d425b86fb0216389c685850305f618643098c5b1eea12140ca825300aa016c78c80e7063a29340508e490846270237dc05105f6186435d810905c221fc6ee80510bb6009425b861312b2342c37d8c5b15dd1bee43f8845008200d451a8eff1a16065405140258342334425784b1004a140c39885371ee6136a012c1a119a2009402884990df6067c697482b905611ea697c1090932389c3b78e351a6e0314697834d064a3bb2697c0eb090a182c06387af1cf617342ff46fb8d760bec3b48d1b1c521bec2818ce9100a29340e081d1064610ec6e382dc8df704241ac82e11a5e321a012ccd11072389c0d085f5096212bc03280350c261bec6aa82931cd6027425180eb018e360406084850c0a17fc01287af0f4216442d28465087e254401346fb83421bec02882fb0c321aec2ed810905c221fc6ee89591e553e3612a84849ee717d436387a91be13cae7b98cd180a21aec11581a10bb617b46688e198c223862668c065006a3cac6aa829319a13cae2f680510d76186417d83590df7140c674880501a635721acc10900860d6417041a180a2176c2f786b90df6068401784731ac237cc6b9803d00160034020804309e620a403281150c1e3e347958f919a923e3e1b982709e57176c0178473115220bc17f812d03123caa7c6c0510bb61ae42f7802f08e635cc6b0800d1052010c08a80411be6) (ReplayFast.packedGroup 6 0x7860978467006a07842e746cf8ed21b52233c12f09ea1cac35c85db006a367423385ef032a1a0436d82f7026d173e35c85db006a36744b085cf00911a0647a88fb1ab237744bf847c88cf04bc01a8fbd03c30104367412f806a119c340812f032a3f2a097cd9d03c23e6c6ce812f03c3351c7a9412f8d02119c48c812f1f9200d402081e11f6e12ec0d981b71f9b140c5784681825e35042708ee71f3607767d887650c2617d44b08be10ba61e2c31d87a90d01069e0ee854d034d3d4e0348f5286030c0418482629d7f187c326c0691d7d04be0978035032a19342338fcb9dce39d62ed80411f362cec0348d0b1ce919366ce8035025e065409b82f71dce19342334fc78bba1a7c3064edd8c8a192c306464d8d72176c7cd8c8f115a2284469846d0dba1d9466186a117b612f45ee412f88ce176c07380410bde323c6b088b50006212405881b1025e28a464b81ed17b5119e2ed84670c9a3b747e38d37092e2cea7e3c5db08ce193476e80bd00f534d619e837d1a2904ce44788e2817b35042f68065006a36744b0847b194a22b4450846d092e12646858e971b9202f40998aaf05e206d419e46fb858a117a326c0351b3a3f042ed84670d72173e021895f0df634d2233c065006a36747e38fc90b9e01ec2338d811a6e06547738137013a0bdc13984970bb611b46428fb10c9a0a3421e87651f43117c5cf4c859bba23ec72988dd0ed2321436e407b9b3a3834281807a8b9f17d46a0833d0f5e3aac2958d3c88cf3f1c7e480351b3a173c773876508ce1e247d04fc99a823674180868905e1173e7e385f51a8200d46ce84bb0f423ec47558e01036a1a2477387690b9d3f1e0328fbd1b023f1c67481c11b413f1e7de8d37092e17bc2ed84fb00863f162368fc39a7611f27dec0351b3a3ef47e0c96100913efe23484a5093225727dec5ef008613ec35c80650bb611f445688b51142234c430846d08e6125c24c80051cd63ee47cf87291f771d9436a4fb9865606d40a74fb79c563ed66a28de29f671aa43064fa188823e845cf45cf887612642e786a708ba25245cf8a9f173203242b68d5b0949173e21d8dab0d1e173c15180c908ba2a7a233cfb10eca119c0f0c44101ce2e6c0f089e488cf3ec422086130bea3ecc351846712922e7c31d8ca09f673ec422086130bea00943468461036a25240648a9e9f63184c2fa86a10f4236aa7d7c37d04dd3eb624c8d7a9f5717043494fa98d3212642c68cdc9f4f333423e4fa5856a036a7d1c61f02e13e862308d128f23152c2a885108f131e442a187889f3f0ad47ceccfd198d3e6e24c8bcb0ed22f842b684a50aaa1e3a7ccc2c1056d3e5e2028aae9f270a841364f6d8d760bec707ce2905c100962fa8f6c801b383c0288025001a397402181150082002401e85db005a11cc454883d113e356424d8edf038205740af8e0d09e614e276fc0e91dbd3e466378f8b86e632547c0cc9904dd39762ed802d08e6227c6ac847b08f217a42da85ed0bde13cc6a0891300da187c0308f8080db176c239889f1ab211ec2f78d410b6e16d42f488a9105a01b408181050e4e383472e8db09f03017c7c84e0f80a20094006848103e7176c0168473115220bc08382fd025a061c6f38323113e35640f98041008607046e884f30a0614e62f7847683e7176c0168473115220bc08382fd025a061c6f383230456227c6ac8479103213cc29c806103e514c627981f383823742006c48103e6367401280510a62127c644889f1ca6356446e8e0f001a010423d8f810bde09d46a080cb9a8e3982006c051004a07cc2988e0f1912394c46e889f1ab235cc24f85db00de3e040068edd0bde1ae4065860f10513e0623d84790bd217bc64384f31a821d8c3904e0f9912227c6ac85db0bda11ec0068edd0d723a2a298c1f3004a01442ed8e0f00823e047c58f930a613e562818e0d1ba13e4e7318e5a9f1700947078041005a01442ed85ef1ac1368e03080e31b453bf603080e31df93e060128e0f008200b40288f758bb63d162f68d609e57006c1214e0f83e6383c30984af096235246378f4504e13b7602185031db9032e02885db004a31e4454883d113e356424d802d0bde11dc23d84f309f600f4004880501a607040658f2a9c1f07cc2f68e0f1eea22b423b8e1108f53dd601280511ec3176c4508c789a6b17b402184fb08f61edc665832b0f3634d2707c0510d7217b4012802d0bb6126c63c889f1152356441e847708f613cc27d803d00120034402893d01a60704707860f1e5703a41368273010507ce24081f286eb038c0eb81b7134507ce01280510bb607cc020898706e918f63b4863c930f322445088b9115220f424f8061005a38c40728e7f0362020c26380810d3a09d42c481e7032d0dd60f9804106ea009402885db130e396a78cc27f050a3ac2781c01b04e13ac62fa82631f0e0d2c02682429cb7140c030802d093631e471880e5113e22a40d8883f107a20140598083052e32f61398cc4930f00940f98061008208ac01680510bb6042441688a908e507ce1ba8eb1004a00b402885db095e126c63c889f115222847298d59107a22e446e8e5b00de12a465e8ce90a06201406281c101d2131c04281f3130d32f6037822b0086042423d882d0b66321c02f86330ec21da43b1861f1a9209b413886950f420ecc65e4e5b80a2)) (q (ReplayFast.packedGroup 6 0x3ec282bcc99017e325477180bd1fb2010435d8109064a06ec7fc803500d23b8472b82e319ea38aa7fcc0bd017e3f640dd8ff89dc70dbc7714fd9993231bc6a48d5d04da09c41398c9506d23f648278ce90bb6037c0e08e250eb61a4c2f48f609fb30bec35d810905c21c9468e88851206415c2f784fb065222bc7ec8704a0af3ec46578d0ea08306ec82044ff9a3e053a05fc0bd09fe17b405f90570082411423d88a700b1415e05e80bf05f6326427f8d0b00d209bc1b480350d76415c82cc5ed06b1415e0858fec817f326427f8d0b00d209bc2ed8d5d006a3554735836f013a125c4b080bf00822cea05fc035017e36040618e21155e06d40855055832a330c111505383760c940a750518206042c19282e29b2f365c20744ff8bb617b46a980bd0d76176c73244fd89fa13fc2ad504f99d231bc155904d83a2037a825c04309ee11f2824ce6d00222202823c819106541162ed8d609fbb042c7ee50438bb611ca6cdc5db0fe6366c2395041829e347c171503f8ace139a81ec297053240ee1b7826aa073127c016882d115211d281bc16d028d40d60168820a0670ad406f503189f61fba7d5c5bf1f5540be67e868ea05b2f2c2b384e70a9e1292813c447204d40ae27981629dd73bac76d50298a06058a2c3c4ff0b0d409e25d8810861f042c1878136a04b360410f5023852e33a406c5021830a021280fc10b0091407607080da8d0317bc2ed84f50e561a0436d501b8646074480cc4f31ba1399e73388baa02f227c80ac00108e1404e380890311a61b6a452c7291149404645a88490165403e3098fe71a1e010414b8c7901ca227c41f80b281973674065500d86760bd27e9c72b0d720bcc17a82f706461b6c7e98cf2a01720fc419438d88220e3420941dd8d9a168205ec1dd1b3a351c05e86c51cc1402644f8c88a007175c3b186970c611fce27a8cf2817b400c2f787f30bae07746a380bd1b3a0dcc17985cd18f2354c44f8c6f1d8e09c414b8d5f1a91401e6cd8700a00b24246ee8474a0070774800cd471b3a40023f9c1dd1a8e36743f990019a8239827ffc04500b93ff621c81b104451fce2ed85ef03ba02f41b98c95193209bc6a98c6e8e272124486446786761fca0eec0bd08ce077463e8e0d0e263fee27187199912227c6ac8ae28e27119c0ee8c7d067a38341868fc909c613dc7f58c9917b210f438b87190e26327c4b4894912da1f1422f82cd12cd35ae27b80430936162c6b5881d08d6258c4b285730a153fae2f087331b7b1dd452341dd9b7a1da423381dd1c1a34541c38fbb17c12a0e21d81d7036e2aac7f58a829fdf17d47f74dbd9ff636742338d4103ba383417882f7017a00b42ed84731bba23ec7fe872f1b793ff60168473113e35647d88de319d229347d885ed09e637ca7fdc46703ba38342818dd1036201ec05e8ff98bb63f2a37dc5690f15077623381dd017a010c27b86fa9fef187c3d08ff39a921a4a7ddc5690f1d1bee01685db08e6227c6ee8d5911f611f42d985b50bda18f47d8872f1f7507762338d351f92350405e8ff309e607743b482750c7a18442fa87210f1210f457d86fb173d077623380431a8202f424d85db09c22cec0ee4c719a9231c27fac4bb19861faa7f9c0bd00863fc62ed828b18f13fbe3098ca09fcf17d43d78613056a1a4a233c0bd1b3a17bc2338fe709c613d47f785d904ea322444f8d5908fa00240208cad03163f727f7c0bd08ce31f47f3833b09c613d401683230bde11dc7f4c8ad19962284484847308de33fc24b879b1fd13fb64b086fc949f10ec5278a671fd70b1422e4fe788ce1b1405e802d18fa0c8c2f7804309f63f9c23e88ad199622844848c89021e11bc23984970b5e33fc4938fe98f2e1dc27f3c46709c53f9644383aa9fc733346794fe1838205727dec7930dfd119e7de85ef017a36742ed84671aa63f727efc01b02b90e7e2ed802d08ea22a46ee883d11f61b6c36a839f0742021a7eecce90382057c7edc4f31bc231e26a9c0411aa631e27ecc7290f26331a7ebc37d1fab187c15682709fa7234c4814d9f8bb611d46cf86dc9fa3314c0404fcf8f2a1bfa7e5c0411c613ef605e85ef0bb63d82629cc53106d3d86016818b01d2126c63c889f1152356441e80811ea7002423d4e8198e609bc1b4840a9ceb038403f4d2f9b3a17242f885f706020bc2602c61f195528ae23f8d450161147e41a807e88cf02f427d80430bde11f47b088ac817b02f4773412f8bca177c7c340bd817a36741868035025e07860ca8136825f02f42718c7d064604bc706833d09ee05b40da81491b06230c2c6851e825f02f42718d9d0d8a0c34179836918fa0c8c27a85ef025e010423e88b510c222640f0833b087606dc20482971aba176424c8fc483c305b4602412f817a138c27a84dd18fa00d46ce8065025e0124674833b065e258c21d81591292037c15f845c825f05b42868a2a817b3b9c05e819508ce00d473a84670bb6019469b849712c22cec01e8ca4817b04bc05e876917c215a427385510f1d02f623385ed025e07846a085db017a01046f18d61116a001400188611a5e38640db8f50817b00d46ce8fc108ce07842ed80430179119e77381e11f9204bc7cd846695d335cc47044678bea184c7d8872f0eca119c65085dd0ea22fdc4bfc5691d021e2a2e7ce0d1a79119e2358ae912d5) (q (ReplayFast.packedGroup 6 0xef63968fce826302fc09884e2853f0f04136428198de0dbc73d4131817e0c5c05e87391a3204c401a8d5505023b6c02084f7053e418c42c90530b6a382a14fc0411aaa18446f188ad1ab2234445b83bc850304c401a8d19017e1ce405e8f4100d20a1c6aa8035013a36042c68dc9092e038418b8109008613dc27f88b51ab2218445b8f77099e1a6476b4131817e346435f8739062e02f424f802d1912227c4548d591d4620f409880611bc632342fa9063021635943c184f3053e09cc140827b010603840718c5f1d12004c00c81631d6a0cdc375429f853e187c18b8c6b07ba0f7c1b4837b087217d430f86bf09ba13942288eb50dd237b46f883230f261eb4205855b052e01d4136429f8bea1afc14f4d6580c206146c780e301011e0e39c8c8920de04c2375c5df1d610a7e3c184510dd63ad2098c739017e322445088b9113e356424f8d19017a31bc27f8ce920b613cc098861f0bea352475780d90d1a162c0708695099d04c682d84f3017a02fc68c87391912227c6ac84ff19d2413c0858e5311ba04c42ec849f1c0e184435f8fc5006600e414f827304f618cc34b88670e6616fc2ef90691bd90a7e751831707ba0f7c01c803319d2042c26e84e502c6057c19181d3053e188c6b2505b817a346439c8c89113e356427f8ce918de394c46e88a9107a00b424f85d920b6187c2fa8d4900de036434680e10d2a020c31980090b6611f282dc7391912227c6ac81a38bda11da098c1a308a204c47104451893e11a4255895c853f10e4637826d1d020a7c153879910ce11442ef82629c0f1d8470387789f8b042c24f86fd08d2257427284aa89ff412c02184f70b6a17b4831832509fd346639c85d9017a13d42f78d67006a01a41438d551b92125c68c80411f89346605e80bf0e7213d46b380351a323d0608580491c5b13947df4d198d7a042402183291e8234626b3c5ef0d7a17641158c891d16227c30f8d590e4a11f4825800b0082413c6378d49064e419c1384c8d8456042401f882c8e7302fc18b80bd193217843c08c950ca2195c34a849720b600d46ae80691aaa0a3c161826f07be02741b780e1191a1afc4338d670e6a1ce4716846501e63e1a646c4f50bde41e46468d59116e132282dc0bf0bc21e0464c8c950cae125c328802d20fe1afc4338d670e6a11bc44f88a11ab222e48408de320b5420664a8c990f3e31bc13686b31a9141fe05f802d0bc21e0464c8c950cae125c05e84f50bde41e4020847d20fb22b483dc8a108dd41e62f786bd193231bc79b826d1cae0c9c6a490758f3641763848ff59212240c6658d1d1fe940e66ee846f092e0f1a816c9611039397e67483491cbd3fd6171800b08f93dde03280350296053c0b681b1026e360400e8da09daf01946aa80350d7e0c947bb87af056a1cd4399868f0d6a03bc164809c9b2b176476b4c9d8e5a1c1262cc7a51aed0ef62f685d90d3212647d48c591ac6115a05fc0bf1f3602fc82e80bd205a365481c8503193a042c30f85d7130e258401a8069050e35546968edb1f2609bc04e8047077a03fc5f087631fe9261e0208986a0d30cdc1a58262a07302f405f905d1b2a187c2eb86bb2072010483a84f320d200d403482871aaa4194137826d013a372476d830f064e3b841b482a901c2125c17b834f05ba374443f81b1108a37740579077800611d283ac0bd20ba02fc6ca85ef207201042eb9069006a01a41438d551b92125c7e25069817a417405f8d950bde40e42eb8d52832f06c40cb50398c3e31bc6a48ce91f2609b413880df01b20a1c1dc83bf03823b6c01981009b2b187c2eb86bb021241d483183251b2a06ec81c803500d20a1c6aa8ee104de02741b480e105c621fc42280b4a073010c084822b00c240e242cc325021208ac42c905300be01a4834885c9b2b17d430f85d70d7631bc6a4826d04e21a4c3468273050e0da43d08695093e0b8c3b18d9510fd41d60218109045613ec19484ff10b2017c81c806889ff042430f8c6f1a923464138801306d2037c17181b109fd41ce47d8ddd208540b605f8499205941c67d6906f9a7641aa64ec5f50c3e175c6378d4904da1a4c3468273050e32743d08695093e394c3b188dd0c6d41b63b18dab18521ea42b687869d13042c744506b808211e27c9c61f04f63e4a68cc1090c3e31bc6a4906504e209b4192836907720efc17188811a32053c0d880df003a04da42cc1090c3e08ac832905310ba216468e82e306d209bc143806120d300b447b506786d20b8a832c36f1fa9418e30f82ad1a1d414e0849052a0c313cc23f505f852e320282ec0bf0c2202f435d822b0bae17b449e889f1f593f6624f802d08e93a6e30886991abe18cc14b8e9a8d0306c40a74315829605b46c040bf817a02fc7ec831505f61a046ae82a1055a41747d8843d17362d1c1b0845ea0bb36dc824c87f201f332c6474ff98212336a340c0bd062a0bec05f8fd90d7601842ed802d0d02417c8078ff91cb51b66115810920911a0634090431f6237743b2872f11f61b6282bc8d30db10c5605f8c99192a415c085905d006a35740348d55061e09bc4b08e33008e04dc18a83bd1f0e177434f8650a0bb415c05e80bf1fb241742ed905f1cb7010472d505f8bb602f405f8fd90bde354a82ec0bd017e3f640169043113e22846ac88b920b7126c0728c8f1ad2) (ReplayFast.packedGroup 6 0x66c8124fa5817a07540e38e190556036c070849d0d3a38f47c14f7798de41920eac1d519013d4e72684749d330cf41b68e988a7700bc29d4d758bda3d4c6af4c8185563202492c36d060e217e36282f28efb175c31746218d6a1a321e8cfc31f05075682783d1017a061c0158e1902d20aac3be81b103aa073c637828120c60dbc13486230c4209cc3088105024e212c4288d8311be31dc8018ec08efb0aac80e8e1918de0a04155906306de09a4307869704e6163e2ec849f1aea18ca1e8d04f09f602f40b48043020a17bc0c3802b1c321df40c38c6f20ca1e5442f82ab06de09a4140860f0b9a13ec0b480df003a0bcc18383d1124a163a7b4c69d09f61e54308865f1ea734c43f74f418692140c7824f31802600546d04ed786da350418a4eb782de3a7e2818dd09d33350417a477d824e1df47694e7b86da35041774e19992a3cda703c36d067610b26b5c4f302bd359e39486b90dfd346617b82de99773adc798485f82d222bc42f88b092e7041402188f68b1f1ca435c85d70dfe16f4484457f81e2098a18ac11520190c4e0328d811b410b6634a8650817b02fc2bf82d90b1e0c5405e8eaf09e63be483540bd8262163c3b380bd06260b64714849917c22e1c5e587571ed10c562bf8315026202f418982d91b021ba42fa8d49199e32a406d87a91c491ba60e38fa48b1f02fc16c857f20590c5616c80bf0afe163c75785f50f4235dc3748131017a0c4c83181b7062a042c0ac815b126a38ca18ac1b70876069c74f8315153d163e05f84e30262163c4b94c6785b215fc8314973826215fc16c8fb1088202fc1de846120c51ba62bf82d90bea3fdc05f84e3026225cc2c7c767088215fc05e831305b238a42c7906308c22e7c5c086e9173925ce2bf82d9017e04c47d88fe708820ef4230c46104ae118a1dec94910390b6605f82d909c50c561ae845c85b30c4c01a8131017a0b6408583bd06d60c5414c8b1512c22e1c0348d2d04ca013415b82c1057e02745cd843b0329243619b845c8dd3158c7b743bd862a378c45688d1008217b41898131077a0e8c7d4819514e50ef616c831512c2042c189803512320ef458a8a731a5a0a740ca804701ce03fc4f2431599760b661898131017a0b641b583250bda13dc021904b115a22d468e886120a60c5216cc0bd02120c4c09882d91bc622b445a88d110c238640ca8a73077a0e8e30885d909321a6463a83a30c650ef618981310c3224645c38b151a16105c57c839917350b6605e8109062617b427b8043209622b445a8861077a0b6405e831309ee010c2f6904b115a347445a8861062a2abc09e8a28862b042416d814b05ee05b40ca8f7685b304241de822b0c32176430882ab1a4a036c16c83148aff02fc27180bd0d7a0c4c09880bf09ea15fc1b5832712e6243402085ef0dd23fd423e87930f2e1c1445687271a3a228469082dd05ee319c678c5d908e5319e2f08775198e17243784bd9821200fc820490d864e0dac35e80350bd61e6c14c87091206243468e889920a20b7463382f703c125ce05e857f064e04c41b584f50d7a0c4c01a85ef17b21c243c9879b12e6042c2e58ccf8c3e3fca663c6130d4236aa2e5c5cb00912f667fa80bc8aff13d405e8313026202fc2bf8e29198e41ac5ec88ad1ab22e1c45088c309ba365467885090eea1a8467e8f9d0ae6105c4094cc7826202f41898e2900ca17bc15a897319d241324b9c329114515fe05f84dd09ea2f6418980bd12e614242b9857f17b616340ca8ced044532ee189803502163f02189c0bf0626138a64ec47f199a1bfa53acccf08fd228e35e8109008613ec48582e290b3010c2f6802d093611ec4568d1d114232ec2384783838e036a39ccf6701091ba635e905c8db33644384439d8876103a189c313073a17644c3439d873a1b6405f902c8db30c4c4768de286270e7405f8131017a0c4c22845a399d2228a228c5f50d7e31bc831861f1a9209c4136868d0d260b243d48e2501be007c64d8eb50bca0a52189c1310bda0c4c22885d904ea32247ee889f031635647a98cac88a30c4c08580bf073a1afc2f084510e661dd437881351fd911463cf8313209e0e7405f8131087a1e64228818b0b1e118c5338b9d174215942bb85a288a333a408581c11d310c4e2f6802d026202f482588ad116a3474450886119120c4c65d847286271e7c05f85e1008613dc05e810918de0e7435f82ab1e6e0a141de80df003e01140258c9b0be635ac13187330eea0c4c37843bd836240dc0e3439d817e00b405e86bd09ea17bc36c804108fa22b46ac8ccb114222dc4848c89073a0ef422883271fd111461568f9d0d1e1cb47de43bd8d2a126c07284c8873b02fc27a85ef0db2010423e88ad114232246658909017a00b403088b5191a212441a86bd02621ba41de8c550eea2abc2288be119da2e6c1c7839b073a2e1c57c807f04ca02b458a46d98bde13d405e86bd005a04c436c873919d231bc827861f1ace3524138836b064e037c712875b1fea327466347398bde1af411581090652010c82588ad1a3a235417186eb80be0da41b58fd48db313d405e81310db2413c374c5ef0d7a0dac19390748db317bc35e81090652412c4568ccb18de359c68e890919320b8c4938a7489ff1aac32844cf8d7a00fc36c445180c200b40c580e3093602021eec1c302b9)))) (q (q (ReplayFast.packedGroup 6 0x11cc44f88a91ab21c9441e882f111e339c0328d8120fe04140218ee9025a061484d8fb1195e09cc04e80131bf1426e2f7865b08f9339e017849b031a31c46735099817a176c017866100f20bfc84f8d8120fe342c0829099025a061484d509f817a176c017807905fe126c0c68475115220bc096800b167542760c2866120fe36042ed82732137028c24b80431675426605e90978bb6393e0178e4e98e309cc6385095835e06b2849c361064140be425812c8e731e6c74043138cc202f40e3802f0bb61ce46c083130dd200f47a2473980f23e6c05e818d0cc2071c17f904f05561edc74a810501b61aec1b480e109361ce41704fc5825a04147e24fff993209c27cdc2731e6d39462b281a88cc319847cd80788cc302f42ed802f00f23ffc21d818905fe11cc44f88a91ab220bc447812d00163f0483383a5075209cc05e802f00f2062417f85db08e622a4417812d107a003c76f889f1ab2002c7e081031ca21d843b28ceb12c21982812c1a501d2297621d8a5d14d6265c165836108b93ffe728904e9f8b04b4081810719c5394603c80bd05fe04140b48e509ef71a5434e902e9d970eb46e282e09cb300bc239469789e639620eac2731d9501e603c8697017a07546f590749eaf0c8c0a74f53820a010c40c4e11808613026f5c5ed0f760c1c7e280431f8222b46a188a111d23e0c73c8fea8f7700bc2ed8d611c2237ca34bc07920ea1a5c3dd81d50f3637aa764c7450fd5393639387ea9bd71a647648be30fea2f7234bc07920ea1a5c3ddc0791f21198604d80488cb713ec6748115038235aa298c6b90f2e22946b38323065614c2066c7bb0a96196a03cc0cd00f211560328f56818701943078dea80f3030c330807903aa393422a46d180623ffa22ac5ed017a3e0c34c8ec9113e2f7422a87f51ab21abc5f184770be613cc74840cd8186198403c80bd020e075406686d11ea61de43998eaf0f42115c08e88109ea701bc2fa849f0bb21afc7c1869d1ca6237431b8c6f1a923e4c0f8861f0ec21a3413686b50772177c39a86f08da317d424f818718de35247c981f10c3e333c346826d07660efc3d083c1087e1b4426a8a68819b030c0ea80cd1c9a115c764c6110bda02f47c18fc30d32227c5cd8ec707e2197a726c0c30d2f1a5c3568bdc819b030c06680bc9c7b0c8c1928f7a970f322472681268da3127c2ec802f1ea61b42066c49f1f0603a434c8e3c8187198403c81d50bc21e0476480650526030c3098fb10ca21a8c066819b1b02027400c881c819b1e042f086bf087e0ef4232836506221bc2061cec90526019403c87810bc2198435f81d50186066c6c0907f013a0c9400980d91cae2e1c5b28239069a03341af86f0818707547648e7d0526019403c87810bc2198435f8c990f3e395c32889610186326c37885f30d661cca1ddc5770f71030e5c38b1507760ec45398b9b03ea07944f280c3155d3b2603c87810bc202f40178c991d9240e443f4ec980f217843c08c9918de32541368d490ca21a5414b90250b7216bc2f68c791d92198a812c0bd020e01e433085e10f02326463781d51cae32541368d490d7e0b8417b86f10e6e409439950918382037a806c02310393fce17b82da8da31afc0c3812702de1cdc368466180f202f40ea85ef201a01947f985d9050e1984692cd490c3e09b2330c107050e0c9c35e822b0f3618442de8d2510fe2424473906f05be3c1c380836905ee17042e6872704d21bc414b87790d2e1982806c1d50d7a17bc05e810704563fcc806908fa0ce41bc846c87f211337747c1500d8bb23a2a7f9c079017a041c0ea85e118de326464a8e5704da41bc6a4887f11d63fca76fc02f1dbd01e605e81d50bb61aec17e8079201a041c6f282e10ff634aa806c065020e379472b82e09bcb00bc6f24079817a0754844900d030e01e427681c10a063744845c3231bcd01e62ed822b005e0c94709887f1bba25cc03c8474a01b0bf42ed8107005e04b44288ddd08ea127c637900ca11302f42ed802f03aa0c9c709887f1bba126c23a50879aa22332842ccc30451420e3968702a1032174466507f99d20704189507999d20704820507586e607c2837c6bd064e0b8a834c5030e41134e26884d29ec7061c037849d1ec5419e1b481f198de07c282ec49d0109416e78e82e2a0a317c47e3504198de352406f50379a3e384a812c7990b162f8c5ed8c951932144c32b501d8c0e1aca7e2c6bf1c1a3f127fbc79d0f46156a6dace0d1a8204547fb47fb8bae18442f6822b0d761fec78f8db511d2384c31c84031abd403608386bb05fa395c801c12d103e0b827f9c79b1cf23fca7eec6c51fb93fde1b982f49fe7325464c828918e61962260c105098139e63cc869b0cca325473c4fe784e631ca7eec3071cc13f3e480884a9f8b045418382f09f873e0c7648d5e9f8317b423d4ddb8086041463b8147028a13cc27d832315cd075664081d5088e02f46ed81c71c32413c155836f1eee010c21985ed0f4a13ec1e84ddb817a00ac0ea8447030e386424f8c6f209e0aac1b78269020a05a41398ddb0086036c216843301c20c8c3d2808509f620cc6c1814a9f7b1af449e4f47820a3d1a76fc49b1dbd0c561b683149f5306140434ddb8362010c08281271bb6212c1918d831da631dc27984fb15cd3e961a4815c83ab07540e384451f4a) (ReplayFast.packedGroup 6 0x5ec01d83a315d23e0a0bdc2e7040641fc03c80650f6e1c1c21d906719d200ec68d8313017a3e0c454817b10e2223c6a48525074a036406f86c5022a0bdc07081b105e207fc102815902de1624764470799d20ad48264203840602f403c831300760b9c3db8d1b0e0e21ec8338043020a3e0c44f88a91ab2360c392882f111e1184362909b0bea220c39b8d4901b606c452e843d0e421e842798a619eae380252ec3ab074a1d843b382f70f423eac5234883805e04140b58126840702f403c831300761edc3839067036a10ec0b48203005e3e0c441889f02f61b146c18e110a7e2966279892d8bea1c82101c1690b1a31dc6ab820290f703846c08169087606d47c181ff10e222a2383c0bd0f6e0ad438386e901b605a40d8803b0bb20ad403c80bd09323dec7c1889f1ca6360c46e89551bb51c1e3db82b500f200ec68d82e7017a360424c8f7b005e17647c188a91ca620bc46e87071ade18ca3dbc2e710f633a403287b7007612641738a73012a2f2a441c10505f23ccc230487b807602f442ccf83104734ec53647b7807602f406c82971f851e0e44f8f828b1f1044207832306d20bd2292c2f906d60e92230c10505f2220a228c043065621ea173c07900760b9c674845118de352430f907901b209b4163829504a60402228c2e719d202f403c8c6f1bea01e401d86990c2209d4070858e86ab041c17c836b05c10b9e173803b00f202f41898355008631bc6a4861f04da118406c8f83113e22a46ac8725107a3d8c228909b0bea32d434685e505920a52228c09108a1118624e80e1011220dc1cace531f050d5601d849d00f209d430886990bb218cc62e88d885cf00ec24e8079017a0aac827830b011220cc39282e720c6301417c831b8d7a39b2173c2ab061600ec308869905cd0c2e07080e90f050b9e03c803b04ea163a10bcd0b01450246083836b20dd00ee03c80bd012200ec104c18d031241fa01dc09119d21edc01d8613062601e405e8c6f0f3e352483c826d035e410406c843b050a24b40d2810106ee04540a8825d05f20c9c18d8a58839b00846b5417b88c216445338b81173a05ec7284091807602440d7cd491ab9053600f881c812300ec05e8043020a1edc309831300f20634638849b18de3524048808501c2036406d801f036220742f7832b09f6382c0a74091817a00bc24d88371ca611ba047c18902d2082201dc14d19d200ec032808f1b42073403c907f017a062418983551045023e4b08079017a00ec0a6907f03121edc18980e101de03ac0d786c5022a012404980370122023c10b87750caa1aa462682f105ee297210bc079087602f40c48858835f1edc03c803b029a41fc05e818906260be464c83551a1629740d781a8829b1edc01d80bd005e01e4292814d087636046738079087a10ec21c80bd020a0c4c10b8185072a42140954217817a29ac17b8cd2829b1edc292803b1cfa019418985e100f202f410b81850312360464c8d0b04de02741b48387006e00c479881b103922b843ba814d060642820a6c7750bc202f47f58a470f360cac3a2816b09ea053210bc7b7007602f401782171a160b9c00988c51d2e22b424b907a85cf1edc292803b00ca3264685826f070a0e1c18983550bc2085c05e802f1b4229840e48ae10eea29ac32b830306160b9c25090a10ab600c42358d2c95c31e643dc8be294c30c4c3db803b00ca149403c80bd19320d54685826f070a208e0d48a728a4b01e405e82f91dd20e5e43f8ccb14d9085e05e802f01c236040b481b503fe21b44278f4680771edc05e831300f2208c637879f0a4a33a408a8f97042e10ec21e81c101e21dd406f82a714c20e5c570830b00763fb2570c6c505e6099457043978d8a0bdc1cb82f304ca2bea530c77519321784139839b072609bc3288657070a1aa46598a609f2f33a403c80bd031a37d66d081c1034a03a44cb42179046149408a8ce900f202f43db879f042e24b60c681a50202097402b845d125a3882292c079017a00bc3db818d0626208c292843d14d60bdc6698ce7909631766ac8a6d8bda3172535c775017a04142f08feb148e1c9c3a2816b213e3f3c0934a61831a29842b381ac8a4b149403c8217993202f40c6849b179629cc5cd856f042e086c84a86451be9149605e810500f21edc0c6879f10460c4c0d2843b02d2339c17b852510b31184535482380f202f43db882319d231bc42c81c101be0a5c536807906d602f417c81071d8e1c9417082db0b7216d47cb866894db0be4083818d005e40ba42cc079017a0be40c690249047216403c47b7a09e01e405e8f370f6e3a5415582731a160da424d818d14da20cc4258085104603843c148c5807a3f02292c02f0bc21dd40938a47109a1c9c3a288c50a491c1e0b4870694db01e405e82f9020a356439282e10b6a3172535c69b14d629b2850c79f193231bc1368651054e1aa4131509f8f36427619584f50e05426608a82f094d701e4359825f08be29aa673c105031a00ac074843b02d206d40ff86c3024919862eb849f04ea321423a4313817a00bc18985d70cc201e417f849919ce11d483f88a9190a04144178d1b213a04b2842c16b2109339e18980790ed2198405e82ff0056063413a909f20ce0eb483c8889020a213c0964cb9997204b2189c661017a01e417f8313005e176c84c861320ce)) (q (ReplayFast.packedGroup 6 0x131a1bcc36906e61aec16e837906460c9c19281d71d3d04c60db80e701fa26840eb81750aae12d40988187132d42a635d810905bd38d629990a90b12165c6618593215e0194189843b0966153c2458e3509de39aa71ac5ed087642c40708e35072a23a485650b18bda42cc8588638a1670fc46af90b191de22fc85250af862610ec07485ed0966124424583c70d32127426588b71d8e42b66af83f10c710f1e1e390ab8baa126c7228c78a153330c21d8299016e212447890a7896e357c03150a58d32126426550a38b7e170c6f8509f821633a46ee8c7b1c65426e637826ea127367418082f29f7317bc02184fb08fa35447dc507b836e039c0208c8f116a212405a8da31d870a5c034861f1d8541a62f7804309f60cac53a504d81fe0b04167868ea08321a410250339c4e40ca81ec6bb05f636dc16e83230e3d40ce41c845ca05f10ec0c485249bab33b46ea44d789ae142435f5025830a0634808c45704452e0629b860b17013fb622b82249fd70be41704fd38056063407280808deb0cec37a450f83863c92256c4ad0a8212a2286c50f0a193f3e29e854909493ef613380269f5f1e6c50146cf8bae1b3a7d5c75104ba12227cbc46b0a15382635d810905c23ba47044f8180c200ac52e451d9ab214727bdc4810a6d3d8e1928d028e0733343814f43855a3d0a7abc70b0ba53d3e19181b1027a37427a3cd4508f13d0e1be842e9e671ae43cd86fe9e6334b4013848f09553c162f485eb1d693b26835804120213afe2bd84b49d3314f428546978bde29d2260c0431b0a14fc34b84c09b131aec6c44e6d86d20dac75f4e558bea37b2707c22f2125381e7e08d4311d2357c6854df58aae12d26b7c6bd064e0d546b74ddb9c261aec17e83f705c1373e42e8ccb20d536266818d6f99ce0b8a6abc299016934ce3c98d3c9a0b170c2df906899cf0da43264cb78bea182c30487231b5531de010801d206531762eb8d891a663db21ebcc91088e0f5a5e5c3290d7a1c12225c333089633224e0c2f913812e0602d848896cb0be47074afb8bde24f257cc611013121d62f68de31a6219a2418c22b021220b2333cdcf174d0aee6f18d310cc909de3098daa80c7004c020803b053202f457d8b65052600bc6f58af91bc6257c08388ad116a350c46a884911d2018c05b866708ae066c6488b9b14e62f8415d855d04ee063c418887496cb0184015804105322ba44208a5d1bd52bee00980410bda00ec05e802f191e350c4748d051ac12ba60308cb695cf210c570cd43191d1b6604883270d7a1b62535c3731e7d247e7ee83730bb63f4a42fc05f1f1521360838e57064e1af436c906e8077004c05e810300751bce426812c82073e0c69d8de28077040c01d84f19a1613c201dc0130076040c30c80bd05f2041c02085ed1466378c2d788ad1a3a0b8201dc103017a00ec82f8fc28a3f0d24573403b820600ec28f801302060a4c0ff80bd005e01042f68a5d115a11ea28fc31506da173432641038026039405e81030a3e00ec57481c300260184020891f15c209cc13a811506761bcc0ae41038026018405e802f0082378c4af88ad11aa29740818e5d1249147e01d8ae90386004c03080bd005e01042f680e110be06345358ae1022a0cec782815d09e61bcc23f82730a3e22b2570c18d005e08ac5704a678d8a3d4242fcae901c200ec0e180130bda02f46a9885f0b62299c64c8c9520792ba600980e313ca03f40094ae1820e0be440c902e923f02f40c6801300c200ac02085ed0076247c4cb807f034a20cc0e18d59103211fc08384f306763742535c275031a018401580410bda038403f88331ab211ea533c0610056010405981db1086041c6a1833b203211fa42fc0610056038430880410bda03f434c844503860dbc53382971c0e217c11581071041299e0208d5f108e02ca52ec22b020e23524b7c22b1f7905c6685817092630a4c6ec487b852e1992267c2f9099d217e42188e90162197c0d8879308651ede19183291e9d1ba664c836f1ca900ee05e885900750e8e17b82ff10bd0e660cd808b80d23d0a01dc013017a00ec04583991a16004c05e803b01160e644f283a300be02ac64c8d5d04de10945574399805e00fc082806101ca126c0c6891f208e0202045c03b017a004c0458d0b002602f401d808b12320384017803f020a1ba40ed805f19323574137837d082e109421082f914da2e6c57c8aaf16ca22b41cc813d109a0492374c22b09e301a464c8fae81170384017803f020a018424d818d010220cc41f8819016608ac498896f052e32641be856f011609c201dc03b05260e8c0ffc05f03fd0e8e05e802f0bda257c4a741db85ce02ca01dc1db017a00bc009803f020a0184072849b123e208441b8edf01061114139803a83b7076c149806903fd0b9e410884283ff0dbc7c041db81c2004c07e8445192a00ee24d801300c202f4017803f020a00ec01081db106623d4040818503fe3a6464688b514d907fe278836d124a0f6c03c85db0d721eaa0edc83f0166326481e417b85fe04b201dc03b0166210c410822b1f1501e617b82fd06da076a01dc29706de09a2009c07903fe02f40bd818d03123604374907f008600ec0328185093217647c1889f1ca6356439288dd1a92118406c909b002617d404f82030f42356c76242038d3a25520ffc079017a) (q (ReplayFast.packedGroup 6 0x3e0a093ccc3017e01dc3a285890eea04740938eaf05323ed405b4127805e17841e381330de2291c2e681071ade049c43f82f9207104ce0db80e70266002c007810701620c1c41f843b03124102099c2f7036e039c0178127060e10ec0c4812d0d860812093c3270d7a412416f40bf824e04cc3cd8077017e1dd42f0802f0b26330c2c48533023a0f1c16c88e91ca6216c2378497098211346d3843b10161fa45d044c18b8e064c260873085b339f43cd86651932342c16c43c789360264189ce4308dd04ce0938077017e1dd42f087450b26330c2cb85890d7e1bc4299811d00263d5425985570916369c32b87e904e61c7c1ad8133052603a41e34133831206a4527412780ee02fc6618589024e325c75741278ee2125c017907d0bde11ec00481af1dbe3c3c04c40bf805e01dc3a28cc30b2e162424c8f83113e22a44508d591b0620bc45c8099098e131403280e10d3202fc75785ef0a7e11dc23d800b024e33a409980511bf104ce24c8013095e12945cc8bd30fee1bdc5eb40bf89e611dc70885ef0a050266074849b098d01de29980bf0626026425780770b2e04cc24c84a517322024405880317a62f445ea86d30ed218ac5a283c515ed04ce29980bf01320c4c03b8cc30b2e184c3508133035d18c61d986508093367403280351292329402480cf036a2a7a099c58901d23184855849b0c9e200c5cc40998a6602fc18980770b26330c2c48099026618c4437880b100612cc234848b0922124c327865511c203a485548e19cfa329401e8e0690df12cc234848b09262e6424d8e7d194a034458546318b2e164c29980bf0626079425943f58bb639620fcc49308d231e465241338b12330c2c9853300ee02fc04c831309661244249813303f223bc47388bf11a20fd20fcc589198614cc03b80bf0b2e164c04c83130966124424981330aae15542f686110d32197c331879b080e07e403d87690f1e0764569880b155504ce2f686110d32175c437865f0cc631cc1fe81f904e6062417f8769074a04cc318486f872a23a20fcc2971f1d04c632f84030cc5026611586bb026221b40fc888111c2340c43785d70c220fd404c88b690df1aec18985db0966399424584931cd507e645981f90f6b002c7e041f9826222cc45f886d062612cc248849303f21ed443f41f98d760b8c6c481f91cad21b61918325064e33a42818a4c8f6b29b42598469213d0fd634c861103f2019424c84cb01c20dd601a85d70c5e18cc3b482731aaa02720fcc0e9214904c617e810703f204c43da88808263041c17e86bb1bb60d5470982e107ea04c407483748f6b214c29dc02f025507e608382fd0d7607e414b8c6f0a760b8439288850ff632646398f1504e640ba29dc7fb1cad07e608382fd0d7614ec0fc837506d603a4098453b8362078c29d816906460c9c75b4375820e0bf435d81f906d604c463781871cae081424e869910de22f426541f98f6a3c74170413199ce1fec64c40bf80ee14cc661858901ce06dc0988299016e20fc4348205053202dc42488f1214e062425b80be8263330c0db80e700ee164c2cb858900820dd44368131016a02c40348297001e187c6ae826d1a521da4139827d06d207e41c383850f1e075c54189a904ba03fa0fcc2fb1b8e3db2098c589198601dc0fc853306ea02fc421887d02620bec1b58db71dd212ec3d08503207904c64218d430b2614d464b84b5191e11a424885f5026121b60db818b1b460814422886e86eb01040fc83751b46210c7298c7a90d700fc8294375836e0dd47618845112e3b9c73687b58812103c1918325064e1e4c25d8cde83f306dc073804103ea07e4421883f10fa21a410281870246062485783e78c3e0f4e1b9864c83f306dc0738da3016a01a41ba82970c3e09c40c48d5d04da0da4102876904e63f9443541f5836e039c103886910da20fc4278da301620dd4007800303120bfc09241318f42428c6504077998610ec2998589026232442eb807703ea12640178475114222e426381f9144d0dd607381b71d8602d20fac077198610ec0988c910b2e12940f2c54f09dd01de03b8cc3087604c464887b50a66165c2c480bf1ef210ec6aa80350ec212641ba81f503ca189c4ad8ec3016e20fc45b84c686eb10ec53b83f307ce29245318e490782372203bccc3087604c464885d70f6a1ffc29985930b2e12747208077017e12b471a81eb07e628da03bc49d01d210ec21c8077202e0dd44ca80c5018e02ec52283c307a609a24cac49d13e626544fb869907860f4c1f3806f13590dd607481b701fa268c1ba81751329405e074801301fa27ba03bc0e90956155c2458077002603f44cb4e41998610ec0988c910bae14cc0f28187017e38d624e8cc301d212b47e5895b93c60314556462798ea3904852429f83e2187c6a4829e8263330c29985930b2e162471a8131062612bc85a90b70bae12742558e3f17aa256c3139016a173394c63c50b781d210ec35090ab0511049e0fc81f5024d42d666185930a6638d4098843b08a942ce64b8df0a02f175c24c84a521661ae4415c5ef15f6405c41550b3887212ec3d0880f17ae19e41f88b12a15b1aec1bcc2fd215904c621d81311d8602dc421887d050e0de47d150b18bde349a857c6bb1cda42b608382e086f310ec21c837306f20bf417b8d5507bd3a7e3508655092e) (ReplayFast.packedGroup 6 0x14d463d8fc7094a019c10980f3043a03d44998aa5028204ec6c48a8f1942178c19840678376044c2ed837f134206ec18f80a900ce2562252c4a5130208544c244a58426087450a437f9f9600d218fc2190436083c4cf429180ee080602c855f0a6616942ba80bc83eb07d4084822b0f5e184c2fa80410b120804103c2ad1ab9080603080e5206a126c01688bb03b6132c14b8f1283d3128424a407780ee07a40fac7af0bea3aac29786ca83d31ebc30985f50082059439b86bf21650596115802f0bb61aec239889f11521c945504099864a379a03bcc97008202640dd80770b2a166430980590a66059408983f5113e20fc751808f01ca0f4c6858fa30eca10f47708369070a0e1c20480a90f1605045634165864a379c089c6130bea327c23484b52059026603b85950c2617d40208059022614b404c80510bc21afc49585d2822706ec0828041022613cc0a3814590ba0466665810c822717d402080990bc21afc75a8469096a258204cc1bb020a02641929037028902660dd86130bea35042ed80991086225404780e51a160f4c7d18ee1087a0da4204840f064634ca04cc02f1ca611ca047c0b1016a01846868ee080ef010402c858901ce06cc0b48077087e081c4348d831b0a1cf4191832509e6350472a81f50e6d01de30985f500821ebc0d980e700ee3bf40b2407782d206cc07380590b12210c41f885b11f221a445b873d1036023c100820709e60c8c0c28187087234f414985c30d6e1afc44980790ec2176c36e405980ee016408986a11d66044c04c80591986162408c81e9020e08ac02080e70d42184c1488187005642ac030904712090a4635e8107191e22b46ac8d1d116e270464882931d3d07a602c81191986044c04c80771a26039c35086130b12061c01590ab00c2241441981919ab2323a08cc05902261a84309809900ee33f42c98cc30b2e0ad47cf85ef03061a2c25785c903220dfc08c8ce3020a05a402184fb0fde22b445a888710c2052c7698323199210dc1788439088e200c1b482f70312370c6754191856a33f408386bd032207a40e885c10646332421b844706d23faa0f4c5ef02d213ec45881cf9aa21fba0c8ccfd0d420ad40c185ef10fe332c0c8903100ca184c67e86a1056a1a2c2f885f7030607442258f2f01d603bc14882631d2633ac01b8235063e1dd20c8c725110a21fc7b2861301d2061c7bb81f118e20be41b48085092e38ba089c09900ee016467e85931986165c64b8191056a14cc00984af039e07a467481d10c2a1af425284d90a3e044c0b38323211a170608382df05c60be41b484470865147e67e81570ab61dac30d83830ebd129608382fd1eee07c40c48d1b0ed20da476541e98bde05a427d87ef116a21844588c04839f01640c88533002612bc03b82b5192e33f42c98597097617d43908f730e460094364855b1016073c1c084328323126402c8c97013201dc66185890322356441f804101ce131c460887103d2323c28f41e981ce05a40d98eff0402017c0c490648323227c7c18098830716fc2e0868a821b13cc23b84790bde010c281409980ee016467e8cc30b2e16243fb800d101212bc43785d9093212947df8bd7021a14bc51381830132390c6444183806a407c0328035001a2f4c27984af008611e445688b51ab2228443088b708e2131c00280e103d2027c556814f0322033c37c84fd194a1b1c7be410d80b21fdc40484af0b2e21bc25284990bb2003403b8cfd0b2616242338bcd09f612ec75785f50e423dcc3648723004a04342ad86950ffe38fc5ea8769030521be02c880900ee330c2c486130d42009464b8467008637a46ac88b701323d72404cc9700b201dc1568808904f061404e41118222323a404c589198601dc02c880909c6176c64785ef115a354c450846d09323572404c04101ce33f425d8eaf0bea2bc439185db055a1a2c34a86a10932132c45b88bb107e394c83b8efe8fef01dc2998c668c4f33f47e6846701ce413450189f90dee27fa233cce903a220120b2c919016901660b285db00ee1fdc31388ad114211cc3fb81650bb601dc31388ad114231e468e84670b120004404805909e1189e2f68a6d1f8211dc6f1810b03a200f46b5446780ee111c3fb816519861624233802d1aaa0a1c1b78c810c9a0f6c0738c990ec2189a233c5db10de119c11586bb0bda358441380411c3121be2ed85ed1c291fde2c487f710dd238625d8fcc9147041c4e0486f805e05942ed80770b26330c2cb853309de00ec2a784b9114611d4454882f10de3862451c49b1eb921be17f81891f89059603b85931986165c2c4853309c6059443788bb1ca600bc67887750bc200ec45184970966124477b48a3805e11ba437c58909c61fdc2c48597198601dc29984e302ca164c01d886f1eb9224e32886570d2a125c265486f81ce12e485284a1092217843ba8ef682cb00ec074849b18c221bc85284cb0eea1a540b2486f830e126c074802f117622e4729883508ea3b7c04285d900c23e6a087c6c5021d20262f684990d3233723fbc4991f061a6471d46c38a66004a315c5ef064e0d3c451853f99d22932102c2051e6a21a2260c1051f710f1e68e80bf9126103203bc077017e138a099c4990bb2039c0db84c7116e22ec41f8e5308e20004093c003016102fe6618589017e039c09384991c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c0108c7701be0acc1a74205836207443cb843f20ce081219ac52d00ce0094199846720ce1dbc3154157804a1af40338ce90bde086c02c85890dc616640e081570b46042c279852d02ba0c8c24d8c61021a2f4c6ac8ccb116e242426287c50e11055e299821b00561b8c2cc81f30436126c03384af0aea00942f780590b12325c23787311142055c45c882c80d70b2c2324025875a140c2fa821b00ce01640f8806b066a15d425780250ac61d5c3c685a50f16136219ac61f18de35241368ce900261a3483c80d90592016c080402580d6187c0338c6f1a9209b41d685f50666086c02c8335050a1e7c40d8025087a117c437876500a20ef2437c957103a21bc4388b429037187c6378d4904da0a1428185f50cea037409d876510de206c438caeb064201ea437c2ff05f601ea40dc49b169d0cd63b3881b0d160b2435a8255052901ae033861f1a9220a419a85d700d5206e25786750d3a127460785618ac212aa1d6cc970759157e0848f7d05b50eb610d806700b20cd42af81090d760eb440d832520ce0b8c43f88df0dee21a63098b6a905331bc78a481b875a019c7bb43ad866a157c084821b00ce01643b2906700de0bec35d82e110fe1c946ee8885075a06342d847d585f6419c7748dc5195d1bde34e806f1051157e19a821b00ce01642af85330a6a3dcc83a86dd80261d943c5849b18c22f52224c02b020a0bfc0c68cb9195d0cd62af853300ce004c257821b00b2162436e43338436019c02c85890faa1ffc2cc8533002612bc1998449192e0cd436ec4e3094e126c36e895d10390cd635d81090e860cd4833832505c621fc6ee83f50b611126281881a8667019c3ff87d500b217bc35e86f70e52215c0e0844909e60cca224c72910ae1af42f788cb0891216e665847688930704394825104be097412b85310dfe0ad462584490f26332242bc5ef09f61fbc6668bca8def325c37b482d894e126c37a895d17a613142f087c510591bde3a380670bde14cc00984af0ffe16542cc87d5043601642c484a7005a126c37a880912ba2f345e985e10e621bdc0ab882d814e2f5a199c5a31ba20bf4083832306660b7c6c888a4905312742eb87630c6d206e0e083371ba120262f7822b0086042443c421799d237446ef81b103a2419c21f82168fab14cc0338013095e1ffc2cc821b094e126c29a8c970faa196c5e647ff80ce01642998013023f15d408f47f7999a1c1219ac7af066a1c7a277c69d09dd1f56128825f04ba095c6a083311ca91bd634e8b4c8dcb187c6a482828da3360436846e38aea047c02c44ef8bb61264632895501850f1e1fa803486f721fc1adcddd07e9086e0338077035d08663cb906f1b2222ba10bc3270f2e0f1c837421585fa42ba090c61f1dc5044e36285030e6e383472a40ab845617bc35e882880cf0d6c033804100b2162436486dd015615d425a84690916044c0d8812083c7372410c80a08243184c020812103c6084e281814d06ee057a0f1c613089a00bc2f78c8f1ac222b42d78d1d03c607ae0838b6483c7184c2f08d7f0d0a3572090c02f0bb605946b085ef1f29044e0558575096a15042a7835b09de14cc02085890d9201641ad86dd015615d425a848b0a82169408984690c26178429a8c97156a2ac440e86f7156e19d405386e30c9d044e109820f042d02ae02c85330156044c5578579023f157c2d241138156162402c806706b61b7430980410d9214cc51481b70362039c4f2805903c607ac5398b9b0aca025416585a501fe153428080531ca23d3c37a8de7089902ae299806712c2162402c835b0dba184c02086c91452044c02f8d0d1aba0ab47d180ab0432084c10e8a73155e2e6c091843d07d60fcc5a38f8b1bce2f8c3728683193502ae686805f0b2a01644f280ab155e085410781bd1736028c21e84a11f160dec0b28ec0822714cc514859512be162402c835b0dba00bc020811f11aa20b445688a9191e0fd4089411f805e0164083811f024201b45398b470a6a1bbc10d8bdf17c21f545cd476b9102384a3afce0d1a82395237ccd411225136626c814d06ee3c442ad46dd9f06390c158435b84020d6a365c7af10ad0d6e03380410b1216543648035032a3b6c2998535192e138c05e85db096a122c2498dc9013e08bc10980f301ea20146e8804d06b6098c2f8806b1f8d1b2624d80e5098e22dc45d8d591ca61b1e23d85ab18f10c160848329029d019e182806700b214cc29a8c9709c61ca427d8be88b8300d477284e30eca1ae439485db0da916c663d84e28b2f35641e84593830202a2182c30500ce01040158061020a0f4445688a111aa147e2d88c78894b0ca417143d18bde40c21bfc37f07a110361b4906f06e50f460dd80610082210c743431f893a020a182c10500ce0c1418f837f90b6336a18fc067065606ec02c8797112a0c7c21e8ec3082639b41f3431f8822103414b836919510c1603384fb0bde01041e882068523017c83241f586460c941824141857e119209dc73718c5019e03380778bb201ae24c80590b12399c1584067992e0a442ca807700ce03840728195006a14cc05e8d0b013a01ac25a40678a660a442ca807703ea06ec309804100b2023c08988430bb6394c43e837f00ce10f47728325021231ec6c4406780ee07d40dd82910b2a01040898613011e210c43e8e530bea) (ReplayFast.packedGroup 6 0x17d40cf81e31d6a04bc03b85dd0bc63e1a097cd410bea078c75a812f033e352415482a10c3e367401a81951a5a04dc1808199009e140a03bcd4900ee176c4c341e3825e067c15082a900ee176c6a48d410196171400c81e3130e35042fa8d9d032a04dc180874104621b0c05e42318e8213843b485f50a52003430487211ee61a743c58c2883c700640978fc90bea067c03b85db1a9234d46a08d9d04621d040f18fc7032a05c4294813705ca37b2118c0190b8a0aa41508f8706023a320f1ce631cb504be2fa819f0542187c15480770bb635246a08d35025e0bdc18081e31d6a32d400c802308d211ac11881bb09ee41c434f8fcb207e262a118cd41019634d46ce8e0d02c6141c68a815d070e0e141328ef30ab615a42b38dc90cc2195a0f1c19f05420aa409783010bea187c6a085c50c0a180c0cc80bd0d0e35f42688e010a163832097c19f00ee17d41508d491a82032c6ce82f11c1a00fc0978eb503c600a401a80390662177431e85b32089078e6a08d9d033e0aa403b812f1a920bc470682f304ce013c01341998c821b8c2b2412f803211ac09b819909cd01de1508d411f9217d430f83d918fa0c341c3838504ca38340978eb509c6006423484f7046a08c419887ad00ee15e20cfc19f09ca138c63e8e0d0bea187c69a81e30bca1a4c243857b0962160c7e784f70376126455c44878bea187c63e8e0d03c61794349868b090e0f641c283871a6a18946ad84af09321b760dd80a91559179663e834107b20e141c385f50c3e0c346a080cb1a6a3f243d087ad0e2210f43b38f6f0c4a1bc403a85df0bca09b4141833105920b1424f868d09162eaa312c4dd0ab508c62358ef083c7078c40e419f9a82032c69a8fc90bea187c0cf824704b61bd41418765087a08c413f86a304da09ac345868d00ea01cc1c387ad001a136c3a8872f0df62fda118c76504b6093c2f3878904ea3ad449f82c512ad067e2ed8d41019634d47e485f50c3e189436e819f0f1212ec3d087210d1638043528341050631e469d810c833f187c3b485f504621e84349800d0932067c5ea42318ed2005c2fa861f087a117c4ab8eb504621d043008bbc84631da42f3824504620a0c13a8af28dbb18946a080cb1a6a3f242fa861f0ff21d9421e845f0dba206c4ab8b0f144a3ad42ee85e30662098c7588b61048604f4201804b15562f242c28116903713843c546dd8bea187c3d483870d161a7c36e46259a82032c69a8fc90bea187c31287f9087a117c3b2897f0fff1cbc4ab8bc71d6a180c3a847f98bea1a8477646259a82032c2fa861f1b3a206c31287890f421a2c35287f90dba38041c382e50f1e066409b46258c3e3504065881b0ed234d47e485f50ffe383484c83091d62189475a896b001a18243464661805a198240dc015006a00e414a826c8fff176c6a080cb0ffe065424f863d005a16cc23a889f1ab2412a3ffcd4101961da469a8fc90bea187c6ce81370612189475a846b09ee139c74c897c8c4b1da42fa85e70c4a180434587a1087a117c3978bc68deb17d43d086a70d151b8e34380bc8dbb350468a834121251b0e33c860c8af302f43048daa8acb180c851431f84ea3b82002c00f000a038418f8d8087b33674362830d05e50ac630f8f870d250a2e6c784570ef20f62107cd37092e0a2c6bd41e5806a06ec6858ee11c55078e27b8077023f120405e407780a2258c2bd8f9680b300bc47b40258bd61e6c14c8e16802f15e403b8d0b056200942bc805903ca01dc29988e91a8623142b2811f1b0217ac03281e30146005c10783d11ad611da2b2c0250af2159403b8575094212ca299c7950d362464332411f80b2047c2b241e585621b0c01282b10bda07942bc80590d3616242ba84b308d2122c5a685e10a6516662f982628a671afc4c58c9b0be616620f2c53303c9169630486b283cb016415880130aea009425985410b4a15e424581e51a6d15e61588533002615d401280590d36162424d85ed096615e466e85411c7e1b7445b80430b4a16b47638f410f32197a36ec49b0d3638fc26285ad197518ae02a805b01b11666356879f0d650dc663783708b2b395c8374579893613122b2c2b10d8514d62ba84b88a5f038407282871bb114b632986550f161782158c02500b2162429682b10d36133407280e700d2131424b852f03c6026c6ae8533004a01644c582c30d66093415b84b7007514be012858900b21a6c29684cd01ca0ac4685452d804a22dc6ac8de289b31a6c6158ebd16410ef61b7864c875b342c32a43358a06315a0b8cc9902e10cce02080b2856709d46f7421b85ee0bfc17e8e7a842f1aec681835510d908164028157820e376a035c7610eca36ea033c3d1199a22ba012c067004a01ac1e888ad1a3a055c08486bd0652080683382e282af1ffc2cc859500ce086c02c853303e241d41c3838500261b742578ec080d70094199821b00ce01640ab811519c6080410b80e9030e081421f87970b4a150c2b285a114de01ac4cc421780ce055c0e08c9711c9080602c802500ce055c08a8ce30f2e17bc10d8589040a08042cc85a30a5a14bc009849b18c21bd45eb8bd30c2616843a986750e52369a102c5010af223920abc2050a6a055a102c06719d20094199821b00b21624009852d066a08140e082b31ba1081667480e9042e061c19182050567)) (q (ReplayFast.packedGroup 6 0x34425b80ef01a2040e08180bc872303841b840d181a2127463780ef0bda004c2ec8391088e106c39b8c79113e3564763810d1eaa3a6a20dc41b088e08ac07785ed01a2004c2ec8391093a31bc30886bb1cee3c7c25d88e91d36171c2e686238c4635f4259441b81a2106c13a82730bda17641c888791a8237ac065441b81a2176424e86990c22106c319444781a2127440d439b81d2061c0424391893a1a64308839b072209cc31988d91ab23b1c1e886390f363d7a1c8c3910737127434c861104561af44b78f1f11b223a431986630c720a5c3cd8268872331bc42c90b911d1034663785ed0d3218442ec8499104e18cc13980d1072221644748e531a860e6a1c8c61101de176424c8699104e18cc13980d110f2004c1c884f30af6140c2598d75092231ca1c8c61101de176424c8699104e18cc13980d110f218bc00983911cee1da422383d287231cdc7aa8c731f86138a068c61101de176424c8699104e18cc1398c6f0026224c1368e9b01a2034c1c888e89127126434c861101de1764413862f0026171c31184b30af6160444984470ec604ea449c0ef0026160c2bd86110bb202ac6b988b307a233a47c1880490f331bc1558f4a90b31a6430886630c720a5c3cd8f4a894b31bc1388cab06d21af408484a4904f126440dc5d90835111e25d8f548723350c7298f8314da043440243758532417a0e5c56f1e6103be07786990c22072c2ec84991072003440d8bff095a019420d839106ea21648118fc28837236446e8d591ca60e6e80a8fc08723003434c84991072206c5ff84ad01de27f42ec8481002e072c2f6861118ea18cc3b0839107361d1440b880d0f26197c474841b2066350c536907e8837005c3a28c1f1d9e07ec51d439b8d32005c60f85ed0b221f4c83f8c271ed21cda1c8c761002e307c1c8839b0b221f6c2228bb08737005c3a2844687231d8400b839b07221d9c5d88b910e8a106c40641f7875209cc41341cb8bda03bc34c86111bc612dc6a188e90cc60a5c14c887903ee27f46e580e71586072c0e184f71b5a306a43cc6990bda18446f18d4311d2198c14c8639096e03bc6e0801713fa039c7bd8c1f0f26309c3e38f2681df1a6407080ef1bc6356445b849909911c8e0dd8d5681df120400b88af18de03bc24b889301c21a642f688711abe132431c8297116e1e4c6ac810d001a0c4c60f904f0b2221e43cd84bb012e1c8c13648af81de125c070869911de22fc264477d8ec21df43bc4447888e205a449c2cf103509a6139826890f312b407748718086132466c8fc0905b33a4848426984ea0dbc637826881df03bc41c882c81df1a64077881b093221be0068bfe905b206c34c849d12e2038430885ed09922ffc45b88b900a203140638d591d8e23442eb8d2715762c6c23d865f127a18cc20380430d7609d476b481b8c121aba3ffc1c11f291c3e2f083071de91b0e0158f38862703c46c080e1005a126c38780170ffe004c242881b095a1b0c34d83130991206e00980f1090a182c3048d81093630045ff8bfd0fba1a6436147ff8e1e005c6c0849b005a0384062800d01821c845568bcd0fd6289c7a7813f08de201447288a11bce22e43a2869b09911c3e6c080e10902004c062870e8e433184245853d09651c3e24d802d08de126c016889f115222846ac883d11723f045368d69098e00242d18589204a0202371c5db208641146f988a91bba010c41788fb0b46146447246c39b02038437187751922176c63c889f1ab229b40e086c28dc7120400b860b0c12360407088170422115c361c481005a14a4237889f1152356441e88c51f8229b40048805031a0202324c5ed116e22e46ac88351f822b8c23b8001001213cc040818d0b45179e5da800d173d17962be85a10e1d15963eb87dd178e162c29b8b9e8ab7156c4ec89db0fae277a2adc55b0fc61f6c507455b940e1f6450544e7941a1f8c50841df83be005a20fc41f059a11943fa43d993c600344f74253890216344f441e1802e3a0c08f8016833300d40f0409f8bb23214236407780ee0664011846904a60a5c6a4809f04cf00b4020849b15d2210c7298d4308e216ac23d409f80660654079809f03c5094e0cc8469004601dc019825304b23504065861f04da099c14a819501e6027e762809e84cf066403b82591a82032c69a8fc90c3e1fe421e845f04ce12044a442679a6a01dc12c8fc91a82032c30f87f908be10f40cc802304e20e1c271881b0eca255a0cccd9d00ee00cc2438d410bea3ad42ea8d35033231f41868e0d026e06ec7e581948333350403b8253033217d41338eb48463187c1358295195106666ce80770066121c1188d410bea3ad41298259019634d47e4861f103a1fe40cc843d08be0f62243c0451c410f663b2861f0ffe191c3248dfd0ad209ac1c3852c846335042fa8eb50baa01dc69a8d49046200fc0dd83d91c62078e01981e287b335042fa8eb500ee00cc13082531b3a0f640ca81370bce0c321ecc077046235042fa8eb51a82032c13a8d4900c234d40dd803f052e01dc0198d9d0172210441a83d9061a04dc016849f1f510f6603b825304cf09842f342318066367470680471f7a34520ccc077006606640f1c19500d2342c079809c8333175403b8d351b3a06647318e0d008e058a0ccc5d51cc6140a097c387070a13f203bcd411f92) (ReplayFast.packedGroup 6 0x187424580a91fae160c11f81590f1a1e3c0cf423f8ece1da40cfcc5909f60ca4288849916d10566077823104da106421482950d161ad40ac8b611606287c15c83570536110c43b889c82b304241948c5d1aed054607780731a02013400d824d048e054430f8271043e05647eb90651e160e0c34e86b50ece1e34759832916f9056607780731a02054410f801b0c3e09c4136804d003e00742fb8249048a092c0dd8159033e12d42a5854d0b020e2411f83390ed23f3c158433995322a242018ad8833f006c077861f04e2007c00e85550aae122c1c4823f05621da454c832b19060c840cf42b189320144556423f8f1e35fc36286ed05e1087e29e8541096905660dd8287077212746e98cfb1521054607780731a0201342fb8249048a093412582470c3e09a4158868d03761ad43fa8a8715460fa4549407381de17dc1248245049a092c191823f00e60d2c19f83450d7a187c02085ef067205440ac82b10f2629d4279841e82b3092c123821f096a152c2a6857b02be00840ac421f8496091c2aa855700ea0566136827107120a1c1df83b301f6087a0a8c339008203bc039861f067e0d2c35e8345047e0c8c0d881c502b2054420f84b508d2155403a848b04da09c4013849904e6389401482870a5e0184041900b0161107e2f780ef0c3e17dc1248245049a092c12382b10d1a1e4c35a87e90fda29d427a8494867303bc039861f068a17dc1248245049a092c12380e701fe06dc19c8017092227ec158868d134a107c4eb81fd1311124603980e7048e092c07f8345036e03bc30f834b04920d4483d843b07bf11744cf43519c92160c784827086730d2c126824b091213d44d0815913cd040e57480b7033101ce19c81bb0496091c077861f020634a4138849d01ca03ec03984911346374c4d2410387be03bc30f833902060c8c2fb824d048e0da41b9835109a21eb43d084b50c411346077861f0bee0924122824d0496091c158868b096a15ec35a85751d5e1aec5ec84f7097612563b787ea892317dc1248245049a092c24843df8672040c07785f704920914126824b048e08c41ef8181092302a42c1858505610f7e07784950376093412383df09221a7435a843d15510f7e0dd803f06460d0417482e50bde13ec3f788ad116a20d4424886119b6324c0828eff07be066224ac1bb007e0c8c124824708be1174248834105d20b942f784fb0fde22d44308cdb1926041451580e5033112462fb8249048a093412583510f420ac425a854b068f15341c44339807e0c8c122824701de0ce41a381090bde13ec35e87ef14ea22b445a87931a3a2184171814f06d206c40d98433046211121efc24b048e127403080e501f63f4c634821e84d303bc30f85f704920914126824b048e0ac434686b519f907be2cf801683ab03bc30e8469092a12b4652410381de18742a785570a9217dc126824702061a3434986b519fa1e840dd80a90a2205ce27d8abe8207153c2ab8549007e0c8c2458499020613cc2888717068e0d040dd80a910d62af4542885d07fa332c5ec85b508fd040e24585570a9200345e684fb0dba0d1a077c1d5048e0934357810301a203bc34c84b702e6259c24c8bd1091612cc29e85470af612ac5f384f509ee17e41a58adb09d6386a0eac10301a21a6430885ed096e05cc0f780e10176031c24c84c9116e22e46ac8ec70e4a20d4468847b1abe18e40058001001212446c08081010619240c2827304d2075422b877d07be100c1fe8ff2892303442f6810303de038434c80ef096e126426488b71ab211dc27a84f31d8e18e46af8871018a05cc2c68515096615d45f58ab3059e101c357860715e107be0b980d1020603bc24884d10b1a145425985830aea2acc4f481ef17391456068858d020603bc2a485410916077c24c8bce82e7034408181730a2d13460688103096e17b426885150b1215d43f484b309161ab4403847b08ee412c00084f303821b8a356c103096e17b434c849919ba131402188b70382356470f86ac8a2b034408184b70bda03bc3fd84b30a9e122c038881509322f3c28a8477179a350c28588e919d2070438e8d5e8a2b13d428a873317a5205608180d1096e17b4403904b1501201e45687fd91423eb23fdc1030b06089a356c0d101de12645cc8bd7155a2f341f984f509ee1ccc57844d181a2040c077869913d613445f584bf17a2122c259853d0a9615ec2c0858309562f9c40a8813044a13d4399878f0335134608180ef0d3215d4259848b09a11246068810301de1a64248857509661504245859f1016134624c8bd0892303bc34c88270a2e116c22b8ced0d5a1344517845919da115c22d80d10bda03bc34c8611100e1fd440086af04aa18042fd84910cbe2fe447485151a8611da248c103096e03bc3cd8491096615ec6be871f1d2235041a687fb0b45124623484910ba6328435f82fb063a1da45a546ad8a2e040c077869917d61fd43578d4d17e217ec3b484991d222f3c2bd8c488a2f034407786990d5a162c5f544d181a2162c6768457020612dc2f680ef0d32146c28b84771a8623a46af8639080e1e6c26887330ffa201c3b48bf289a32ad45f484d10b06142c0e0482781a2040c25b80ef0b1a25944f480e91bfe2b6c0b68a2c9037066c7f6462f830e4092223c5810f7a106e2aa84b8820703bc081801281a3))) (q (q (ReplayFast.packedGroup 6 0xb441a884ad0d3a067c30f826d18de039424e8b1b059e26e21a8c2c1054102ee2c082c10d0e0b4433d826d00ea0d4425a80ba86a30b0433a82d103061a741a8819f093a2bfc4f980e500dd0d460c1848b09520d16160819e85a30b040cf82d104f50ce62aa861d0b4217d43464305895e127434e86c1174d0b4616882c50592060c18287530f1a15b424e869d174d0c160c1876705a20b141648304863f16843ad81f0860b1a745e142d1887a09ea163c43f087a066a160c0ef03050ae63888b7085631d4c3c580508537006c0af41cb8fa2072c0068bee83970edc69581ca852b005c2d4853d0b4d09a65ce800d175d096e6b680168483144c00b42318eee08c45e087cb177508c63e387c51771060e12d82570f3e326413f82310d460a84135826d00ea060c3ad82690492090422981e10d1a17d42d0874b0aee2eca120c269048209fc64c8231054209ac0cf86a30f3e06dc2c880fd05a20edc32886550b7e1a3478d8351134d09a6134827f193208c4150818304da01d43cf819f0d46129c6cc821f0d1909a613f8c9904620a8413581830eb609b403a86a30f3e194c29685bf0a7a12d4346418384fe326411882a104da01d40cf86a30306194c134865085073ae400b42698ada129a120c231033e03943cf42318f3e096c14c87990462090426c42498bc22092120c4b70f3d08fe24584b884631e7c11882410f3e08fc3dc875b01ca05c211fc24905860afc066823f0afa16145d9871104d209f65518ac10fc62b0a134c79f04b306ec6e8424984821e7c64c825b04b2095c12380e50505090611f87990f3e0a6413f8c9904820924135875b0f72160458e8cd51375092614c879904820b0415f82c30ab61d4c3dc85850b02275c21f843d044a0f0c4d283e513a1090612082c1057e0b0c27389e084832c944df82cf05962cac3f18b10847f1e643cf8299047e090412489bf059e1a6c595424985820b0c34d8a10847f005c13f8c990aee1ee411f85510ea609ac16186510caa40fc2f042418f3e0394070801704fe1e7c12d82591aba05c415f82c30482092425084890a6a018a124c6550786028a120c799087a1a6c5e2423f8eb60eea118c58108361ee20f0c5810969072e5c7800d1711067e30f824704ae09640e541338d3a117c12f835d0d6a2dd2039cc5d09c5012601a806901de187c2fa8fd700ee36740398e331942012437e81330b221634682407381de0f9c7e4807700d23f5c30f8073033e091c0e5c25b1e01067e21d8fc90bea11740f0894912a2003424285910f4215e2039c469093210ec12c845d1d8a252a024c0ef07ce01a47eb807708763f240248259008a014c02a845d01ce274a024c0ef0092013c15480728093007c1f380691fae01dc21d8fc91a82187c02586e504b6190422e8049017903d621d8d491f0e0a8407381a700a60f7a046c07301de072c16582c70462067c046843b01ea127456f8dd315b9067e12d825904ae067a118c1cb058e0b2c0a880ef04b6096412b80730c3e0a0c37a8275011a0fbc030804115ce02c20e5c15101de1a9c0e582d1046209cc21d823f07de09f430f86f500c2127402085ef145602c427a8841002e08a441a9020847f054407786a703960b4413e849d095a26e20e5c15100e6116c162825b04b2095c077861f05060904136849d04ea062c00d8021004626c40e5898e84630b4413e849d13aa374c4eb415181de10f40a88231059e0b24166861f135e0c7c4db42318d3a10f40a880ef0462187c4ed89bd058a0c7c4d9423184b6096412b807301de0b2c163808d033f09d430f828282a310f43b3869d01de05440cf861b049208fc35a86010bf6095412f845f12ae174c3ae8230849303bc3ab8753039e1ad412a8230839f15542a584b50d1d067e0cf85690f19067e0e780ef0ece1a7411f86b50cea067a11fc43d16522f0c22f846306ba08445be840115a5073e07781cf0bea1a7411f8159048a1ad475042458bea10f43b3825504be117c5e18957161e1804203861f04622aac7128ca0847f073c21e878d0ac615b412286b50c0e097c11f849908be2e943e38ba8848b03bc2fa8ea0839f1a743cb81cf02b21e342b6823f0d6a1264608423f82b215b421e825f08be12645d64159887a1d9c34e8bc902b2311a0e7c7670d3a168429e85810f1a30a435a819f887a1d9c12f845f17690546077819f0c3e05443cb81cf0ea61e3429e85a0839f10f434e89e102b228420a8c0ef033e05443c6856d043e12644f7419f887a1d9c34e8a0f13be056635a825f08bd05462fa854b0aaa1ea425a869280e703bc123824b049201cc680801b009a054407381b301fe05640d3899d13360cac192840307d2187c13889ab133e0dcc22f87a082b3091c125815101fe03bc0398d01009a06cc073803d003617dc1248245049a05643d7861f04d209c47eb90651d66087c1c186b51aee1da418e82fb0f1e271a0acc19f1fad054607780731a02006c0ac815120c9067e27d85ef039e0c120a8c15101de01cc680804d046e187c0cf42378b0612d42ab80a8833f03bc0398d01009a17dc1268247046d05660a880ef00e6340402685f7049a091c0ac819f0c3e08de349868d0b0a1ad405487a10aa613ec195851116d9067e134815982a203bc0398d01009a006c2fb8245046e0934123821f0b0612d42aa85570a9e) (ReplayFast.packedGroup 6 0x57c088c34f0229025604680950442089c1a180a988be066a04ac08d012e02547d1822306ba0d3c22f837281272b540dd8a43008204ec7ca80a91cda2e5c1c4819b14fe0884111809307623a240918b5881532b540dd80e515d228444218cbf10fa0812029c4b7004f091c3c980270d360a6415d4027848e0904013869d0c26014c2fa87a91a2e1a340548111171e05f4388814116de0fdc560417d92ea327c5d98c210fa2308c2b6878b0c8e0f242e98ca116a21c5416a8b6e828317d43098975193e2e3c38587110ba62dbc325864707c6308c5d7876506ca050410889fb01ca373473682f482231a7430987930b161f743eb84c30fc601040888181016a210c4228e531a8623e444b8411009e0ddc35f87371efa163a027c323009e0c941fa8d14809f013c23d86bb05aa16ac36b4111836206ec2818dd10e221c544bc8bdf13fe016c67240a98482091c01380530bea345c34e86130f5a1ea43c980a902fe06c4088858b0fba1f5c10985031ba21c445d9823b185904460bf81b700a609041238793004e1a7430985f50f5a345c05487a912ea327c088817d175e2ecc1f5871116dd05f611d8c230eca05f211dc56d0f160eda0bfc3690482091c01380530bea345c3c9818112ea05fa0c0c4c30fc6365c05a417f8482009c34e861300a617d41238d170f261eb40548c9f02221ea456081811c4a075c0be83b70c8e3d5c5d9417d8d76308c3ec87d104ce2ebc76c83b1006a3a22088c69d1942350470686472132044461187d90eca0ec45d741118b22162c3eb84c30fc608ec7ca40a986d206ec2c98937193e2b0405487d71942191c56240a9864a042435d905b0825014e01382470482014c054817d0b4215643a9811103ae05fc3eb84c30fc608ee5008211176905fe61187d90fa22ebc610821106ca33043a7853682231a74309811102fa16843a987590d3a184c3c980410bde05fc279847f199624246b385e104761f743eb84c3185a28045c08be0847725d45c785d307f61a0c58e417f80821a743c9808d02e61b240b8417d8d3a184c3c9808d0b0a15f4020811102e62e3c1fd83e51ba22c745d7823906ba117c64a834f04de045414d41738bde1a7430987dd1ba237a41918ccb12121c0435b86b90d7a178408a833f02be0bcc00f80470ba617c4659411180822b0426180f9811e35146f440a9837602a42c2857d02e502a60dd85a10ab21d4c0548ac50fae2b02029c027048e1e4c120875b0b4216142be805303760cac0468ac104fa2a4c3eb835d08be0edc562405386d2125c0468055158230640db8dd10646014c6478111116a0384056889904420b1c205405381ca014c4fd40558bde01041b4869d0fba1f8c6e88de9064622d466588991212102c38082970b5e354c6ae4027848e09040468c1f0b22009c07c80550eb616842a685850afa058460d817d01ca27f4029c0fb04960974029834f05d235aa0beca3b02fa0e240cd8ec304462c7c1ae886282fb0234174832f05ca06645a9812314f20b1c0cd845f176103e60dd84fb1586306c2c287910b4101565c885ef008216443c9808d00aa2b0c2c285a10eb21d4c61487db0fa62ec46138211149627f40728e6d1d8637a408a858f113222d202acb91011a0fec1f283f7163e2ec45b8867d06ba08e41a7845f022a3f7432686b9114a1c4c57440278482307c2c58247011a17d468b8b1f0cfa009c281817d01f22e4402a8e6d1ba2039438889fd1c721faa07cc08d0482307c2c585f51a2e2c7c123867d004e16440be850302fe374413380f882ff307c04683370e222ecc613845f076e1f4c614417d8a0617d44bb8113194238343af811520da178c2ee874302c608ec023826281f328ec2fa8d17163e19f43d48977011a38940cd828714f205f407c82290a4e38cc1d8812316a505f62fa8977042203cc5d987430e821c2c39b8eb11d6a41b42f14055983e16445c8804f1cda03944fe821117622ecc1f182b8809f3504706811505e9009e12385f51a2e2c7c33e87ad12ee02340dd8ac3015215142ab818102fe05f45c8804f004e129c7368037006232846a082f5055e0cc2027c23b009e01545ee42478482091c12d8c1f1856162c3cb87c30f8e17d46148c2704ee36ac2b687370c361e1a12dc08d0d3a09dc2fa85f10f2e30943ee87d70fc630bc6188bb706ca1d2c22f87808483005c12d8241030715cc0c182478f321a6c6154183830617d469f41838f2e13d460e40bb8f861f6c5d0408d8582067c0c1869d01760b0404682a30c3e31bc1368f9305920b1421e87670d1e0c145e1408d81ca060c24e80bb05820a8430f808d04f609ac1b982470bea1a2c16682cf05ce0d144dc83f113a90d16256818285cf0b0405d861f054203940c1808d04f609ac1b982470bea1a2c16782cd1f2601d4173849d13c227dc21f85611435091e0c1869d0176095c1238797069e0c9c4e782cf16fd0b9e020802b00c203940c1869d01760b04150861f011a09ec1358373020e0b9c6d180b10166114c1f7840713c20b3c5e242e785820a8430f827b04d60dcc11582e685a3302c3e58c1481770d5c1a280bb03061a7424e82d1059e2ffa168c351052e0b44160861f01760d5c0c1826d18de0d14072849d13dd0d5e1a28351052e0b4416081830ace12ac30e848f04d90ce62a4833886a30b040cf81830582)) (q (ReplayFast.packedGroup 6 0x1ad43cb806b0d7217bc3948c9d09ea12dc33a80170cf21a543a5836506be14dc80780ad122e2c945bd83e90fcd02b6013879700d61ae439484b70cea403c47d85db01761b52051c72915ae1d2c1af8dd08137010435c85ef0f2e1ca464e84f30362374419188a51212332c6f4406b896e19e433586750ce21a5402885e1013601ac6478b191ab202b445b8d5d0936132204dc0510bde01042c184b508d235fc19386bd14ea13cc27a80170dc21faa035c051096e19d455b4055804e12dc33a8671008206ec11b80550f2e17bc27d832b127629d435b86b91935015611b81bb004e12dc33c808d00aa176c7e58d5c80ab19ac3388051126a013a029c797009f1afc40e85d30c021ad2013c06b004e013c02a8bd10932126c51e404f804e01ac02a8bd1009e01ac02a84b717b9013e035805517ba013c3b28bf30ad202543c5404f80a6013c2c8809b0936066a04dc0270932126c30982930ca6026c51a406b814601ac02a802709322ffa051c06b01de0154029804f0b16009c0288763043e02543c38c0f097e12740518c470d0e05447618b2881471f1c29b8c4280d7326402a802710de003403540958a96155425a406b80a6013c25f805513fa023402d80fb004e01ac1498c5b090901ae02a808d087a2ec4713845e80ab014c0278027097a1f5c02a8bd5001a300a02ac02700a6013c25e87e300aa2e640068ba280ab1a740138053009e12f43e587dd0fae1f8c02a806b0ee61a6c48a8613098616441e6844f0ca617741ec8211012a1d2c0518bd7155a179438882588147009c029804f097a130c34e83d90bba2bba04acbd3001a3002035c08d00d6117c1b282d118262f4c1588c0080d72eac5cc8bad05622e8a02ac69b0d3a184c029804f0fae1f7425e858b004e01543f187d70fba1f2c25e808d0ad215946098a4b182d01563c28c1317aa193c6c584e080a7005c57680170aee15d40c1404f811a009c029809500aa01a414380a3009e02846e480ff0335013e035869d009d01ae01a80691932262c0b8844d1f1617541b4806b1c09028e046825d006202846e480f3058e11945d7409581ca27ec07d805b17b501560298027011a10f402a809501f6097422f8bae812b014c01380950d3a1a6c12d898b1a1605c42f086550eb61bea04ac053183d01564fd80e501461a7460f4053804e014c34e8055012a0444051c98b1a1605c42f0865501461d5c2b8878a8223025402a80530d3a009c14989310caa028c21f80e7079e276204ac05500a61a6c34e800d012a2fc43438d5c812b02343e687c50f822e745f68bef06ca119422f8211076e2acc1ff8b8880ab009c04680e5093627c407d805b179d014e0068bea809f12646044027804e122c0f08055009e014c0138283092e30ec3cb85f51d420a5c04a80e500c2132c45b883f0665025602a80270506013c2458797012a2dd4029867f0222099458081331c1a12d42a5854d0b060e2456481b703720fcc0cd8bb914fa0ec41db8b57187208b42ae818f10ca21cc7e78278826706ec56485830b25044604681710c9a10f40998bb8812b10147c28ac880ab013c029802700aa073c3438797050602341548daf0b0615ec5678c33036e06ec6e8809501ca283407d8cbf04ba04446b541cf8d3a013c6ae809380821b2202ac0530d3a184c02780270506122c2fa84b50b02160c2bd80550282024c0c0c00d12c905066a085ce8127009c141804f0d3a014c30985f5043e122c25a854b0b02160c40e80930af615340a08323080a0fdc1f58d3d172a2efc2e1838902ff0edc31841418d3a014c40e86bb004e0a0c02786130bea087c24584b50a9616042c18093036e015434582970af605046f8872704ce3b640be4141804e122c25a8581009e0a0c0a0817f0f821f445bd870d187d05fe5bc8c410e1a1f1461e4141804e0a0c027869d00a6184c2fa821f091612d42a585810b062074049878b02fe2dec3868c3f0fbe2efc0a083b702e105fe3e687c507fe05cc3868bbb076e2e4a0b9cb5b076e2d72049cacf0f9a1f143e08aa715962b34323878b076e174c54d870d07f22a5202ac1bb12722b3c3e287c115962b3432385d319421c341928a94809f009c24581e10b22014c01382830916023402782970c3e1a2c2f485f70bea1e5c10f84b50b0615ec02a8ad503760fbc6e88bc5012a0d74255845f069e29aa02ac7970082023434e84c308f622d4424808f037601540b9404f80a6009c04987cb0fba1f5c027817f001a2c64342869d0c261f8c26187d70f9601042c8848b011a25b45fd89ed1742191c10885d3156e1d540dd823b1d7e05ca0bfc05117f61b9c5fc404f80a6024c34e86130fba1f2c2c58591004e17d40bf804f00a21cdc5fc417f836206ec0bf404f8fc6130c3eb87dd0f9601040c080b506d2210c4228e531a8623e444b804f0821024e2c580530126073c59587970f861f1c2fa8b29164e1a2c2b688d70e6d024e013848b1f0a024c3e387c30f9e1e5c02980270d0a19fc2c58591011a05fc0dd8aa915a62b443a1845f076e0f241e68a9d07f22a5c11c870d069a0bcc010826e82ff140c6e88f9502760c8c35d814102fa0dec783417d806a065476d82f71b71050610f8c608127014c01386850b161644141848b011a12d42a5854d0b0615ec56a81bb1ba208e4049809501ca284407d8cbf04ba) (q (ReplayFast.packedGroup 6 0x2343cc85a50d66004c12f8465177e16047ac40558b22014c00b808d0136028c232836106ba05f434d8053002e164404d808d014611941b0835d02b228e402a8b6e82b3014c00b859101360234051846506c20d740be802702c205620beca3f00aa2dd20b0c1b501c2031450c80551529056604680a308ca0d741b0809b0b22014c00b8159131a01544e6415980a6005c2c8809b011a028c232836106ca0d740998463004e03a40e54133948201545bb409b811a026c053c465014710fc02980170b2209a204dc0a300a6097c12e8591087e005c5dc809b02660d8c1188bbb177e1f440b08bbd0ea616840534133802e2d741b387430f2e0c9c5df80f9a13205840ee409b887e014c00b859117721a6c128825f04ba026c013808d189a0d7c19b906704622eec3948b85177e1f443ad8bbd0b420d1c3c040a38b2210fc0298017004e0234231836506ba028c5ba8b770d361f44833817316f1028e04d8361011a118c1ae80a306ca014c12f825d002e0c9c053c50301f1028e08a909919ae17342e1817e8137164421f8053002e023434e8bb908ca097412f848517d501560b487be80a7026c39780530f2e17bc35c890e80a70234029809b00aa12042fa872f0b160544013801317da028c5f5869d0c26029c3a886030ba61c2c3868bf10d162d9c06984051565029e1af836516ce2e741f683e917e21a1c58b40a38e5e2fb430386750cf21d445f88b1706be100c5b340558e5e162c34d805517da40745f540558d361cbc2c580550b4a30da04dc58b00a60544046809b014604cc40e869b0d66029a0a8c48112c904ce34e86b5014f2fac0288c1e8147162c2f784f50e5a147423b409b80a6162c01385df01361cd4303860b0f2e13d45f5801312ca2fc45f2869b0b02135c053409b8b16026c3968c2100a22fb204dc5df0b161afc2f984810026259430685d30c4619aa029c02700a501563058faa80a73144027c4810025009e0208055009e014c0138017052a1cbc04d848117bd026e3a8825d06c612245148b47017a0bf409182ff1cba066c539402780a6013c02a80270b161cbc6108fab17b5009e04d80a3011a009c02986b50d66184c02780410bb61214713805b0266078c1fa802f02ca227c6b0806d1ab217a42da85ef10be043437c413380aa023421f80e708ca275a06ec1b1036e31fa04dc08d004e014c35a804f0082176c7e58e630222026c72d40a3811a009c02986b50d66184c0278055008202f405185f5026603744b0816517b632843e1863b17c104ce020811183e6397206ecbe30cee3572051c055017a013c035c0410bde018e2ed8a3280a701540138609017a181c12f804f011a2f7c397801717b61f4c3f08be11736117c1e783c91bf629ca027c055004e0234035804f01de1ad406e8609162a19dc336896100a62f8a027c06b00aa009c046804f0d661694031824d04be10f422f82b71619013e2f0806b00aa0104013869f0c26037402787930cee250c40e8d7f0ba617bc19386bd015a1d6453a80a3160d013e013805500d6037404686930222013c4bd89610902005c39b89750f8e25e2088c05500821e5c2f7897b1afe0c9c35e8b7314ea08e427984f5069e005c12e874701f312143f540dd8bea19cc3378797164101ae02a8027011a0a5c14c806b0d6a357406e80fb00b603e42fa866f0f2e2f8a07cc05501ba0a5c046802700d61ad46ae80fb00b602f412e824b0532187c34980f90ba2008c03a40f98bc2187c40e8d7f1d6a0d3c05681070eb208640b085a081bb0a5c046802700d61ad46ae80e50bc20a6430f80550082248440e87970bde280c3378d7f1d6a0c9c35e80ad0eb229d44e880a38b4213ec2a6858507123c5400d81cc80d70a6430f8055004e023413085f10c0201ac07280fb1242013c6bf83271df6272a035c0270c12097c14c8055011a3b0c21e845f17350156013808d096e087c04a805504be182434f806b01463b0c21e87670f1a3e82051c4b7004e015434f80a30932098433586750ce202340728dd301f627dc48e8052814701ac25b802700aa1a7c13086790cea025410f8695011a1d8c3c380a31d8605643cb82448147039424e8dd301f627d2035c4b7004e015434f86070cf219d404a821f00d61d8c3c38b2d165e1cbc3e38017164501ae25b802700aa182433c8675011a01ac3cb8b1880d719e433586710145015601384b70cf219c404686b500d6015402886bf201a01d2051c941009d01d66ae8c9b01ba126c4ae405580d6023401386b500aa02ec25b86790cd6025402080a3036206dc6ae807504e23c541c48e5d00ed01d600d802100ea12d4283815e817715346fa40a3811a009c35a84b70cf219ac02086950146162c6ae80e5011e353c26640a380d6023401386b500aa12dc33c866b0cea19c404a85030282028c1918dd10b0612d424982711c4a3c52051c4b70cd619e433886750a06050402080a30b063574072808f108621f47098d03100a006c78a40ad86d20dac79f40a3896e19c433a866b096a028c393855708d2140c0a080ad0ba61c346e881d70d76176c76c8fcb02f902b624984b70cf219ac31f826c8147140c00b800d0fd501ae04680270d6a015425b866b0cea01043cb85ef00d61ca435c8c9d09e613d400b809b0146160c25a848b015a305461f84bf01f102b60208027011a) (ReplayFast.packedGroup 6 0x65417f819d0eca10f405380a3019e0c9409d8b43177a255c190825504661acc35a8fee815300743b2843d004e01540ac8d8100a6005c0548229033a179c09dc7890f161d5c0b840cf8eca2d745af8b610f8e1e2c3a98b628153014c05187430152007402a8017004e0d84106813b1f9221b417d84e1019d04ee00e876500a6005c17f813b166e15a4067413b803a0bfc3b2843d004e01540ac8d81014e028c1928cfb1a820bbc293836904e604ec1d340a9803a009c02a81591b02029c02980a3002e02a4113822118fe1d0c1a18439089e0d840c2819d0eca0bfc06783251a820bbc1b483a90277222472983f4819f1d9459a8b31166e1f1c3c5875316710076013805502b2360405380a300a6005c04686bf02fa1a7406780a9044e31fc0e5825f0686113c1b0801d19061ad459982f905e1033e0ac818f0146014c39b802700aa360403280a7002e04ec02880d3019e1fac0a281cc8277014c01380130a5202340be802700263bbc02a81bf00a6028c0ac818f030617d439b8f7302763b046a4833882fb009c0298055014605640c781830e6e019400b8613029a05f40e581bf021a1fac7b9805103d23b020e5c0a302b2063c2fa80530e6e1afc01380551b02019400b80a91b4203541a186871c0105f60518159031e05342fa80530e6e1afc01380551b0201940538017116a21840e6829703961e4c700813b02fa0d0c054417d81a605f20e6c1830bea1cdc35f8043002e035406c81b1037e014425787eb09e6138c76081050f5229820e5c8b5113205640c780a306ee014c39b86bf004e072c387843d20ce103c7c481b1060602a20e5c8b5113222b468e80a300a61cdc35f80a7004e0c94833855f08160bdc21e8132831f029c07787990d3639f43328d3114d905660ac818f00a6029c271802b104623220c7c0a302b2029c02a8053004e060c0c7802d0396184c6a4882909c623246d98460839717847f7846903e20e1c1c28ec0831f009c24e818f0bb2322483a8e5311ba080a0c7c0a7004e04241929067031e0b8c0e4c87f03733774644418f80de127434e85af0b7218cc0bfc8dd1ca632220acc0a7004e05640bf86f711b21c940c78109064a1aec100418f804e41d401386f711c6223c03780a300aa419c65782ff00ed05fe0ac80a701460154013817f03e241d403b836900de11220bfc02702fe21a20c1c0170f5a0724258858682ff029c013806f0fa9056602980a70086044402980a714da033645688a10b61029e051805500a6009c28185a3014e07046e883231bce1ffa053c503038233a40af8021002e1cdc3f58051105a36841898d488147015401380a7014633a40e08dd102ba13cc08a832702b1028e05385ef01461e5c02a8027008613ec195806707a222b445a8ccb11422184484853118fa04140a781b1015200ac46440a980aa014c00b8027011a360411380a90441029e2f780a30f2e015402980270646313c053804309f6019c1e88353115a22d466582391142234c43089090e1216bc63c80651b02170406a81050d01029e2f7805500a6009c053817f019a01440868ccd0a61033602980a70a020c8c279815902fe0334013831f03060c8c05384f30f2e014c00b8bf5021a2fc43ee87028307014c0538501064613cc0ac817f019a009c02a81c10f2e19c433a866b0cf2060c0468b19156e2f5c4b683fb09aa2e3417585d283070c8c05384f302b205fc0298501019a19e433a802700aa070405185ef0f2e023424c8b19021a2adc1fd83ef19962e345d0890905d6117c2988f6b0e1d03363cb808d01de1a6c06684b308d2185c0068bf50d66181c2ee85fb1afe1ca45fc417f804e014c0bec529002505ce1118227030a39d20acc5ef0f2e1af438489031a3a2424475802714ea002c837906706d603bc73c40a7804e01540e080a3189e0c8c2d1815f11ca041c010834f0d7a08e441680a712063474837859501de419a053c5ef0f2e01540298017004e14c438080511c99028e02a8797004e17bc053817319d207040ac8dd102ba028c279811502161b64188844f06cd0566013805502e60704053808d04be056435a869d00a6005c1ae83431b021274256866682e705643cb805500a6019c1e888ad1142234c7c18c890b8105663cb805500a6009c2f78159064605cc27d83d1115a332c45089090a621c242d78e5909c505ce0ac835d0646029c2f7805500a61e5c00b802703820cbc1a182231b0205cc29889031a3a384c10b8d8e82e7005c271817309e6389c3f5417380561af42f787091212377446441598bde01543cb80270146056467480f882b317bc27d832b00ce0f4463e88ad19962284484802f02471c242d7847281f307046e8815d09e6008408a884d0215028e2f78055004e028a053c5ef00aa014c013874706be028e29889091206332c68e83d107aa026e6748fe080ab029c051835d06ca023423183610136015412f86b50b2210fc0298017004e03e4099817d079e0edc0ac8d4120ce05cc5328a21167e048c436417d9c4e2fb45a486d317dd058607481011416270c3698a0882b317d470086751c4e004a099c5e10d7e3bd207cc0a701460d741b2808d08c60d8402a825f0d6a1644029801701f21ca43c085e1148e389c1938b6681f31e5c5bb8133187e0c9c07c40a7811a029a04dc0550b2210fc0298017004e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c20c0c299030203bc6ae806101ca13d476441818f360a6408a8dd10a02060479684b7164106063cd8b09024f0bd436687bc81e736d403d80f30f060644093412982de04a2079c07b022a0604079802f03da1adc36284f503f20cec7568db083f303cc2e685c30d8a325400c8c910bb63a4c32b85eb1e66125c80241ed830201ec01780f3022a0c5400c8c9903f2125c0fd81ed0d42325474982490baa1ae423a8ddd11f61b6c17b8e6083f713d40c041f9830204540fc84f503d907e618a8019030201ec276877083db17ac48f418180f604540c0812710be0104017806c83031e0449285e10032055636283070e8a1bc20a8cc910d422032093cf9101de41d2081c01701c203a422b8a8081e71c9c39586c50e1d028613a818b1959027e2f78d9a80f701ec04f80a1023d027e04f85ed01de01ec191833b1c1a006427a879b08ee03cc4568ccb1a8617843ba88a1121223a416c8cff18f1028604f80a119d201ec08a8c7d0136391c08184f309ea059c44d842a8207027c2f68477115a228403d81150142026c2c68c7d013e33a42ed8c7b03f22b6c259857502a1027e0508115013e338a079c3231c1a17bc7f18476813f01ec00c809f0142120405e84b1020631f470685ef08ee22b445080f315b611ac284896281e7120405e8c8909ca03ca081c0a120ea028403d8481017a12c400c809f0c3e31bc6a4826d02062b6c685846b12c6142402441038bb600b46f985b30bde18f43fc40a180f6120405e84b70082028464784791a6a006404f40a1915a22d445088491b2a040c63d9043078e35ec0348d0b1232000c24b833301c20282081c8ad1142365445a884900f6120405e821f096e010408a86c5061a3d440818019123203ce6308770813f13cc27a85f50f42050203dc181024e01ec05e84b7013e344a06ec01701ce3b5204fc12700f602f405d8181006a138c773811501ba160c0eb8af5096a0654051848b1b9209cc6858499013d03760798127008201ec05e84b7030207f400b8dd10a02043425a88ad116a187424588d3109203745598aad093207b206ec4e31ba2140c35c811502ba01340238019006a3b9c00b81b701ba06540cc9055059614ac77583011a5e1da4352823681e7049c03d80bd096e060401a84e31dce07f400b811506760cfc7068019191e1ae445688d302aa07ec0db80dd032a066482a80f305963bac1808769045908de2ee860c83f7045403d80bd024e06047068c8f116a21240aa88ad11a6228427186b9008212dc77381fd002e24d4559861f1c66056c3f5872708da1b3c0f6c4bf011d05560aa858303ab12d42348e32830307f4040812780f6032c24d81fd017a31e444f8d59021a168c47284e101d2031463089e2819702f400b8adb030224a406581c11b0231fa065c1ed03f624d4062891a80f7049c03d81fd0103354c4c385ef1cb501ee0938529022a185467485a311ca01ec39881d303fa03a424d802d0bde31e47b088a91a8e20f40658137030a02040048b3b20e9032e00c800d002a00cc24286050c12032c36684db03aa0a220fec5db09c5049e00685291dce049c30a85a315b640cc21d894c824f138c2ed80350a52049c0ca853703fa1d7c35c8c8f115a2284469846d0b823bac24b84990ec21a841d641fd808200d400b80ef1bc624642f688b51f6e358442481b100063b54059412781ce003400b8839024e241c4fd4127808220e407384e30bb63b9c00685290b2208dc0938047090a03fc304898913fa07f425e89d7167640cc31341278082045461a815f191e17bc0d888b51ac221240934237806a003408a8749090a011c02d89211a5908d613a905c84630104515422d8e924142114c6cd1efd00e62f18285007108661d283ab05ee1d8437842138bde13d47f4847c841b20648044129830e04a20cdc5d70056066a102c061002107de19284f717b10046020801083e71afc39b8f7c83d3322444f85d915f107861da83cb04dd03de07180f713b9077601581071b49073e08386c2839b229c17141cb847a0ada0dfc5e3007300e411a41598b6a16e444688ef02b23f9c334419d853221d20cdc49f08e9063e64c909a830711a430e85d282fb33a42fc834b054e090a0acc18d0a49051613a89528277380469e872709e6148a067ce0d00a502a61928bd8814f0424039408b806a355404540a385ee0bfc0cc408d8d8a0c0c197909880ab005c3f540539a824262013cfb5017100761b4906701de05c200cc08d003a00643b2843d004e01540ac8d8100ca014c1b5821705f621fc3928ddd110a0f1c0fb8cae811b0064054801d004e01540ac8d81014e014c0518017011a1a2422f8229030a065408282ff006f00bc1fa88a9105e04b200cc0a9003a009c02a81591b02014c0518017011a066c114844f019e0d04773813b00320f1c01b80311ca637ac13188dd09de17747f7413b82b201540138d810731033e02a802702b236040678035073102a6013805502b2360405380a300a6005c054819b045204ec19280a302b2009c02a8d810152066c0298017045204ec00e83991bce00d209dcd4102760ec41d9852705e104ee17a82ef078a149a067c01d0132029a054c01d004e01540ac8d8100a6005c046843d0eca02a422f8229033a033c09d8f7b173d033e00e805502b2009c6c08053002e0234054845f0452) (ReplayFast.packedGroup 6 0x3834029816709e637cc2ec87bb0e6632cc2ef85f31f6502362f684f50f3614e46f98d430b5a23a43344087809e003401b80f700f603cc0b7843b144613b4046845c806301340368ce9006203ac02e404f809a013c01b406d80da1b1403d80f3031a03e40268ce9022a126c237889f11523a8c41e80d105ee0e8c06782f106460cec0898087010a0e6c02f80e10382368406a80511a9209943cd81bd15f9044e139806f04ea0e4c6378c990e71034601b807b01f2126c23788a9105e20f403680f3031a013467481151f8a04b4094800b001e07040ae80870646383413a821280db01ec079818d006e03e40268ce9022a0bfc63d849b113e22a4480883d105e05ec094800f0382021c0ae88e500de0c8c70684f30bd633ca01bc0d101f201342ed80370ffe196c42a403780f6034407980f905fe062401b800b001e01b207cc02f00f50346026811519c6034408985ef0d8a0134079807b0032419c3a280f91a36057c0098193034610ec2ec8f831ec222a4032888f1a92086431585df0909068e026907883270134079820900f5057e06880f900321d1408985ef00f60144091c0170fd613cc01785d91be503e600c874501a2044c2f7808d002e013467480f30bc2233c30987750d421dc46758793102e159c1f0845d024603e4294833f002641440af8c610da1057e00b87450eea071465983e109fd048e02681c111c9034609180d1115a22841fa807a8247013408a8ce301a2332c48488ad114217b40268ce900f60454017815f03821ffc32d815d0f360c8c091415f80f600bc04686c501a2350c47488ad110e22842f6804d01e604540c4843b02be140c294879b0026064c30885d90cbe11d4314862d1221064e00c87450bc21dd40e282d905ee06920afc0f3087601ec01788b5113222b4450804d19d204540b18c3502be0c8c3cd81b1082211cc0eb82970bb20b946378ffe81a3013406887ff0cb6068a068c1ed01ee00642f680f300f606240c981d3011a1d14028802f03f221446ee81a51ce6006406881fb8bc21dd464c8ef6834b00bc0c481a50e42126c21d847514b629a437785d908ba0b34162865483a717b403d87bb032600342ed81ed01ee17b40268ce9022a1e6c35c81d303f61c9c36d88f5120240ac37f41fb801a01ec01780f30312425c0fcc01703f1074e2ed807b005e03cc0c480170646074c393909703f304b400590610fd5074e35c9012832703cc03d818903da17b40c9802f07ea22a4417812d001611ea0c9c04d002603dc0eb80f70d8a03cc21d807b031207b40268ce9022a0344294802f02c630d4398815f05ca1e6c0d881d3032607e444a884f0f6a04b20fcc58f052e31bc13841d78032075a0f6c0f7003203cc03d82f705fe075e3a280d1038b17846de41bd8b023cb207bcf5f009b013407b8a66835b06c40e180e70161060682b88ac828b005c11140f7828a06b43098181009a0cec079807b06fa344c15682ed04d60a1413f8e0f064210bc216825d06c633f40e18729088203da0d6c145009a03cc03d837d09e23264015818d00c201040728de3115a22d441a884900fe3b440594191852e09aa0c0c04d1a823d420a2c1910d3a03bc02680f300f606042eb8d13031a039424e8235107605120c8c0ef009a0cec079807b19fa06041be861f055a3d0c1768e0f04d506060268a6682830184072849b1fa10136026801900f605040c0802f191e22b44508f830307184c35087751ce6369a0c0c14100d601ea0bcc5ef02eb010423e4141809a0064079807b1a82383402985f50f420bdc6bb8e0102821c9c39f8507064208cc0c18175096a3ec20bac7690bae1b7c84488fa809b0a6413380ef19320134020801900f6049e68580ef0bda00bc7e087bb115a1dd42f088a11ce6195a026c07b02ea0134191879b053203cc093843b036e104444b88451d4d049e03d80f3031a1e6c093819102f203944cc4179832205e4093804d067e1e6c079807b030206b42ab81bd044e14d40728fae83030a6400c859b0ae2204c0c081a985860ada0c8c12700f603cc0c68191035206b429e85430f7906a62a685590f7906460728447132d05e6093807b01e60634026833f0532006422d82b702f203944c8417980321e6c026833f08b60adc079807b0ad606b40ce860f02f1060607289be824f01ec079818d0056013419f811501c23e640c08211024d0606026833f1f32038403d80f3031a00ac14c8115024e1e6c0e2820b14ae294c3de8f2d0ea629441c78a54824f01842f58299008202cc42188411092350c41a88f108fe01fc0128cbd1ad501362f58299022a0604030804d0082058c0ae84f30362334423f404d832201ec0798181031a049c00c8115009a0adc7548f99057e0b0c0d481d703da166c2b8881283db06b484a8385180d075e3cd84b714f506a60c6843b01c606944c9419180f603cc0c0818d024e045411487bd0a7a15342c285770b0215f40d68167009a0adc7cc82bf132e038c112418180f605d60ba85eb005e176c75d417581de00642f0877505b22b84474412781e601ec08a818102ea071409381a9031a0642093cf2d024d06a60c0807b01e605d40de879b0532295c2b580f300f606b40c8c0ef1ab905d63cd8299031206442a6855902ea1ef452b41918312075c29e85850352295a0c0c11503020da417a85cd1fbe)) (q (ReplayFast.packedGroup 6 0x1e9419287a31a82045c3d082990376005c3c98de3116a350c42488e90e46199425b84c3158104f66658de2826b1e8444a81319a86378a096c01709762032094cd55006a3722093c017088a363c111411b85fa0cf410d40f9802e1d843b187a5204d03ce45a884918aa3742068cd55061d01760148031000e006402e8d95113e35641e88d95113e35640188043021a11ec2f68eae80bb001c0148d95113e3564571803080530174003801901e603e4003811d005203442798323000e049c43f811a824f03e484480068053049c07c801900ba00a419288cd1aa22b8a093c05d0a06010c07c84f308f2001c08ec11d115903e627180f909020344009857b09ba142a07cc0d109e6006402e800700520c8c07c8c89113e3564392811b88ee11e407785b50016080207cc00715b6120471640d180ba001c00c804101a222b445a88a110c203e427990530a06141c014815302b6046c08e80bd1912075208ec8a11f05046e02e804101a222d443080f909e6414c08ac4810a0503e6003805d003203ce0778eae81a302b406840d78056018441040d18032017475780cf89e641aa057c8190f05017600385d9015e17bc6a9805d015a001c30f83270d7a423478340af800e01740568107211d02b60778006812f332c1e8405d80ba02b4271405d864e1af411580070c221e6c2f5805d012d02b62f783270d7a006406780ad06d239b4833836b00c20a2c0db80e309ea05e402088b51996212448480af07fa1c22067c3270d7a0bdc18b836b05ba03cc43f40ad89ea001c19380ad115a11da056c5d911423474690847280bb24242ec85bc800f0344484805d01f202b4003879b0bd61af419380978e1213d42714007815a025c07c80d700ba034443f80190eea178435f86f105ee17b4067832305b60b74003800b0b5e3582067c0ad0032138c2f0886701f2034443f80d70eea1afc37882f71dd204d402e8029149a374401e8ce903620a647db40ad812e03e406b80d110fe00643ba85e1020e41bc35f86f1005e0bdc16d82e1064a16bc067889f08e5025e07c805d0bc200641b4836b0c32025c64c8289031e395c05686ab01ca008c0e582b7193e092c11c879b064e03ec4e58447139d03e606b80d110a2006401881c505ee0c3408280f902d614ea07cc115064603e4018801901ae071418681050d8a0bdc387805d01a2225c4288017005e334c0958185031a062409e8e7d0c32046c3c987a3081e10e48428223022e360208dc031022a006406b81c5061a034442882f70d8a00bc3878cd3031a03e4021832300ba38042e38126822b00c400c80d7038a0c343ba86c505ee1c3c02e80d1112e21448408017005e334c0c2818d031239f430c81130812104c21c841c822706c40dd8d81044103e6018801901ae0714186810505ee034442e88510656044c08a816b01f10456018832b00ba1e6c00c80d7038a0c3436282f70e1e034444b8851002e00bc6698185031a062473e861908263ff4205411380620cac02e879b0032035c0e2830d020a1b1417b870f01a2225c428802f19a604ac0c6813f1cfa0e3206bc05d01a2242400c87270e8a1ccc3cd85eb01ae427401840d78d7a36fa02ec0190eea178467580d110fe035c44f8d59022600c402e85ef012e41bc067800b1916138a04bc36b192901763b886130eea178467586bf0e663ec40a687a11d5e1fe404386f100a2233c08e82bd06960cdc11790511e3604d4131809700b9044e06b889f1ab200641e886bf0e663ec42fa87a11d5e35f426988cf0a16005a06bc0190eea17846758e1d0032060a068c01901ae3774271802f01a103b607280828123041c64a8d0b05f202440c680ec81f3392c0a540f789ea14e206bc0f719962b8c06b40f78bde03ce27a885a81af00643ba85e100621afc39986f101ae3ec467585f50f42021c35086130ee21fe4028822f1dba35f4407848d06960cdc15e83c5096a3c8413180c718bd035e6658ddd00323f0400080d188de125c24d81fa819f00643ba85e10062041c6ac8ec70e4a41bc35f87330de20bdc17082db0b5e033c00c86bf0e660c8c04387750bc21bc417b8031020e140c71e802f0e3e171c3d1879d08e622a4417812d1ba2378c39881c11d82061c0c484a10899033e00c86bf0e660c8c04385b50b721dd42f086f1006200a438f8ded0f26171c0678853026219a434a8e7d07d2056414440cf85ee1784018810700323f04098866900021a5473e812d031a0a22046c02b170d01ee0c3807e805313cc014802d0d7e1ccc04385ed093601b66f0846e809b23b423f40298d7e1ccc0438029009a1414283823f090203bc05e84a309d1013e07784a080531afc39980870a0a13cc674804f005201b408585cb1c0238cc23485671eb63fda036c5ed09e600bc03640298bda00a4036cde11ce5014e06b812c809f1afc3998087009b03bc0fd4037896e02f2018c07b01e6013407c803700da03dc00c8031049e095c0278d411c1a014c1908733010e17b404685bf0b8e033c2798df30bb21dd4355828d0ca1033e026803101f200dc027811a811b006439980870bda380470d879309e611dc6f98d430b5a17644748f22810f17d43d08e00809f17bc27a8df30bb21e7a018c04d00da021c6c08ce900ca070406a8297009e0034018803701ee006403d80f9022a352415385ed011a) (q (ReplayFast.packedGroup 6 0x64104408f8e4e00dc047803101ea05c408a85f5017200643508cc7012a02ec10f838902a232441058457101d04566ae8031006e045400c81b7002e140c0c9834b056e06a478641b7896e01a46f188ad1a3a054c08f4115896e0d2401d8115032503d604780f5096e099c14c810d031f120401d40f5811e02e400c8209052e099a05cc727055a1b2c104872f0a05023e39380b901461aec0c7808e8153418c16f82e106460da40c98fd50af6120a047c109008232646ae81711a16081c7368919055200640dd832501520b8c279887f032606747b98845069a3a4c7668e25016e023c22c8e70814717d401b8c991a823aac0db801903761a246638209001a35f413d905102e2342c03483d305ca0ba42c98a8b126a0bfc63680a3037e03d205cc7270172009c13dcd410082126c2ed802d08e2398c44f833d1ab2348c0db402784f613c448c81bb004d09ee020806109e224640dd85ed0f7600d412840b9808202e40018f7481731aec0208c99022e05c4034891906d202e437482fb20b102e608481bb064a02e467a824284f306c41918436822f0104016811684ef229c1e84269992a0dbc1eb426584e2096e00d8f7084b3326413f829d04d506861848d9d06fa0c0419682a505ea09c42e48f2a81230c9c00386b90bb600bc70982fd08ea024439284970341025e2f7832b09f61c1404b890884af13ec1184255850a0c640df425181de3eda09dc0370275093e17d8e08835b06b40e8420381de080a126c5ef1939092e2eb8dd6804f01040134113836a044a081c0e5020505ee017817a828300b40a0424985561292123ccb10a6509160308fd280f30bfc03c42439b1200a2120c1071add08fe6b28d54847b00fc38d423b8bd6249a11ccd39005108de08583dc82ab1de40aa423380520c3210ac2150051085e10b802881330264014422f881a0dba116c0e5061508a601b8cb684430cac3db4177802e05da10dc03f1df9086600b8220842700dc21a42119ec600a2096c0370259034601a80d08137042c04d420b9c6e005a104c6130ff10806315801283ff31bc14f41fd993220a20fdc3751d8507d66b881f483f33264535415782ae00a20f7c36b19cd07b668681fe83af09d47cd40c38c22030a0eacdb70051074e6818028839735041c541c5806e34f20dec0371aed06de01b8e00834b1ecc01b41a3806e37c20cec0372145064e01b871e831f00b40308041022f20c445488b50d8d04361a480410a0603cc6f140eb805a2062062c02b031a42b405fc81f1f8902b61c08e94806f02b401b80190f621ebc05f84b30a82122c0f780c501d2126c0068bcf0b163d0453688ad1a8622844748d0918f1031601b80190f5e1a6c0568117018a16440608f40818b045c05f803700321ebc25b87b1096615040f780eb018a03bc30b869b0bda02b426688b711763564427847b021a002c021803106923d0423382811d6e1b0a08bc0bf006e00643d784b70f6212cc2a081ef01d6031434d85ed0b16133445b8d5915c611dc1a4901881d702fc01b80190f5e1ec4259848b015a03ac24d89f081d700dc00c87af015a162c2c88f410d36030624d8870817f00dc00c87af00761a6c0568793093620e424085a5002e307c2c88f4110e229b40728d43061623a443d40ad806e00643d780ef00c501c634d866480c735742138170809f140c72f40378f4a1e8c3ce87a100c601c401a80ad006e013c05f8e9701de342a05fc065017a031c06080ef1cfa39ac30c84b308d2155c58283891949013e3d0807100c602b43d1804f096602f201bc063015a00dc3d040ad8f421e94056806300e21e843d280bf031200d46aa806501de389c6488293013a03ac24282550c0a428205fc07100c61e843d28793022e12040c480bf072e085a0c4c0ef0ede20e415b8d5c822f1e4c3d287a100c601c40778d5d1a1601a430c8e7d006200d4536876f107222d415b8899022e06546c0809c822f06d41ce40718f4201c408b81838bb629b469d8c7882f31e7c6ce85c50bba178c19880338066121a0afc5db0c22127c3b482750c6901c603881170f421e942f6803105f60dac35d802d2086227c39282e10016411205fcce900620dac281886d042e20142d18d1d036210ec05f413586464062038c11700c61e843ce87a30f4a1e4c09a90010d76176c11584bb002e00b40f484731922326464a889f18e631ac6ac8ec71d46136c6f1865900e221b440b84391d0104d6016811700c61e843d28793026a05e40af90430e22227c6ac8de315c614fa0bcc4f3022e00b42ed87a10bda37ca0afc6bb045600b42ed85ed20863a2c44f8c99192a35647638c731bc62b8c32c879f021605f414485bf0b8617142ee8ded0dfa0cdc01985e304c504d60319000822f018c3d28029000e3fec01840638f421e94056811700861e842f68062822f00c43d28029022e1e8409a861118de056e1bd8152826b1e9408b87a101de00c401485ed0d7608ac17e81071e7a0b8443f85db0b79045e3d087a50f26010408b8135027b2b8c6a888aa822f1e8402087a50f26045c09ac13d006221fc01486bb06aa0de46f1819d115a183c7c08ce6822f1e943d082990f2606ec08b813508260da402082991bc6067445a861110922ba40b84159820a00a41928e131a3e3a920a9c0070d76395c1bc414d80820a6457441178646) (ReplayFast.packedGroup 6 0x17ec304869f0c0e03ec05e87951246284c2e985810d9a0692051c0130e5201e41be82591932009c3598039055a09740fc826b0e961d9432286430936304a04bc69500f2326465580310d420394060403986fa09646ce8c990342335c01c832c80f301e40098031004e03341e840939086394c2d8407980261ae4018872b012d013e0728061007e013a013cc99004e32ac1be802b00261ae42ed849b028211d40c28187031a37742228c9511f60f6c03c87aa804f00c4082802b0026009c02f8f8b05fe063402983d0809f06ec195814f10ba21140584027802600c4082802b09f617bc01383d11f2222b417f818d0de5009e07281bb0461004e0098041009e009c0498110811f041c115802b00c2004406b81db1102210c14b90ad1c2602c41b48278804f024c009808f006213c400c84bb004e028a047c04f011e1aec76c4093809e023c049816b15c613dc6a54093809e004c0208c9902ca00c2027c0131932013c05280931aba05c41de8207082e109421080d1006e0cd4084824f11fe21fc08c81928127004c0498061022e013a049c0c70026018407280a500820d2406482ad1d661a5434f80d308f213cc3658093149a1d0c0238f191989024e2c5809281a722d46ac8849116e06b4266858b06690326072869b1bc604346ac858b1121031e00980a5018e032447080d1896e063a064c0a5018e013c05c80130d760104536810900c2039445688b51a3a212416f82e115d2086c058832306d20a5c67681b10859031e156820881730bdc17d8268814b006402786bb002600dc64c80a51aba05c468581ef017217d43508cc7012a02ec1c48e93192217142f185dd025a07dc08580d11c66011c7c340b9814a004c25b818901790296009807d84ce006414b82990411013e0098041193200c469a81bb0bb63f2c02781e509e63d1a027c013006234d40dd80191a82010464c85db1f96246401a81e504a2210c4968d4315c5004e027807d00260bf417f8f9080fb31bc64c86e905f632aa009c04f05ee1e7c0478c99003203c400980311a823e446ce8fc914da0bc42ed88ad02f2228463c8d0b02ba045409c833119421cec4bc800d12d1004e00c80f1009e023c35d82fb1e7a004c1928a6d02120732009cc6f1e2e325407880a50902004c063807c814b042c6748c9118de3c5c25d812d0a0601543548805001a1f944bc80c8809f023c05c80a501a600c4085804f10da36e2069c0b918de034c00c80f114da22b468e80f51f1607d485440f58172034c00c80f114da22b468e88a1014a12ec3cf8c99042e35046ce8fc90bb631e46ae81711a160574153811504c617742f985d32142068c234877b025d034e05280b918de32643748f5d19561aec07a887f1bba16c2052c08f0172029427b804315c635644618f3b1fe2083a052cc6f193200c435d85db0db623d447d87251bba31ec6bd84731a163d740f7849719ee0292062cc6f0dd203147ae40b9993202e40a88caa8173023c35d8db0811f023c63780d31f1632641408f3d0d7602e4084832505c621fc6658a6d10d103d60848ee919de0b82062ce9506d20312069c0b9011e034c00c80f10bda03d435d82fb1e7a0d6207ac0f5050a056c08ac309037d03d60ad8d41011e045415380d3003203c43cf8727193236747e480f502e2342c1c2838702ba098c2ee85f30d52328485081a30c1a11a43bd848109f9057601a879f03c6121c21d845d129200344a6415b811e034c0a8c01901e217b43dd4115811e034c00c80f11aba03d60c180b881e3352410440d38172023c01b8c991eba32ac0eb8e951e6e0aac35d810905f60da4170887f0e4a332c4428a6d1d660824321872f0eca005c1d387c90fc2310205cc08f18de1c9c01b80310172034c1a486e91eba02b479b82ab209e07440c982fb050a3324283850309661cbc2a0844b19da082c18e81ab0316163452f40d38172023c63780f501a6325408a8013018e03c403ec01301161c8424d8af713c601f40748d8f14e104560478c6f1932034c64a826f00323244393803701e2042c2408017025a204435481e107621f9409b40f182b600c2069c0b9011e03c4069800d006217b4637815b0bb6045421d8f6112922b6a069c08f01ea03c40698031017217b4674879f18de056c0858115121a057208ac0310b46026c279832308ee229c0e940f180620bec0478f3d003233a43cf8c6f0e4e00dc00980f10eda054408a880308ba07046d0805b02c22cf45a88a1d0712146c281873082c305840184151802605f4713815082fb00c40e08e2508762e0a0a8c01300620bec6748c6f1b42016c0a881619f1a0c720a8cb5516820fcc54640f1811e004c00c8727006e03c44088481002d03c6047801300321e7c393803701e2117408ac25d04be0d742448503032503c60098ce918de07046d080f1043a2034354848481eb006405c808f19d200c46378727006e32640fe827101ea04542a585430aaa1d5c259881103be20b208ac3891c4a15342ab84b301bd03d60478c6f193209b4142803103fa0bec6ae8019017205f43cf8727006e04540a8882d01ea17742f9800d0c190546074845d04ba0d8408089c5136a19744e4411580620bec00c87270d52200440580f501d2117412e835d06c204044c1819302c2146c28140f599d2070422c857f01a902e60478d490172)))) (q (q (ReplayFast.packedGroup 6 0x1c001800900463a5464c82810f3e31bc24d825519d2042c797803312ba369c37e869f00ae312c0808236806731bc797810b017a3c6c2b7804b0316040449780328097074404d8415044500f60038023055600040018c9900a2343c0168052804f001c0118e95070602b40008003001202f425784b10c49008e00080070006002424d810f00c20394011803d017a087c630877112ba009c40e403d800e008c156800301ca018400080090936043c64c80511f3a343c013c6bd0bde01046f488b51ab2332c42488b7121202c426384c903621f2c3ee80670dfe04d43804023800e000c07280610002002424d804f193212dc02080bd1f8222b445a8d59106a212445b80b1098e13240d885890d2a1a6c3ba865104e609fc042818503ce33b471c82248007000c7ae40098002001c64c8009055a008c7598d0f0d7e17d4806805100e9008e0038009055a00f40c6802b1932008c6559067020e0be435e80bf05c1008e0038009055a00f4000804f1932012c1358271004e008c41988371ab2213c0ee80310d8a13ec78281748097001c00482ad007a0634015836906fa041c17c804a80a700040288007193232ac404904e80971af4801404581b2080406f8101038d00262f6800700c63a541b48f37050a3264140879f055632ac00080530012038407481c706e2007c674804b008a33e464f82130b31014e17c810710663564392847b08ee0b6c0a1901a801317b4003806319320a040c68cab05f2041c0eb802b00fe0024029847a80c700ac0038c9900c203940208de3115a22d441a8a5d1092009c1be81910665001e0008006809f00042f0403b8d7600a201cc5d70001009e001802b00c203941398f288027041401f80d68007009c47480130002001c1038d5d052e17b40018662804f00040038131040d000e2dc85b30002001c64c83bd09e20104001847b114e228a009c001000e081c68585e119321a5434d859c8007000400382070bda010423d8d59116e12dc01d81711aba105c031800301ce39a424087750e8a005c40840038002001c6ae8171084a105c0ca84810289000600980271aba342c0348297007200d42ed8001035e013c0ca8dc9013a125c0708041191e22b445a88a1109211c400180b2809f009c0008207035e357414b801315ce02da000c027002632642ed8001009e0064123872909e20ef447488f90845000601c80271aba004c35c8f5d054e00043cd906900622b6c065886d001a389c1a789468003004c0138f5d0f36176c2f586b90e5613d412680011be5013e01c804f096e047a027c027007200d40b883691aba0a5c00986b90082323c25b8251115a22d405e81b11a3a21240c480dd016613c405c800f05c100e6013817106d2004c01c8f5d09e241248564039804e004c01c806b035d00e664c802700720f4c17f801300620cac08280691a161ae43cd85db07ea227c4548ddd1d4620bc47d8e811bee05ea01cc019004e357414b80131932090443f88eb00721a843cd86588073004c0138c99048221fc6ee8090804f009c01c82fd005601c463785db0936031423a8db302a500e60388c6f004e004c35c8039064e013c0e9859510d2002c3cd80970bd61cac8038c7a812f16c444f8d591f81013e2ed887f1bba31e201cc04f00e2176c67480390026028c0e88fdb100901c606080270072025c05c807109e60184072804f00261ae464c8041191e22b445a80f31a3a212419182dd066606b41b482971e062012060c027002601047c080b5915a323a04bc07100c200e4013822b00260c9c04b80a58056041c70980111101025e193806101ca010464784f5115a22d400b8d1d1092074c0588da3032d01e60e18ae480e301047f8404f8072009c0098329021201c404b84f9009e02e4051831b1b2201e2051cc990bd217ac35080a4812f004c03880270072028c05c831b10fe3774422803f06522ba414b80970079028e038802702120dfc0094071804e004c13b8070812f3a3c2d8407989f233ca038cc6f021232642ca82488073009c00980190e5200e407080e501d20dc442b8ce88073009c00c8039007a0bec00987290d7201c474a836900f21c94170849b001e0e7a03cc8f50bb6108a038c019007200f401380130eca0bec39486b90302323a01ecc99192a40ea01cc0130e52006401386b9052e0aac15685eb0f2a01c447488ef11e6213c68887010dfe2ba405a8323065213cc01e81b11e9e059c010810b039e1ba2013c013193200c403c8cab01ca018401f802700720a5c15687950166211c038403980f2326400980270e5232ac03086b9019a07e2013c09700f20df412c8031193232ac03080e50026009c13080fb00721cac05185fd0192029667e8e22814732640528cfd055a17fc8284039802e1d2406085eb002e13ec11881b103663c92013c027012e01e40188c99195600fc03080e51b3a004c35c80390146031c39380d119fa0ab434585c90bd213ec23f82210fed034664c8079019232aa066c49b073d032625b8f7b0075031e00b8c99195600c406085eb09f612dc118803b036206cc02d8f248183326467e82ad1e4e1a2c0d985e904ad028e01380790072097464c8cab01ca00c4009872b09f21d342868a0500b62fa204bc0a3012d029625b89fe814701e41be8259193232ac072802700261ca405182610bba) (ReplayFast.packedGroup 6 0xdc1a485f5086e0da400880158932131a008c8b711761c9446390ad0d7e04ea007c11d0001002e00580110006003c2fa8007069200140008031003e1afc0de81c50ece141c00a80bd043e025425a84990f1a122c5ea4015801e000c003800d20c50046018800f000617d40038349000a000400f8f830d7e227c0e28d59019d003e00085d909323632005c0050006001c6224005800a001c00581d1001e0cd423384f30002322444f8d590a71003e003800b03a2001419a80310006001c00586bd002203a40074011801633a4003839100621af400180070016003e7bb8031020e002c000800305f2063483382351ece0b82005c0610022000400580e30069002e002800f0082018400880170002001c018822b0386002c016849f006a038410c850f044e061400a8767087220cc7b280eb11160eac16b83ae801f00140208011000e00c4115810701ae20dc00d8f410d7a003a00dc02b00c2038c03d4011800209d401e400f800a00c4115802b00c2041c00880230082035c41b8881002e001c0e1800f007a11140b9400f8062041c00182f905c20b7c30f836906460992002c00700360744674803302163e94001801b000e3ddc001801b000201bc24e80050b1a03a40c58085107a2304263400580621af400d803301360c8c001803120ce0004037849d000e00b42ec8c89113e22a47298725107a23741718203001e00147d48dd48067000c003801b1eee001c00d81d100060ad40198037069210dc1b48cc908720004037803105f206341d28395111100ce001801b000e3ddc00d800309ea00c435e810705f2419c170887f199614e200dc001093a001c03080e5003600cc01b8349008a120407e8253017a087c10540458002001c0e18dd109e641ac7648d59052e22dc6b18078807703940308034803703940308003000e00c41158107005600ec01b83490bea010400d808f09e61afc0e2403b805600c408380e500c2000424e86bd007600f40418833106e24044278023194e001c22281c300060dbc219842d0f2633f419184f5210500f60018007004900ee018810700021274001800705f2091441988370e4a213c17082df039e0da4191816f1faa070c12d4035805a127c7a48c888067010427a80278bde0132012c2730241008e00180070559006e020869120d5002e00381c3024d002602086911bc5001e001801b000e002c22a4007800e1204004400b800600c4000801b003e00a2004c0030036067c034861f0062001c0058041001217d401b8001006a042c00c80bd00460a1c6aa808b04da04a433c848d096a087c2ba85831f7e3cc402380ff2021008e00580bd000200c4001801b1cda00a43b480bb012a0e247dd8b8a803f092c8398d86801317bc27a8fa70011006e00d80610082001c018803b01ca008c19385ef09ea007c34b83ff0461008e00d807d000617d401b801b00460a5c30f868b0d2a39fa011c267003700c4014801b05f61984000401f80760c9c2f784f51fea002200dc007000600c4014800118de35240f88d250766127c0168481095a2e6458983f107d22f5c04f80368017000c0058007006200ec01480190002008c00f8c6f20ce07c4692801b215a33841d983c10e4e1cac43f8037117a203c408849d0d2a1624262401f805600a4083822b008208140308f81103223f4456884b003d008e6f28214803f1464835401b85fa36a4856400b806200e4014400980520c9c3f94007806200a40038009064e379a004c031000e140c01480190976422c0c94007806200a401c8001007600641158007006e140c25d819d032601541918337001a006c00481e90bea02046674009801a0004045828f01de20e402d82291d61001e0038031005200e4000822b064e0024005801b003e228468e8fd91cda0a1c0948d211ce5007e05a800880373a74014400b8c22009485888e6801300c41938007005200e4000803b003208ac001906703e23494139849908da227c454872515f620f410b822f1a42030c00781030105001e00d802100d2002400f8007030a00b4005401f80620c8c193902880170024003800900d231bc02f8001093e002c00acca3047d002e0008069093e00c4014803918a50026034802b006231bc010805f003600a4005832300123a12005c031020e00a411581630a060044193876a801306140348c6f00be00c4014822b06460294003c06918de00540108031005200e4000803b003204dc016849f05ee367c23a86610ec2227c4548725107e20f416f82dd00160da4003827307b6368c22b4007800201a424f802d18de017c076400381de0006003800100060024011879f1d2a0da400f86bf0ba20aac637810f19f20744674904f02161bf406a80570202168c2bd84d709c5007e01380070006126c2f6801f006613cc016806c803f009c00380231d2a0da43cf82ab18de000400180090936043c64c80bd045a413c100804510e233e400f86950d3600dc320848902ed00ce01380230002001c0018009093601443908bcd0066303467440338002001c001800909360144013872100463a541b480ad19320a040878033031629c427281aa80672f341558b13038e0dc42d18aad01c233e4438813f006e19745184027800e008c1558c6f0002000c004810f007a00b401388091d661afc2fa8074804f000401e80270efe)) (q (ReplayFast.packedGroup 6 0xea004c0050016007400d8009005e176c008809907cd00760028007001206ec00c801d020a00fc030802b01ca007c05888431082350c06b8a5d0b6e350452c8174803f00247da814c8037002c0028015000e00740048019097606ec00b80290ef20554408819d09be115c6c98169034e285a009c0ef18890026002800b002600242ed802f007e3d146224013800a002400e803f00c200040058007023600bc00d80f9093e16ec6cf4009800a002c003802f003a041401f8737002608ac00f80210012253c4b9813303e616d443f8d188027002c1838012803f002c0f680ef0521007600284f7003a373c455401d8016001c00284f7003a05ac082833d06da373c002800b002a00fc11e8147088a3d3200ec005003a05ac0ac80030016311200ec005005600041158105000a00fc030820c801b2b8c002400b802a001c002801d003e000424c80030bea002c0f88ccf001a12c4012804900ee0e1425681b503b22ab2012c005003e000424c80030016419c68d821100520bec35d887f0ed20d6446f8c86803b0014003801f004a000424c800b003212ec02180170006346c2ec8f83113e394c04c8d5911ba350400e892d0b664182012c005000e009400085d900162b8c45688a11a3a31e41088048804b001400f80030002346c2ec8105005e05ac239889f1152394c6ac882f11ba220c09583a10932321c825401f800e001400085d90006002c0dd801f004a3f2c0538048804b0014003801f0016000427b802520e200a40244025800a001c00f8001000600b40308c89014222a46468076803f001c002800b037600fc00080030032041401284bb004e0bfc00f8d41125a021c2798323029e0d6c42e4027800a001c0058019020a06ec01f8001000617d475781bd09e60c8c0a7908910b90096002813d0015007e002800b064a08e2008c5ed003d002e00380050006002c00880011a6a042403980238002001477c8ae28023000c0058d1300020be4001800b1c52008c8468010804700142ec8e4f1a0d00460028007020a42b40f982da8017001c0058d35000a001c084802300220bec35d800104ea175c3b48eb30d2a127431b88d911ba1c9447c82e10dae419c39380a88023004400584e2804708ac01186bb000200e457c88d902bd008e003800104ea18440088017093e1cdc2ec817f0566007600a86350c661d844a24011800a1c64000400b8006002c0038d41067a0df40088fd6801700140058003031a041400e884b02f50076002822b00561c947a986eb2159002e0038003000206340058eab0e6e00740dc8850803b00140b5802b020a049417b80128017001400380030002041411582f9003a127c0f9800b20ce072416d401d800a0634082816b0119004e003837d0395002e0028061002620dc0054015806e001e002804309f617bc23f88b510c200740118007002a11547fc83e6802b0014003804309f617bc23f8ccb121208ec35c805c800f00740118c45000a008c00e8007008613ec2f7847f115a000430880151a4e08ac7734023800a010c27d85ef08fe008c45687fd0001008e0028007008613ec2f7847f115a347401181d51b3a0cac00e88b510c208cc0cc81b5004e0522011c005003a010c27d85ef08fe22b468e8003004a1ae468981090652008a012c0050006001c1698025021d009e0b684e2804b001400e804309f617bc23f88ad1a3a042435e80239c520b8a00ac00500021844003804309f617bc23f88b3002a1ac200ec005008613ec01340158bb202aa007c27304ea0482003c005020a001c00b800f0046000400a80190656010c27d83d1098222b445a8d1d110e21840a781b102ae03bc0128d810226089c40d81850872007468d83ab1a921da402880da804b03bc4438835093a01bc3178d4920ea021407080db044e014421c82ff0ed20eba011c00507a222b445083f5002a000400c85ef000e1d14091401f9c2a001200ac005001e000407783d1115a347430f8248801f0014007803f020a13ec2f78e0b19b5002e015800a801f007c00080ef001e00541484021800a041401780ae801f0004077801f1a2639bc007836e803f00140728061007e000c000849d003e20cc6ac87f0803f00ac04180890049006e002802b020a380c0cd4015800a17bc27d803f1a26242c46d400f800a00bc2674007800a001c39584f90a42165c4614007800a05ac0828007001e1142003c005000e0054362836d060e0bbc191908707a10056002816b1162003e6a883d0800f001c007800101de3012008c02105e9003e00282f904ee0c6a003c00509f205ac08280070656373c7524007800a00fc08284f902d6001c6e7814a800f0014000832901de001c689400b831a328a003c00500c200fc0b58105000e0cac752885d1bba147c02c4007800a0184015803f09f205ac08280010bb23f6444f88a91b062404075882f191a1cf40a581470b6e220c095837d064606c40c682f705de111436284310f2635e2002c007001607440078335000a002c003800300ca1c1c006800b000a003c065800b000a000c00084990bb200c435e822b1f06227c415872503d6030a007c00b000e33a40e8800f02163e940028003000e002c0328f2f1b021634070800101ee356445b8014801f00140018007001601947978d810b1a038415a81d1000200c40b7800f01ee) (q (ReplayFast.packedGroup 2 0x8c00b40058032002c00080031eed0006002800b0002003400781fb037600243d3808a8003002c002800101de002400781f5001a210c43e8ee70c3e0424121400f80160004009800d800a00fc03080e5001e06ec058800d0012024a006c005001e06ec0728061007e02c44218d430019003e0018001001e) (ReplayFast.packedGroup 1 0x18001002a00140038009001607c463781ff1a4a0ecc40840078046001c00284ba8013)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h35 h39 h40 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u99 := (R u35 Z1765 35)
  have u36 := (R u40 (R u35 (R u34 Z1819 34) 35) 40)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3305,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z4881 u39 39),Z799,Z799⟩,⟨Z1570,(R Z5793 u39 39),Z1570,Z1570⟩,(R u84 Z2667 84)⟩,⟨⟨Z269,Z3560,Z269,Z269⟩,⟨(R u85 Z1107 85),Z5197,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R (R (R Z1865 u98 98) u99 99) u104 104),Z2830⟩,⟨⟨(R Z405 u104 104),Z3850,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,Z2222,Z3021⟩,⟨⟨(R u109 Z660 109),(R Z4734 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1487 85),(R Z5653 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u109 Z2422 109),Z3202⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z825 u76 76),(R Z4997 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1590,(R Z5829 u39 39),Z1590,Z1590⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z296,Z3633,Z296,Z296⟩,⟨(R u85 Z1159 85),Z5259,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1960,Z2868⟩,⟨⟨Z462,(R Z4020 u39 39),Z462,Z462⟩,⟨Z1340,(R Z5487 u39 39),Z1340,Z1340⟩,(R (R Z2266 u36 36) u42 42),Z3049⟩,⟨⟨Z715,(R Z4774 u36 36),Z715,Z715⟩,⟨Z1519,(R Z5716 u36 36),Z1519,Z1519⟩,(R Z2483 u104 104),Z3242⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3384,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z971 84),(R Z5048 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1622,Z5868,Z1622,Z1622⟩,Z2774⟩,⟨⟨Z333,Z3696,Z333,Z333⟩,⟨(R u84 Z1214 84),(R Z5287 u39 39),(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u40 Z2046 40),(R u113 Z2924 113)⟩,⟨⟨Z522,(R Z4332 u36 36),Z522,Z522⟩,⟨Z1382,(R Z5534 u39 39),Z1382,Z1382⟩,(R u109 Z2315 109),Z3086⟩,⟨⟨Z755,Z4814,Z755,Z755⟩,⟨Z1535,Z5747,Z1535,Z1535⟩,(R u113 Z2507 113),Z3266⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3430,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1021 84),Z5113,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1655,Z5889,Z1655,Z1655⟩,Z2809⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨Z1260,(R Z5330 u36 36),Z1260,Z1260⟩,(R u106 Z2175 106),(R u106 Z2975 106)⟩,⟨⟨(R Z561 u76 76),(R (R Z4560 u36 36) u39 39),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1431 84),Z5606,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2357 109),Z3158⟩,⟨⟨Z777,Z4858,Z777,Z777⟩,⟨Z1553,(R (R Z5766 u36 36) u39 39),Z1553,Z1553⟩,(R u113 Z2553 113),Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3309,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z803,Z4895,Z803,Z803⟩,⟨Z1574,Z5807,Z1574,Z1574⟩,(R u84 Z2673 84)⟩,⟨⟨Z273,Z3601,Z273,Z273⟩,⟨(R u85 Z1111 85),Z5220,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R (R Z1870 u98 98) u104 104),Z2834⟩,⟨⟨(R u1 Z420 1),Z3855,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,Z5453,Z1322,Z1322⟩,(R Z2236 u99 99),Z3025⟩,⟨⟨Z683,(R (R Z4743 u39 39) u76 76),Z683,Z683⟩,⟨Z1496,(R Z5667 u36 36),Z1496,Z1496⟩,Z2435,Z3206⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨(R Z829 u76 76),(R (R (R Z5013 u36 36) u39 39) u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1595,(R Z5833 u39 39),Z1595,Z1595⟩,Z2748⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R u85 Z1168 85),Z5264,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R (R Z1973 u98 98) u104 104),Z2877⟩,⟨⟨(R Z482 u42 42),(R (R Z4084 u36 36) u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1357,Z5504,Z1357,Z1357⟩,(R u106 Z2270 106),Z3053⟩,⟨⟨Z720,Z4782,Z720,Z720⟩,⟨Z1523,Z5722,Z1523,Z1523⟩,(R Z2487 u104 104),Z3248⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3390,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1009 84),Z5064,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1638,Z5873,Z1638,Z1638⟩,Z2778⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨(R u84 Z1221 84),Z5303,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u113 Z2933 113)⟩,⟨⟨Z535,(R Z4516 u36 36),Z535,Z535⟩,⟨Z1386,(R Z5546 u36 36),Z1386,Z1386⟩,(R u109 Z2319 109),Z3095⟩,⟨⟨Z759,Z4825,Z759,Z759⟩,⟨Z1539,Z5752,Z1539,Z1539⟩,(R u113 Z2512 113),Z3271⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3469,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z5139,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2813 u39 39)⟩,⟨⟨(R u40 Z368 40),Z3821,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1273,(R Z5365 u39 39),Z1273,Z1273⟩,(R u106 (R Z2184 u98 98) 106),(R u106 Z2986 106)⟩,⟨⟨Z566,(R Z4580 u36 36),Z566,Z566⟩,⟨Z1447,Z5619,Z1447,Z1447⟩,(R u109 (R u106 Z2361 106) 109),Z3176⟩,⟨⟨Z782,(R Z4863 u36 36),Z782,Z782⟩,⟨Z1558,(R Z5776 u36 36),Z1558,Z1558⟩,Z2575,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3313,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z811,Z4900,Z811,Z811⟩,⟨Z1578,Z5813,Z1578,Z1578⟩,(R u49 Z2682 49)⟩,⟨⟨Z285,Z3606,Z285,Z285⟩,⟨Z1121,Z5238,Z1121,Z1121⟩,(R u109 Z1911 109),Z2838⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5463,Z1327,Z1327⟩,(R Z2241 u99 99),Z3032⟩,⟨⟨Z702,Z4753,Z702,Z702⟩,⟨Z1509,(R Z5683 u39 39),Z1509,Z1509⟩,(R u40 Z2455 40),Z3210⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),(R (R Z5020 u36 36) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1602,(R Z5837 u39 39),Z1602,Z1602⟩,Z2756⟩,⟨⟨(R Z322 u39 39),Z3647,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1173,(R Z5271 u36 36),Z1173,Z1173⟩,Z2023,(R Z2890 u104 104)⟩,⟨⟨(R u106 Z503 106),(R Z4157 u39 39),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1371,Z5516,Z1371,Z1371⟩,Z2276,Z3075⟩,⟨⟨Z724,Z4790,Z724,Z724⟩,⟨Z1527,(R Z5728 u39 39),Z1527,Z1527⟩,(R u49 Z2494 49),Z3256⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨(R u84 Z1013 84),Z5090,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1645,Z5877,Z1645,Z1645⟩,Z2782⟩,⟨⟨Z345,Z3769,Z345,Z345⟩,⟨Z1232,Z5307,Z1232,Z1232⟩,(R u109 (R u106 Z2110 106) 109),Z2946⟩,⟨⟨Z550,Z4536,Z550,Z550⟩,⟨Z1390,(R Z5561 u39 39),Z1390,Z1390⟩,(R u109 Z2323 109),Z3104⟩,⟨⟨Z767,(R Z4841 u39 39),Z767,Z767⟩,⟨Z1543,(R Z5757 u36 36),Z1543,Z1543⟩,(R u113 Z2518 113),Z3275⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3475,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R Z5148 u36 36),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,(R (R u34 (R Z1735 u33 33) 34) u36 36),Z2819⟩,⟨⟨Z384,Z3825,Z384,Z384⟩,⟨(R Z1285 u81 81),Z5370,(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u106 (R Z2188 u98 98) 106),Z2994⟩,⟨⟨Z589,Z4605,Z589,Z589⟩,⟨Z1476,(R Z5628 u39 39),Z1476,Z1476⟩,(R u109 Z2365 109),Z3191⟩,⟨⟨Z788,Z4871,Z788,Z788⟩,⟨Z1562,(R Z5782 u36 36),Z1562,Z1562⟩,(R u113 Z2602 113),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z818,(R Z4932 u76 76),Z818,Z818⟩,⟨Z1582,(R Z5823 u39 39),Z1582,Z1582⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z291,Z3612,Z291,Z291⟩,⟨Z1149,Z5245,Z1149,Z1149⟩,(R u40 (R u34 Z1936 34) 40),(R u40 Z2843 40)⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1334,(R Z5472 u36 36),Z1334,Z1334⟩,Z2252,Z3045⟩,⟨⟨Z710,Z4767,Z710,Z710⟩,⟨Z1514,(R Z5708 u36 36),Z1514,Z1514⟩,Z2474,Z3220⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5031 u39 39) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,Z2763⟩,⟨⟨(R Z326 u39 39),Z3690,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u20 Z1187 20),Z5279,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2027 u104 104),(R u49 Z2895 49)⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1378,Z5520,Z1378,Z1378⟩,Z2285,Z3082⟩,⟨⟨Z738,Z4804,Z738,Z738⟩,⟨Z1531,Z5743,Z1531,Z1531⟩,(R u49 Z2499 49),Z3261⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3424,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),Z5102,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1651,Z5885,Z1651,Z1651⟩,Z2786⟩,⟨⟨Z349,Z3810,Z349,Z349⟩,⟨Z1248,Z5312,Z1248,Z1248⟩,(R u106 Z2165 106),(R Z2969 u42 42)⟩,⟨⟨Z557,Z4552,Z557,Z557⟩,⟨(R u20 Z1414 20),Z5583,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u109 Z2327 109),(R u109 Z3143 109)⟩,⟨⟨Z773,Z4854,Z773,Z773⟩,⟨Z1549,(R (R Z5762 u36 36) u39 39),Z1549,Z1549⟩,(R u49 (R u34 Z2528 34) 49),Z3279⟩⟩,⟨⟨⟨Z256,Z3553,Z256,Z256⟩,⟨(R Z1101 u21 21),(R Z5168 u39 39),(R Z1101 u21 21),(R Z1101 u21 21)⟩,(R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39),Z2823⟩,⟨⟨(R Z401 u104 104),Z3845,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1294,(R (R Z5374 u36 36) u39 39),Z1294,Z1294⟩,Z2199,Z3006⟩,⟨⟨(R u109 Z653 109),(R Z4640 u39 39),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u85 Z1481 85),Z5645,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u109 Z2412 109),Z3197⟩,⟨⟨Z794,(R Z4877 u39 39),Z794,Z794⟩,⟨Z1566,(R Z5787 u36 36),Z1566,Z1566⟩,(R u113 Z2616 113),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z4882 u39 39),Z800,Z800⟩,⟨Z1571,(R Z5794 u39 39),Z1571,Z1571⟩,(R u84 Z2669 84)⟩,⟨⟨Z270,Z3561,Z270,Z270⟩,⟨(R u85 Z1108 85),Z5206,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R (R (R Z1866 u98 98) u99 99) u104 104),Z2831⟩,⟨⟨Z406,Z3852,Z406,Z406⟩,⟨Z1318,Z5441,Z1318,Z1318⟩,Z2225,Z3022⟩,⟨⟨Z665,(R Z4737 u76 76),Z665,Z665⟩,⟨(R u85 Z1488 85),(R Z5655 u39 39),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u109 Z2423 109),Z3203⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z826 u76 76),(R (R Z5002 u36 36) u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1591,(R Z5830 u39 39),Z1591,Z1591⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z297,Z3635,Z297,Z297⟩,⟨Z1165,(R Z5260 u39 39),Z1165,Z1165⟩,Z1970,Z2870⟩,⟨⟨Z471,Z4040,Z471,Z471⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,(R Z2267 u36 36),Z3050⟩,⟨⟨Z716,Z4775,Z716,Z716⟩,⟨Z1520,(R Z5717 u39 39),Z1520,Z1520⟩,Z2484,Z3243⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3385,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z988 u81 81),(R Z5053 u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1631,Z5869,Z1631,Z1631⟩,Z2775⟩,⟨⟨Z334,Z3725,Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z5288 u39 39),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u40 Z2050 40),(R u113 Z2927 113)⟩,⟨⟨Z532,(R Z4340 u39 39),Z532,Z532⟩,⟨Z1383,Z5540,Z1383,Z1383⟩,(R u109 Z2316 109),Z3088⟩,⟨⟨Z756,Z4821,Z756,Z756⟩,⟨Z1536,Z5748,Z1536,Z1536⟩,(R u113 Z2508 113),Z3267⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3437,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1022 84),Z5129,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1656,Z5890,Z1656,Z1656⟩,(R Z2810 u39 39)⟩,⟨⟨Z355,Z3817,Z355,Z355⟩,⟨Z1261,Z5341,Z1261,Z1261⟩,(R u106 Z2178 106),(R u106 Z2978 106)⟩,⟨⟨(R Z562 u76 76),(R Z4568 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1435 84),Z5607,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u109 Z2358 109),Z3169⟩,⟨⟨Z778,(R Z4859 u36 36),Z778,Z778⟩,⟨Z1554,(R (R Z5767 u36 36) u39 39),Z1554,Z1554⟩,(R u113 Z2555 113),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z805,Z4896,Z805,Z805⟩,⟨Z1575,Z5808,Z1575,Z1575⟩,(R u84 Z2674 84)⟩,⟨⟨Z277,Z3602,Z277,Z277⟩,⟨(R u85 Z1112 85),(R Z5225 u36 36),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u109 Z1899 109),Z2835⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5454 u36 36),Z1323,Z1323⟩,(R Z2237 u99 99),Z3026⟩,⟨⟨Z685,(R Z4745 u76 76),Z685,Z685⟩,⟨Z1500,(R Z5670 u36 36),Z1500,Z1500⟩,(R u40 Z2452 40),Z3207⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5015 u36 36) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1597,(R Z5834 u39 39),Z1597,Z1597⟩,Z2749⟩,⟨⟨Z302,Z3642,Z302,Z302⟩,⟨(R u85 Z1169 85),Z5266,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R Z1974 u104 104),Z2881⟩,⟨⟨(R Z483 u42 42),(R (R Z4092 u39 39) u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1360,Z5505,Z1360,Z1360⟩,(R u106 Z2271 106),Z3055⟩,⟨⟨Z721,Z4783,Z721,Z721⟩,⟨Z1524,Z5723,Z1524,Z1524⟩,(R u49 Z2490 49),Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1010 84),Z5072,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1639,Z5874,Z1639,Z1639⟩,Z2779⟩,⟨⟨Z341,Z3763,Z341,Z341⟩,⟨(R u84 Z1225 84),Z5304,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u40 (R Z2054 u39 39) 40),(R u113 Z2934 113)⟩,⟨⟨Z536,Z4520,Z536,Z536⟩,⟨Z1387,(R Z5549 u36 36),Z1387,Z1387⟩,(R u109 Z2320 109),Z3100⟩,⟨⟨Z760,(R Z4830 u39 39),Z760,Z760⟩,⟨Z1540,(R (R Z5753 u36 36) u39 39),Z1540,Z1540⟩,(R u113 Z2513 113),Z3272⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 (R Z1071 u81 81) 85),(R Z5140 u39 39),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,(R u113 (R u65 Z1705 65) 113),Z2816⟩,⟨⟨Z380,Z3822,Z380,Z380⟩,⟨Z1274,Z5367,Z1274,Z1274⟩,(R u106 Z2185 106),(R u106 Z2989 106)⟩,⟨⟨Z569,(R Z4584 u36 36),Z569,Z569⟩,⟨Z1448,Z5624,Z1448,Z1448⟩,(R u109 (R u106 Z2362 106) 109),Z3185⟩,⟨⟨Z783,(R Z4864 u36 36),Z783,Z783⟩,⟨Z1559,(R Z5779 u36 36),Z1559,Z1559⟩,(R u49 Z2586 49),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3314,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4902,Z812,Z812⟩,⟨Z1579,Z5814,Z1579,Z1579⟩,(R u113 Z2708 113)⟩,⟨⟨Z286,Z3608,Z286,Z286⟩,⟨Z1122,(R Z5239 u39 39),Z1122,Z1122⟩,(R u109 Z1912 109),Z2839⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,(R Z5464 u36 36),Z1330,Z1330⟩,Z2242,Z3035⟩,⟨⟨Z705,Z4757,Z705,Z705⟩,⟨Z1511,Z5699,Z1511,Z1511⟩,Z2467,Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z924 84),(R Z5023 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1603,Z5856,Z1603,Z1603⟩,Z2757⟩,⟨⟨(R Z323 u39 39),Z3649,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1174,(R Z5272 u36 36),Z1174,Z1174⟩,(R (R Z2024 u99 99) u104 104),(R Z2891 u104 104)⟩,⟨⟨(R u106 Z504 106),Z4212,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1373,Z5517,Z1373,Z1373⟩,(R u106 Z2279 106),Z3079⟩,⟨⟨Z729,Z4795,Z729,Z729⟩,⟨Z1528,(R Z5729 u39 39),Z1528,Z1528⟩,(R u49 Z2495 49),Z3258⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3418,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1014 84),Z5091,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1646,Z5879,Z1646,Z1646⟩,Z2783⟩,⟨⟨Z346,Z3771,Z346,Z346⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,(R u109 (R u106 Z2115 106) 109),Z2959⟩,⟨⟨Z554,Z4540,Z554,Z554⟩,⟨Z1392,(R Z5562 u39 39),Z1392,Z1392⟩,(R u109 Z2324 109),(R u109 Z3134 109)⟩,⟨⟨Z768,(R Z4849 u36 36),Z768,Z768⟩,⟨Z1546,(R Z5758 u36 36),Z1546,Z1546⟩,(R u113 (R Z2521 u81 81) 113),Z3276⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3531,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1076,(R (R Z5149 u36 36) u39 39),Z1076,Z1076⟩,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z2820⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨(R Z1286 u81 81),Z5371,(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2189,Z2999⟩,⟨⟨Z590,Z4608,Z590,Z590⟩,⟨(R u85 Z1478 85),(R Z5631 u39 39),(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u109 Z2409 109),Z3193⟩,⟨⟨Z790,Z4872,Z790,Z790⟩,⟨Z1563,(R Z5784 u36 36),Z1563,Z1563⟩,(R u113 Z2603 113),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,(R Z4941 u76 76),Z819,Z819⟩,⟨Z1583,(R Z5824 u39 39),Z1583,Z1583⟩,(R u113 Z2718 113)⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨(R Z1151 u21 21),Z5253,(R Z1151 u21 21),(R Z1151 u21 21)⟩,(R u40 (R u34 Z1937 34) 40),(R u40 Z2848 40)⟩,⟨⟨Z455,(R Z4012 u36 36),Z455,Z455⟩,⟨Z1335,Z5477,Z1335,Z1335⟩,Z2261,Z3046⟩,⟨⟨Z711,Z4769,Z711,Z711⟩,⟨Z1515,(R (R Z5709 u36 36) u39 39),Z1515,Z1515⟩,Z2477,Z3229⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3378,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z968 84),(R (R Z5032 u39 39) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1609,Z5865,Z1609,Z1609⟩,Z2771⟩,⟨⟨Z330,Z3691,Z330,Z330⟩,⟨(R u20 Z1193 20),Z5281,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2028 u99 99) u104 104),(R u49 Z2902 49)⟩,⟨⟨Z516,Z4252,Z516,Z516⟩,⟨Z1379,Z5523,Z1379,Z1379⟩,(R Z2293 u76 76),Z3083⟩,⟨⟨Z741,(R Z4805 u39 39),Z741,Z741⟩,⟨Z1532,Z5744,Z1532,Z1532⟩,(R u49 Z2503 49),Z3262⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3425,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1018 84),Z5106,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1652,Z5886,Z1652,Z1652⟩,Z2787⟩,⟨⟨Z350,Z3811,Z350,Z350⟩,⟨Z1256,Z5316,Z1256,Z1256⟩,(R u106 Z2166 106),(R Z2970 u42 42)⟩,⟨⟨Z558,(R Z4553 u36 36),Z558,Z558⟩,⟨(R u84 Z1422 84),Z5593,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u109 Z2328 109),(R u109 Z3147 109)⟩,⟨⟨Z774,Z4855,Z774,Z774⟩,⟨Z1550,(R (R Z5763 u36 36) u39 39),Z1550,Z1550⟩,(R u49 (R u34 Z2530 34) 49),Z3280⟩⟩,⟨⟨⟨Z259,Z3555,Z259,Z259⟩,⟨(R u85 Z1104 85),(R Z5171 u39 39),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z2827⟩,⟨⟨(R Z402 u104 104),Z3847,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1295,(R Z5380 u36 36),Z1295,Z1295⟩,(R u35 Z2209 35),Z3009⟩,⟨⟨(R u109 Z654 109),(R Z4648 u39 39),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u85 Z1482 85),Z5646,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u109 Z2419 109),Z3198⟩,⟨⟨Z795,(R Z4878 u39 39),Z795,Z795⟩,⟨Z1567,(R Z5788 u36 36),Z1567,Z1567⟩,(R u84 Z2661 84),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3307,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,Z4891,Z801,Z801⟩,⟨Z1572,Z5803,Z1572,Z1572⟩,(R u84 Z2670 84)⟩,⟨⟨Z271,Z3598,Z271,Z271⟩,⟨(R u85 Z1109 85),Z5213,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R (R (R Z1867 u98 98) u99 99) u104 104),Z2832⟩,⟨⟨(R u1 Z408 1),Z3853,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1320,(R Z5444 u36 36),Z1320,Z1320⟩,Z2231,Z3023⟩,⟨⟨Z671,(R Z4740 u76 76),Z671,Z671⟩,⟨(R u85 Z1490 85),Z5658,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u109 Z2424 109),Z3204⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z827,(R Z5010 u76 76),Z827,Z827⟩,⟨Z1593,(R Z5831 u39 39),Z1593,Z1593⟩,Z2734⟩,⟨⟨Z298,Z3637,Z298,Z298⟩,⟨(R u85 Z1166 85),Z5262,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R (R Z1971 u98 98) u104 104),Z2871⟩,⟨⟨Z480,(R Z4049 u76 76),Z480,Z480⟩,⟨Z1353,Z5502,Z1353,Z1353⟩,(R (R Z2268 u36 36) u42 42),Z3051⟩,⟨⟨Z718,(R Z4776 u39 39),Z718,Z718⟩,⟨Z1521,Z5720,Z1521,Z1521⟩,(R Z2485 u104 104),Z3244⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3386,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1007 84),Z5058,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1635,Z5870,Z1635,Z1635⟩,Z2776⟩,⟨⟨Z335,Z3726,Z335,Z335⟩,⟨(R u84 Z1219 84),(R Z5290 u39 39),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u113 Z2928 113)⟩,⟨⟨Z533,Z4388,Z533,Z533⟩,⟨Z1384,(R Z5542 u36 36),Z1384,Z1384⟩,(R u109 Z2317 109),Z3090⟩,⟨⟨Z757,Z4822,Z757,Z757⟩,⟨Z1537,Z5749,Z1537,Z1537⟩,(R u113 Z2509 113),Z3269⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3455,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1051 85),Z5133,(R u85 Z1051 85),(R u85 Z1051 85)⟩,Z1657,(R Z2811 u39 39)⟩,⟨⟨(R u40 Z357 40),Z3818,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1262,(R Z5363 u36 36),Z1262,Z1262⟩,(R u106 Z2181 106),(R u106 Z2982 106)⟩,⟨⟨(R Z563 u76 76),(R Z4572 u36 36),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1438 84),(R (R Z5609 u36 36) u39 39),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2359 109),Z3171⟩,⟨⟨Z780,(R (R Z4860 u36 36) u39 39),Z780,Z780⟩,⟨Z1556,(R Z5774 u36 36),Z1556,Z1556⟩,(R u113 Z2557 113),Z3286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3311,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z806,Z4897,Z806,Z806⟩,⟨Z1576,Z5811,Z1576,Z1576⟩,Z2675⟩,⟨⟨Z282,Z3603,Z282,Z282⟩,⟨Z1118,(R Z5227 u39 39),Z1118,Z1118⟩,(R u109 Z1905 109),Z2836⟩,⟨⟨(R u65 Z437 65),Z3857,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5456 u39 39),Z1324,Z1324⟩,(R Z2239 u99 99),Z3029⟩,⟨⟨Z688,(R Z4746 u76 76),Z688,Z688⟩,⟨Z1503,(R Z5671 u36 36),Z1503,Z1503⟩,(R u40 Z2453 40),Z3208⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3327,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u20 Z894 20),(R (R Z5016 u36 36) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1600,(R Z5835 u39 39),Z1600,Z1600⟩,Z2750⟩,⟨⟨Z308,Z3644,Z308,Z308⟩,⟨(R u85 Z1170 85),(R Z5268 u36 36),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R (R Z1976 u98 98) u104 104),(R Z2887 u104 104)⟩,⟨⟨(R Z484 u42 42),Z4148,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1368,Z5506,Z1368,Z1368⟩,Z2273,Z3058⟩,⟨⟨Z722,Z4787,Z722,Z722⟩,⟨Z1525,Z5724,Z1525,Z1525⟩,(R u49 Z2491 49),Z3254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1011 84),Z5077,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1642,Z5875,Z1642,Z1642⟩,Z2780⟩,⟨⟨Z343,Z3765,Z343,Z343⟩,⟨(R u84 Z1226 84),Z5305,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u113 Z2937 113)⟩,⟨⟨Z537,(R Z4524 u39 39),Z537,Z537⟩,⟨Z1388,Z5555,Z1388,Z1388⟩,(R u109 Z2321 109),Z3102⟩,⟨⟨Z761,Z4833,Z761,Z761⟩,⟨Z1541,(R Z5755 u36 36),Z1541,Z1541⟩,(R u113 Z2515 113),Z3273⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3471,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 (R Z1072 u81 81) 85),Z5144,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42),Z2817⟩,⟨⟨Z381,Z3823,Z381,Z381⟩,⟨(R Z1282 u81 81),Z5368,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u106 (R Z2186 u98 98) 106),Z2990⟩,⟨⟨Z572,(R Z4588 u36 36),Z572,Z572⟩,⟨Z1474,(R Z5626 u39 39),Z1474,Z1474⟩,(R u109 Z2363 109),Z3186⟩,⟨⟨Z784,(R Z4867 u36 36),Z784,Z784⟩,⟨Z1560,(R Z5780 u36 36),Z1560,Z1560⟩,(R u49 (R u35 Z2587 35) 49),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3315,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R Z4926 u76 76),Z813,Z813⟩,⟨Z1580,Z5815,Z1580,Z1580⟩,(R u113 Z2712 113)⟩,⟨⟨Z288,Z3609,Z288,Z288⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,Z1920,Z2840⟩,⟨⟨(R u65 Z446 65),Z3887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1331,(R (R Z5465 u36 36) u39 39),Z1331,Z1331⟩,Z2248,Z3038⟩,⟨⟨Z708,Z4759,Z708,Z708⟩,⟨Z1512,Z5701,Z1512,Z1512⟩,Z2468,Z3216⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R Z5025 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1604,Z5859,Z1604,Z1604⟩,Z2759⟩,⟨⟨(R Z324 u39 39),Z3651,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1175,(R Z5274 u36 36),Z1175,Z1175⟩,(R (R Z2025 u99 99) u104 104),(R Z2892 u104 104)⟩,⟨⟨(R u106 Z505 106),(R Z4216 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1374,Z5518,Z1374,Z1374⟩,(R u106 Z2280 106),Z3080⟩,⟨⟨Z730,Z4799,Z730,Z730⟩,⟨Z1529,(R Z5730 u39 39),Z1529,Z1529⟩,(R u49 Z2496 49),Z3259⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3420,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1015 84),Z5100,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1647,Z5880,Z1647,Z1647⟩,Z2784⟩,⟨⟨Z347,Z3773,Z347,Z347⟩,⟨Z1236,Z5309,Z1236,Z1236⟩,(R u109 (R u106 Z2116 106) 109),(R Z2967 u42 42)⟩,⟨⟨Z555,Z4544,Z555,Z555⟩,⟨Z1393,(R Z5565 u39 39),Z1393,Z1393⟩,(R u109 Z2325 109),(R u109 Z3137 109)⟩,⟨⟨Z770,Z4850,Z770,Z770⟩,⟨Z1547,(R Z5759 u36 36),Z1547,Z1547⟩,Z2522,Z3277⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3533,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1096,Z5161,Z1096,Z1096⟩,(R (R u34 (R Z1737 u33 33) 34) u42 42),Z2821⟩,⟨⟨Z393,Z3842,Z393,Z393⟩,⟨(R Z1287 u81 81),Z5372,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u35 Z2197 35),Z3002⟩,⟨⟨(R u109 Z648 109),(R Z4632 u39 39),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1479,Z5643,Z1479,Z1479⟩,(R u109 Z2410 109),Z3195⟩,⟨⟨Z791,Z4874,Z791,Z791⟩,⟨Z1564,(R Z5785 u36 36),Z1564,Z1564⟩,(R u113 Z2612 113),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,(R (R Z4971 u39 39) u76 76),Z823,Z823⟩,⟨Z1584,(R Z5827 u39 39),Z1584,Z1584⟩,(R u113 Z2719 113)⟩,⟨⟨Z294,Z3617,Z294,Z294⟩,⟨(R u85 Z1157 85),Z5254,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u40 Z1940 40),(R u40 Z2854 40)⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,⟨Z1336,(R Z5483 u39 39),Z1336,Z1336⟩,(R (R Z2263 u36 36) u42 42),Z3047⟩,⟨⟨Z712,Z4771,Z712,Z712⟩,⟨Z1516,(R Z5712 u36 36),Z1516,Z1516⟩,Z2480,Z3238⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨(R u84 Z969 84),(R Z5042 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1610,Z5866,Z1610,Z1610⟩,Z2772⟩,⟨⟨Z331,Z3692,Z331,Z331⟩,⟨(R u84 Z1209 84),Z5284,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u40 Z2044 40),(R u49 Z2908 49)⟩,⟨⟨Z518,Z4272,Z518,Z518⟩,⟨Z1380,(R Z5524 u39 39),Z1380,Z1380⟩,(R u109 Z2313 109),Z3084⟩,⟨⟨Z751,Z4809,Z751,Z751⟩,⟨Z1533,Z5745,Z1533,Z1533⟩,(R u49 (R Z2505 u33 33) 49),Z3263⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3427,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1019 84),(R Z5107 u39 39),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1653,Z5887,Z1653,Z1653⟩,Z2796⟩,⟨⟨Z351,Z3813,Z351,Z351⟩,⟨Z1257,Z5318,Z1257,Z1257⟩,(R u106 Z2172 106),(R Z2971 u42 42)⟩,⟨⟨(R Z559 u76 76),(R Z4556 u36 36),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1425 84),Z5603,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u45 Z2339 45),(R u109 Z3150 109)⟩,⟨⟨Z775,Z4856,Z775,Z775⟩,⟨Z1551,(R (R Z5764 u36 36) u39 39),Z1551,Z1551⟩,(R u113 Z2549 113),Z3281⟩⟩,⟨⟨⟨Z261,Z3557,Z261,Z261⟩,⟨(R u85 Z1105 85),Z5183,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R (R u35 (R Z1789 u33 33) 35) u36 36),Z2828⟩,⟨⟨(R Z403 u104 104),Z3848,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1298,(R Z5381 u36 36),Z1298,Z1298⟩,Z2218,Z3018⟩,⟨⟨(R u109 Z657 109),Z4688,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u85 Z1484 85),Z5648,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u109 Z2420 109),Z3199⟩,⟨⟨Z796,(R Z4879 u39 39),Z796,Z796⟩,⟨Z1568,(R Z5791 u39 39),Z1568,Z1568⟩,(R u84 Z2663 84),Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3308,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,Z4894,Z802,Z802⟩,⟨Z1573,Z5805,Z1573,Z1573⟩,(R u84 Z2672 84)⟩,⟨⟨Z272,Z3599,Z272,Z272⟩,⟨(R u85 Z1110 85),(R Z5214 u39 39),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R (R Z1869 u99 99) u104 104),Z2833⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5446 u39 39),Z1321,Z1321⟩,Z2234,Z3024⟩,⟨⟨Z682,(R Z4742 u76 76),Z682,Z682⟩,⟨(R u85 Z1491 85),(R (R Z5664 u36 36) u39 39),(R u85 Z1491 85),(R u85 Z1491 85)⟩,Z2433,Z3205⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3324,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z828 u76 76),(R (R Z5012 u36 36) u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1594,(R Z5832 u39 39),Z1594,Z1594⟩,Z2736⟩,⟨⟨Z299,Z3639,Z299,Z299⟩,⟨(R u85 Z1167 85),Z5263,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R (R Z1972 u98 98) u104 104),Z2875⟩,⟨⟨(R Z481 u42 42),(R Z4080 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1354,Z5503,Z1354,Z1354⟩,(R u106 Z2269 106),Z3052⟩,⟨⟨Z719,Z4779,Z719,Z719⟩,⟨Z1522,Z5721,Z1522,Z1522⟩,(R Z2486 u104 104),Z3246⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3388,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1008 84),Z5062,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1636,Z5871,Z1636,Z1636⟩,Z2777⟩,⟨⟨Z336,Z3727,Z336,Z336⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u40 (R (R Z2052 u36 36) u39 39) 40),(R u113 Z2930 113)⟩,⟨⟨Z534,(R Z4440 u39 39),Z534,Z534⟩,⟨Z1385,(R (R Z5543 u36 36) u39 39),Z1385,Z1385⟩,(R u109 Z2318 109),Z3094⟩,⟨⟨Z758,Z4824,Z758,Z758⟩,⟨Z1538,Z5750,Z1538,Z1538⟩,(R u113 Z2511 113),Z3270⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3456,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1063 85),(R Z5138 u36 36),(R u85 Z1063 85),(R u85 Z1063 85)⟩,Z1658,(R Z2812 u39 39)⟩,⟨⟨(R u40 Z362 40),Z3820,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1267,Z5364,Z1267,Z1267⟩,(R u106 (R Z2183 u98 98) 106),(R u106 Z2984 106)⟩,⟨⟨Z564,(R Z4576 u36 36),Z564,Z564⟩,⟨(R Z1443 u76 76),(R Z5612 u36 36),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u109 (R u106 Z2360 106) 109),Z3173⟩,⟨⟨Z781,(R Z4862 u36 36),Z781,Z781⟩,⟨Z1557,(R Z5775 u36 36),Z1557,Z1557⟩,(R Z2574 u98 98),Z3289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3312,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z807,Z4899,Z807,Z807⟩,⟨Z1577,Z5812,Z1577,Z1577⟩,Z2681⟩,⟨⟨Z284,Z3604,Z284,Z284⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,(R u109 Z1906 109),Z2837⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,Z5462,Z1326,Z1326⟩,(R Z2240 u99 99),Z3031⟩,⟨⟨Z695,Z4752,Z695,Z695⟩,⟨Z1504,(R Z5682 u39 39),Z1504,Z1504⟩,Z2454,Z3209⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3328,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z920 84),(R (R Z5017 u36 36) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1601,(R Z5836 u39 39),Z1601,Z1601⟩,Z2755⟩,⟨⟨Z321,Z3645,Z321,Z321⟩,⟨(R u85 Z1171 85),(R (R Z5269 u36 36) u39 39),(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2019,(R Z2889 u104 104)⟩,⟨⟨(R Z485 u42 42),(R Z4152 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1370,Z5508,Z1370,Z1370⟩,Z2274,Z3064⟩,⟨⟨Z723,Z4788,Z723,Z723⟩,⟨Z1526,(R Z5727 u39 39),Z1526,Z1526⟩,(R u49 Z2492 49),Z3255⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3415,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1012 84),(R Z5078 u36 36),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1644,Z5876,Z1644,Z1644⟩,Z2781⟩,⟨⟨Z344,Z3767,Z344,Z344⟩,⟨(R u84 Z1227 84),Z5306,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u40 (R Z2056 u36 36) 40),(R u113 Z2939 113)⟩,⟨⟨Z538,Z4532,Z538,Z538⟩,⟨Z1389,Z5557,Z1389,Z1389⟩,(R u109 Z2322 109),Z3103⟩,⟨⟨Z764,Z4837,Z764,Z764⟩,⟨Z1542,(R Z5756 u36 36),Z1542,Z1542⟩,(R u113 Z2516 113),Z3274⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3472,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 (R Z1074 u81 81) 85),Z5147,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u42 42),Z2818⟩,⟨⟨Z382,Z3824,Z382,Z382⟩,⟨(R Z1283 u81 81),Z5369,(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u106 (R Z2187 u98 98) 106),(R u106 Z2991 106)⟩,⟨⟨Z578,(R Z4589 u39 39),Z578,Z578⟩,⟨(R u85 Z1475 85),(R Z5627 u39 39),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u109 Z2364 109),Z3189⟩,⟨⟨Z785,(R Z4868 u39 39),Z785,Z785⟩,⟨Z1561,(R Z5781 u36 36),Z1561,Z1561⟩,(R u49 (R u35 Z2589 35) 49),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z817,(R (R Z4927 u36 36) u76 76),Z817,Z817⟩,⟨Z1581,Z5816,Z1581,Z1581⟩,(R u113 Z2713 113)⟩,⟨⟨Z289,Z3610,Z289,Z289⟩,⟨Z1129,Z5243,Z1129,Z1129⟩,Z1924,Z2842⟩,⟨⟨(R u65 Z449 65),Z3890,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,(R Z5468 u36 36),Z1333,Z1333⟩,Z2249,Z3044⟩,⟨⟨Z709,(R Z4760 u39 39),Z709,Z709⟩,⟨Z1513,Z5704,Z1513,Z1513⟩,Z2473,Z3218⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z5028 u76 76),Z936,Z936⟩,⟨Z1605,Z5863,Z1605,Z1605⟩,Z2760⟩,⟨⟨(R Z325 u39 39),Z3689,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1180,(R Z5276 u36 36),Z1180,Z1180⟩,(R (R Z2026 u99 99) u104 104),Z2893⟩,⟨⟨(R Z506 u76 76),(R Z4224 u39 39),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1377,Z5519,Z1377,Z1377⟩,(R u106 Z2282 106),Z3081⟩,⟨⟨Z732,Z4802,Z732,Z732⟩,⟨Z1530,(R Z5731 u39 39),Z1530,Z1530⟩,(R u49 Z2498 49),Z3260⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3422,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z5101,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1648,Z5881,Z1648,Z1648⟩,Z2785⟩,⟨⟨Z348,Z3774,Z348,Z348⟩,⟨Z1241,Z5311,Z1241,Z1241⟩,(R u109 Z2121 109),Z2968⟩,⟨⟨Z556,Z4548,Z556,Z556⟩,⟨(R u20 Z1411 20),Z5577,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u109 Z2326 109),(R u109 Z3141 109)⟩,⟨⟨Z771,(R Z4851 u39 39),Z771,Z771⟩,⟨Z1548,(R Z5760 u36 36),Z1548,Z1548⟩,(R u49 Z2527 49),Z3278⟩⟩,⟨⟨⟨Z247,Z3540,Z247,Z247⟩,⟨(R Z1100 u21 21),Z5164,(R Z1100 u21 21),(R Z1100 u21 21)⟩,(R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39),Z2822⟩,⟨⟨Z400,Z3843,Z400,Z400⟩,⟨Z1288,(R Z5373 u36 36),Z1288,Z1288⟩,(R u35 Z2198 35),Z3005⟩,⟨⟨(R u109 Z651 109),(R Z4636 u39 39),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1480,Z5644,Z1480,Z1480⟩,(R u109 Z2411 109),Z3196⟩,⟨⟨Z793,Z4875,Z793,Z793⟩,⟨Z1565,(R Z5786 u36 36),Z1565,Z1565⟩,(R u113 Z2614 113),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z824 u76 76),(R Z4989 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1589,(R Z5828 u39 39),Z1589,Z1589⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z295,Z3632,Z295,Z295⟩,⟨(R u85 Z1158 85),(R Z5258 u36 36),(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u34 Z1943 34),Z2867⟩,⟨⟨Z460,(R Z4017 u39 39),Z460,Z460⟩,⟨Z1337,(R Z5484 u39 39),Z1337,Z1337⟩,(R (R Z2264 u36 36) u42 42),Z3048⟩,⟨⟨Z714,Z4773,Z714,Z714⟩,⟨Z1518,(R Z5715 u36 36),Z1518,Z1518⟩,(R Z2482 u104 104),Z3241⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z970 84),(R Z5047 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1616,Z5867,Z1616,Z1616⟩,Z2773⟩,⟨⟨Z332,Z3694,Z332,Z332⟩,⟨(R u84 Z1213 84),(R Z5286 u39 39),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u40 Z2045 40),(R u113 Z2921 113)⟩,⟨⟨Z519,Z4308,Z519,Z519⟩,⟨Z1381,Z5527,Z1381,Z1381⟩,(R u109 Z2314 109),Z3085⟩,⟨⟨Z752,Z4812,Z752,Z752⟩,⟨Z1534,Z5746,Z1534,Z1534⟩,(R u113 Z2506 113),Z3264⟩⟩,⟨⟨⟨Z194,Z3428,Z194,Z194⟩,⟨(R u84 Z1020 84),Z5110,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1654,Z5888,Z1654,Z1654⟩,(R Z2808 u39 39)⟩,⟨⟨Z352,Z3814,Z352,Z352⟩,⟨Z1259,(R Z5319 u39 39),Z1259,Z1259⟩,(R u106 Z2174 106),(R Z2972 u42 42)⟩,⟨⟨(R Z560 u76 76),(R (R Z4557 u36 36) u39 39),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1429 84),Z5605,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 (R u106 Z2356 106) 109),Z3153⟩,⟨⟨Z776,Z4857,Z776,Z776⟩,⟨Z1552,(R (R Z5765 u36 36) u39 39),Z1552,Z1552⟩,(R u113 Z2550 113),Z3282⟩⟩,⟨⟨⟨Z268,Z3559,Z268,Z268⟩,⟨(R u85 Z1106 85),Z5189,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R (R u35 (R Z1791 u33 33) 35) u39 39),Z2829⟩,⟨⟨(R Z404 u104 104),Z3849,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1307,Z5386,Z1307,Z1307⟩,Z2221,Z3020⟩,⟨⟨(R u109 Z659 109),Z4700,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1486,Z5649,Z1486,Z1486⟩,(R u109 Z2421 109),Z3201⟩,⟨⟨Z798,(R Z4880 u39 39),Z798,Z798⟩,⟨Z1569,(R Z5792 u39 39),Z1569,Z1569⟩,(R u84 Z2664 84),Z3304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
