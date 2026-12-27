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
private def s507338 : Store4 := (node (node (node (node (node (lf 57349) (lf 7121298999747529801888) (lf 141304224719037) (lf 57349)) (node (lf 12013756563) (lf 14832836757) (lf 3178813) (lf 12013756563)) (node (lf 8191210140627843104918) (lf 1153045214564942040) (lf 9298059812248247402512) (lf 8191210140627843104918)) (node (lf 134702591025331) (lf 1990771) (lf 8265105227498765598796) (lf 134702591025331))) (node (node (lf 4630683653) (lf 15369576645) (lf 2105473) (lf 4630683653)) (node (lf 84023517546408279848181778) (lf 135804653084887) (lf 3211601) (lf 84023517546408279848181778)) (node (lf 417827) (lf 7852564549) (lf 1080987063388209176) (lf 417827)) (node (lf 135802102669463) (lf 9298276040563618513076) (lf 1998964) (lf 135802102669463))) (node (node (lf 13490069641) (lf 13691871426) (lf 9482770506747171569856) (lf 13490069641)) (node (lf 48930482233367) (lf 16711950553) (lf 3162487) (lf 48930482233367)) (node (lf 8560118009300832780424) (lf 1892519) (lf 9371765743541136310324) (lf 8560118009300832780424)) (node (lf 12819341491) (lf 9372063017957968232630) (lf 12819341491) (lf 12819341491))) (node (node (lf 1179782) (lf 925793) (lf 3277077) (lf 1179782)) (node (lf 103914386137229) (lf 15101304989) (lf 963880284506996808) (lf 103914386137229)) (node (lf 16174817457) (lf 16980517101) (lf 9150485886046581620800) (lf 16174817457)) (node (lf 1548469) (lf 136905641107641) (lf 1548469) (lf 1548469)))) (node (node (node (lf 90119) (lf 9445602264933327044768) (lf 9445872513899808129212) (lf 90119)) (node (lf 29139004497941) (lf 16443482309) (lf 3326269) (lf 29139004497941)) (node (lf 87045020344130017658339344) (lf 942181) (lf 9150593946049359642640) (lf 87045020344130017658339344)) (node (lf 134702322573461) (lf 16577896691) (lf 9372063005305799114848) (lf 134702322573461))) (node (node (lf 13221601413) (lf 1646665) (lf 70927023808577) (lf 13221601413)) (node (lf 100615985488019) (lf 1108004270019068054) (lf 3318163) (lf 100615985488019)) (node (lf 126456052375686) (lf 16443613413) (lf 7379562406379015110684) (lf 126456052375686)) (node (lf 135801968418983) (lf 113039213253971786519461942) (lf 135801968418983) (lf 135801968418983))) (node (node (lf 9887797105876965343236) (lf 7315496973) (lf 3285391) (lf 9887797105876965343236)) (node (lf 10671579283) (lf 1810635) (lf 3277175) (lf 10671579283)) (node (lf 1351821) (lf 16712016101) (lf 8855446060660679245876) (lf 1351821)) (node (lf 1466523) (lf 2039929) (lf 1466523) (lf 1466523))) (node (node (lf 2214731789) (lf 6510157841) (lf 3211543) (lf 2214731789)) (node (lf 8117414157133615939724) (lf 16980353229) (lf 1135017070347386952) (lf 8117414157133615939724)) (node (lf 92487031301390908245950482) (lf 17047617766) (lf 8855446067257749012544) (lf 92487031301390908245950482)) (node (lf 35738356211759) (lf 9187586568371679461560) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 1106053) (lf 1728707) (lf 70927023792191) (lf 1106053)) (node (lf 10182836929063844724740) (lf 1098999269854691524) (lf 3227973) (lf 10182836929063844724740)) (node (lf 88521357631633) (lf 1892581) (lf 918821190502694936) (lf 88521357631633)) (node (lf 9002857885867424645268) (lf 16846315699) (lf 1228822) (lf 9002857885867424645268))) (node (node (lf 1105927) (lf 5973286981) (lf 70926889590897) (lf 1105927)) (node (lf 819742003734659206) (lf 12691900407449987498056) (lf 3309933) (lf 819742003734659206)) (node (lf 1351817) (lf 16443547813) (lf 8855446047466539712540) (lf 1351817)) (node (lf 9076653869361651826838) (lf 136905775538391) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 112709673787525) (lf 130305886822541) (lf 3195149) (lf 112709673787525)) (node (lf 33537319477269) (lf 1827019) (lf 878307490117713936) (lf 33537319477269)) (node (lf 1941645) (lf 9150666052579048063176) (lf 9371810780636921724982) (lf 1941645)) (node (lf 1423172670715232284) (lf 70926621122649) (lf 1423172670715232284) (lf 1423172670715232284))) (node (node (lf 1204243) (lf 14430134419) (lf 3178785) (lf 1204243)) (node (lf 34636831121431) (lf 17114587295) (lf 1008885487810838544) (lf 34636831121431)) (node (lf 100617462112403) (lf 1974385) (lf 9150666030031676768320) (lf 100617462112403)) (node (lf 1581121) (lf 2072827) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1597587) (lf 11953940561512800755716) (lf 17114816759) (lf 1597587)) (node (lf 1237015) (lf 7986683991) (lf 3162439) (lf 1237015)) (node (lf 1008894837821505680) (lf 133056343867586) (lf 1135012667535654936) (lf 1008894837821505680)) (node (lf 65424633258007) (lf 13724918087124272316468) (lf 1556542) (lf 65424633258007))) (node (node (lf 1368199) (lf 118760746287240) (lf 141304358772929) (lf 1368199)) (node (lf 963870386419851398) (lf 15101272279) (lf 3195253) (lf 963870386419851398)) (node (lf 1908913) (lf 974951) (lf 8264961099116549947444) (lf 1908913)) (node (lf 12953526453) (lf 140204310192311) (lf 12953526453) (lf 12953526453))) (node (node (lf 918820095555379332) (lf 794701) (lf 3326221) (lf 918820095555379332)) (node (lf 103914654638229) (lf 2056395) (lf 918841539252813888) (lf 103914654638229)) (node (lf 1062952877964951692) (lf 13429788191944845590604) (lf 8855446061760190873654) (lf 1062952877964951692)) (node (lf 1423205656064065564) (lf 141303956299993) (lf 1423205656064065564) (lf 1423205656064065564))) (node (node (lf 10134659219) (lf 14161584277) (lf 3162419) (lf 10134659219)) (node (lf 14966595743) (lf 6510288929) (lf 9297978747454954586128) (lf 14966595743)) (node (lf 64325524299827) (lf 17248952553) (lf 9298122893429356281928) (lf 64325524299827)) (node (lf 70922862567457) (lf 70926889558077) (lf 70922862567457) (lf 70922862567457))))) (node (node (node (node (lf 90117) (lf 9445602264933595545776) (lf 139104664527037) (lf 90117)) (node (lf 14161436819) (lf 16443449541) (lf 3244349) (lf 14161436819)) (node (lf 1318945) (lf 1013431976714764448) (lf 7896125277042280857616) (lf 1318945)) (node (lf 103915996995733) (lf 7986913395) (lf 8855401037858544992332) (lf 103915996995733))) (node (node (lf 10000343173) (lf 13758931077) (lf 70927023841345) (lf 10000343173)) (node (lf 84023517546404981246148614) (lf 135804250415255) (lf 3178841) (lf 84023517546404981246148614)) (node (lf 1351813) (lf 15906709733) (lf 1117015860944044056) (lf 1351813)) (node (lf 105015642841239) (lf 2023543) (lf 2015350) (lf 105015642841239))) (node (node (lf 1155085) (lf 1679437) (lf 9482761497348356702400) (lf 1155085)) (node (lf 48930482233365) (lf 16711885001) (lf 3211639) (lf 48930482233365)) (node (lf 1548465) (lf 16712016103) (lf 9298023803242437673012) (lf 1548465)) (node (lf 1564861) (lf 9150697582724241866934) (lf 1564861) (lf 1564861))) (node (node (lf 1294480) (lf 794641) (lf 3293461) (lf 1294480)) (node (lf 6936696433977169445004) (lf 1810637) (lf 1008916280780783688) (lf 6936696433977169445004)) (node (lf 1466419) (lf 16980484301) (lf 9298059838636526469184) (lf 1466419)) (node (lf 1548445) (lf 141303956185305) (lf 1548445) (lf 1548445)))) (node (node (node (lf 155655) (lf 9445602263833815416992) (lf 9335178535360133824700) (lf 155655)) (node (lf 83417800140907063963435012) (lf 14832672917) (lf 3350935) (lf 83417800140907063963435012)) (node (lf 87046201075363972919820312) (lf 876647) (lf 9298167898639304491024) (lf 87046201075363972919820312)) (node (lf 6936804533563976614036) (lf 16443662515) (lf 9372063014101892137072) (lf 6936804533563976614036))) (node (node (lf 11074183301) (lf 598085) (lf 70927023743073) (lf 11074183301)) (node (lf 118208171532435) (lf 1108007568621101206) (lf 3178861) (lf 118208171532435)) (node (lf 1515687) (lf 15906676933) (lf 7527136358968959959068) (lf 1515687)) (node (lf 135801968418967) (lf 113038991888536552793096246) (lf 135801968418967) (lf 135801968418967))) (node (node (lf 9887797112474236461066) (lf 59928551661581) (lf 3318163) (lf 9887797112474236461066)) (node (lf 1302683) (lf 2056413) (lf 3187075) (lf 1302683)) (node (lf 1941669) (lf 15638241481) (lf 8265006136212335362102) (lf 1941669)) (node (lf 2056371) (lf 70926621139061) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 12396716473472743178256) (lf 3277079) (lf 10805715085)) (node (lf 8117414155484147122316) (lf 15101321431) (lf 1144024269602144328) (lf 8117414155484147122316)) (node (lf 11289920812058490978322) (lf 1966310) (lf 9150593972437638709312) (lf 11289920812058490978322)) (node (lf 69823350956087) (lf 9445854497302006923448) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 1204357) (lf 1613893) (lf 17249067255) (lf 1204357)) (node (lf 10182836931262867980292) (lf 990910679371776148) (lf 3260741) (lf 10182836931262867980292)) (node (lf 106113677910173) (lf 1990885) (lf 1008893184392282136) (lf 106113677910173)) (node (lf 1499191) (lf 2007157) (lf 1310752) (lf 1499191))) (node (node (lf 188423) (lf 128107668906181) (lf 70926621089889) (lf 188423)) (node (lf 963857191810515078) (lf 12691792317210438467608) (lf 3342701) (lf 963857191810515078)) (node (lf 1908901) (lf 15369543845) (lf 8265006123018195828766) (lf 1908901)) (node (lf 9076653868811560468630) (lf 140204444672183) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 112710479126669) (lf 1062970472097464516) (lf 3244301) (lf 112710479126669)) (node (lf 33537319477261) (lf 2056415) (lf 107215269134360) (lf 33537319477261)) (node (lf 15906250893) (lf 1941613) (lf 8265042165009354391606) (lf 15906250893)) (node (lf 1423205656265465908) (lf 141303956300021) (lf 1423205656265465908) (lf 1423205656265465908))) (node (node (lf 1543675923) (lf 14564352197) (lf 3211553) (lf 1543675923)) (node (lf 10805829787) (lf 1144037465621446814) (lf 8264952072126085890064) (lf 10805829787)) (node (lf 1089971177462849682) (lf 8657969261) (lf 9298239982621621616704) (lf 1089971177462849682)) (node (lf 35738356260897) (lf 2089211) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 106662426886276) (lf 1459221259681832964) (lf 17114783967) (lf 106662426886276)) (node (lf 47832447000599) (lf 5973401623) (lf 3211591) (lf 47832447000599)) (node (lf 1008911880453079196) (lf 1876069) (lf 963880277192015896) (lf 1008911880453079196)) (node (lf 65425170161687) (lf 13724936101522781798452) (lf 1605700) (lf 65425170161687))) (node (node (lf 11208417415) (lf 127556839309448) (lf 141304224751857) (lf 11208417415)) (node (lf 7896026205551422750854) (lf 14564384969) (lf 3228021) (lf 7896026205551422750854)) (node (lf 1515657) (lf 1908967) (lf 8855256909476329340980) (lf 1515657)) (node (lf 16711622837) (lf 135805189939383) (lf 16711622837) (lf 16711622837))) (node (node (lf 10671497351) (lf 925773) (lf 3178773) (lf 10671497351)) (node (lf 121506840682645) (lf 9224371956932425629850) (lf 1008913531800387648) (lf 121506840682645)) (node (lf 1581233) (lf 13429788193594314358860) (lf 9150593966940080570422) (lf 1581233)) (node (lf 11658900736126696718364) (lf 136905775456473) (lf 11658900736126696718364) (lf 11658900736126696718364))) (node (node (lf 12013707411) (lf 16443400341) (lf 3195187) (lf 12013707411)) (node (lf 10671579287) (lf 70925010280481) (lf 8265006115321614434320) (lf 10671579287)) (node (lf 64324987412501) (lf 17248952497) (lf 8855446071655795523656) (lf 64324987412501)) (node (lf 141300197744829) (lf 70926889492541) (lf 141300197744829) (lf 141300197744829))))) (node (node (node (node (lf 155653) (lf 9445602264933595545760) (lf 9445872513900345131196) (lf 155653)) (node (lf 7748434236364146507923) (lf 14564237461) (lf 3277117) (lf 7748434236364146507923)) (node (lf 53328528777241) (lf 1153045214430691488) (lf 8265105194513416765456) (lf 53328528777241)) (node (lf 99517816152213) (lf 7852679219) (lf 9150666047623862812768) (lf 99517816152213))) (node (node (lf 13221568645) (lf 8412634141899923931268) (lf 70927023808625) (lf 13221568645)) (node (lf 84023517546408279848181766) (lf 135804653068439) (lf 3211609) (lf 84023517546408279848181766)) (node (lf 1876133) (lf 16443580645) (lf 6715425576528734748700) (lf 1876133)) (node (lf 135802505322675) (lf 113039213253971786519593046) (lf 2097280) (lf 135802505322675))) (node (node (lf 42333143932939) (lf 7315497029) (lf 3187075) (lf 42333143932939)) (node (lf 10671595675) (lf 1117015867454570696) (lf 3228023) (lf 10671595675)) (node (lf 1450125) (lf 15638257865) (lf 9298059832039456702516) (lf 1450125)) (node (lf 1548467) (lf 9372063017957162926262) (lf 1548467) (lf 1548467))) (node (node (lf 1294470) (lf 925713) (lf 3326229) (lf 1294470)) (node (lf 8117288054694580748428) (lf 2072797) (lf 1080973874818842696) (lf 8117288054694580748428)) (node (lf 11289650596080848748562) (lf 1135039063399366860) (lf 8265060184905422045248) (lf 11289650596080848748562)) (node (lf 2072765) (lf 9445854497302812360920) (lf 2072765) (lf 2072765)))) (node (node (node (lf 155659) (lf 1614019) (lf 9445872510601273245884) (lf 155659)) (node (lf 10182728842672787832836) (lf 16443482261) (lf 3178821) (lf 10182728842672787832836)) (node (lf 87046201075363972919820304) (lf 942183) (lf 864776894657298456) (lf 87046201075363972919820304)) (node (lf 9002839869819446395028) (lf 16846348531) (lf 1146892) (lf 9002839869819446395028))) (node (node (lf 13221666949) (lf 5973286981) (lf 70927023743041) (lf 13221666949)) (node (lf 118208171532423) (lf 1108007568553951382) (lf 3244397) (lf 118208171532423)) (node (lf 1450149) (lf 15906676901) (lf 8265006121918684200988) (lf 1450149)) (node (lf 135801968320663) (lf 113039213253971785714155574) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 9887797112474035109892) (lf 112713566560397) (lf 3350935) (lf 9887797112474035109892)) (node (lf 1286173) (lf 1810587) (lf 3219847) (lf 1286173)) (node (lf 1548429) (lf 16175145161) (lf 9150449851752004452406) (lf 1548429)) (node (lf 1126004373065187482) (lf 66528440393817) (lf 1126004373065187482) (lf 1126004373065187482))) (node (node (lf 88520417976457) (lf 1761491) (lf 3293463) (lf 88520417976457)) (node (lf 8117414157133615890572) (lf 17114587351) (lf 1135024766928781398) (lf 8117414157133615890572)) (node (lf 11289920813158002606098) (lf 2081008) (lf 9298167925027583557696) (lf 11289920813158002606098)) (node (lf 69823350956079) (lf 9445854496202495295672) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 1204359) (lf 1459221259950293061) (lf 141304358953151) (lf 1204359)) (node (lf 10182836931263069331460) (lf 1098999269854691476) (lf 3293509) (lf 10182836931263069331460)) (node (lf 106113677910161) (lf 1990887) (lf 1008905279020367896) (lf 106113677910161)) (node (lf 34638307680279) (lf 68727597867061) (lf 1458226) (lf 34638307680279))) (node (node (lf 1122439) (lf 119310502109321) (lf 70926620958785) (lf 1122439)) (node (lf 963870386419851410) (lf 12691900403601495359512) (lf 3285391) (lf 963870386419851410)) (node (lf 1515697) (lf 9003074085041038983332) (lf 819754091852234798) (lf 1515697)) (node (lf 12953526455) (lf 136905775440087) (lf 12953526455) (lf 12953526455))) (node (node (lf 13758505101) (lf 1062962225558880396) (lf 3260685) (lf 13758505101)) (node (lf 33537050976269) (lf 1826971) (lf 878307490923020316) (lf 33537050976269)) (node (lf 15906152589) (lf 13429788193594314408036) (lf 9298059833138968330294) (lf 15906152589)) (node (lf 11658900736126696718364) (lf 136905775554793) (lf 11658900736126696718364) (lf 11658900736126696718364))) (node (node (lf 3422724115) (lf 16443449555) (lf 3244321) (lf 3422724115)) (node (lf 10805829783) (lf 1843297) (lf 9297969740255699828752) (lf 10805829783)) (node (lf 1482805) (lf 17248952557) (lf 9298276011418640646208) (lf 1482805)) (node (lf 70922862583869) (lf 2072701) (lf 70922862583869) (lf 70922862583869)))) (node (node (node (lf 1409392645) (lf 1459221259950268420) (lf 17114783935) (lf 1409392645)) (node (lf 84022336846697872777953286) (lf 7986667543) (lf 3260743) (lf 84022336846697872777953286)) (node (lf 1008911880453079184) (lf 7852630117) (lf 1008916274136809496) (lf 1008911880453079184)) (node (lf 101717107957911) (lf 13724936103172250566708) (lf 1769560) (lf 101717107957911))) (node (node (lf 13490004103) (lf 127557845983368) (lf 141303956250849) (lf 13490004103)) (node (lf 18143619768341) (lf 16711885015) (lf 3277173) (lf 18143619768341)) (node (lf 1908921) (lf 16577798375) (lf 9150404814656219037748) (lf 1908921)) (node (lf 16711688377) (lf 9372063017957968363734) (lf 16711688377) (lf 16711688377))) (node (node (lf 10604380294) (lf 630801) (lf 3195157) (lf 10604380294)) (node (lf 103914654638221) (lf 1843421) (lf 1135014321366990912) (lf 103914654638221)) (node (lf 1450129) (lf 139104396091621) (lf 7527172407557188288576) (lf 1450129)) (node (lf 1581245) (lf 136905775325369) (lf 1581245) (lf 1581245))) (node (node (lf 10403111059) (lf 14832836805) (lf 3277107) (lf 10403111059)) (node (lf 12819095703) (lf 8657838113) (lf 8855301925681393827856) (lf 12819095703)) (node (lf 64325524299797) (lf 141303419347177) (lf 9298167929425630068808) (lf 64325524299797)) (node (lf 106115557171361) (lf 68727329366077) (lf 106115557171361) (lf 106115557171361))))) (node (node (node (node (lf 286725) (lf 9445602264933595480224) (lf 9445872513900345000124) (lf 286725)) (node (lf 1220629) (lf 16443449493) (lf 3309885) (lf 1220629)) (node (lf 53328528744465) (lf 843877) (lf 8855401004873196158992) (lf 53328528744465)) (node (lf 134702322573477) (lf 7986896947) (lf 9372026976508780085344) (lf 134702322573477))) (node (node (lf 10000375941) (lf 1468229559387750406) (lf 70927023808609) (lf 10000375941)) (node (lf 84023517546408279781031942) (lf 999917878962176150) (lf 3293529) (lf 84023517546408279781031942)) (node (lf 15369412773) (lf 15638241477) (lf 9297969746852769595420) (lf 15369412773)) (node (lf 100617327796375) (lf 113039213253971786519593014) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 9887580933094851559428) (lf 5167947789) (lf 3260675) (lf 9887580933094851559428)) (node (lf 1286299) (lf 1827037) (lf 3252619) (lf 1286299)) (node (lf 1941681) (lf 16175145189) (lf 9298077846437966217268) (lf 1941681)) (node (lf 1564851) (lf 9372058511608756486326) (lf 1564851) (lf 1564851))) (node (node (lf 1187857) (lf 5167980561) (lf 3162391) (lf 1187857)) (node (lf 8117414157133615939732) (lf 1810589) (lf 1117002671837872200) (lf 8117414157133615939732)) (node (lf 11289920813158069854242) (lf 17047617766) (lf 8855355995265201438784) (lf 11289920813158069854242)) (node (lf 1564735) (lf 9445854497302812229816) (lf 1564735) (lf 1564735)))) (node (node (node (lf 9518673074317735018500) (lf 1663171) (lf 2089087) (lf 9518673074317735018500)) (node (lf 10182836931263069331474) (lf 16443285653) (lf 3195205) (lf 10182836931263069331474)) (node (lf 87046201075363972785569808) (lf 942187) (lf 963856087935844376) (lf 87046201075363972785569808)) (node (lf 9002857884217955877012) (lf 16577880243) (lf 1212436) (lf 9002857884217955877012))) (node (node (lf 13221798021) (lf 729161) (lf 70927023611969) (lf 13221798021)) (node (lf 118209782210711) (lf 1777753) (lf 3260781) (lf 118209782210711)) (node (lf 1515685) (lf 16443547845) (lf 7896107269240841109532) (lf 1515685)) (node (lf 9076653869361651925142) (lf 113039213249465437307715638) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 9887797112474236461060) (lf 121509793800333) (lf 3178765) (lf 9887797112474236461060)) (node (lf 18143888187405) (lf 1827027) (lf 3244417) (lf 18143888187405)) (node (lf 1941693) (lf 16712016073) (lf 9298023804341949300790) (lf 1941693)) (node (lf 1548349) (lf 70926621139033) (lf 1548349) (lf 1548349))) (node (node (lf 792721505079361672) (lf 1728659) (lf 3326231) (lf 792721505079361672)) (node (lf 1302559) (lf 14967038111) (lf 702640708586242064) (lf 1302559)) (node (lf 12282405043) (lf 2080998) (lf 9371954901322555981888) (lf 12282405043)) (node (lf 69823216607263) (lf 17114833147) (lf 69823216607263) (lf 69823216607263)))) (node (node (node (lf 1597575) (lf 1459208065542299652) (lf 17249067199) (lf 1597575)) (node (lf 810733704834072708) (lf 1761367) (lf 3342661) (lf 810733704834072708)) (node (lf 123705863954577) (lf 1892547) (lf 1008906378532012056) (lf 123705863954577)) (node (lf 65425170161715) (lf 13724936103172250681444) (lf 1540156) (lf 65425170161715))) (node (node (lf 1237127) (lf 127557845983428) (lf 116061638510497148659695680) (lf 1237127)) (node (lf 963870385950048390) (lf 103972048137830297584074776) (lf 3178869) (lf 963870385950048390)) (node (lf 1450121) (lf 1892455) (lf 918844280247222318) (lf 1450121)) (node (lf 16711622839) (lf 136905775308983) (lf 16711622839) (lf 16711622839))) (node (node (lf 13758603405) (lf 1062970472097415308) (lf 3293453) (lf 13758603405)) (node (lf 88521223348365) (lf 2056403) (lf 900827140743299136) (lf 88521223348365)) (node (lf 15906349197) (lf 13429734148749317144652) (lf 9298077847537477845046) (lf 15906349197)) (node (lf 1423205656265465884) (lf 136905775554777) (lf 1423205656265465884) (lf 1423205656265465884))) (node (node (lf 3422740499) (lf 16443400389) (lf 3326241) (lf 3422740499)) (node (lf 12819112095) (lf 8657838169) (lf 8264961079325340647440) (lf 12819112095)) (node (lf 33538661834773) (lf 16175177905) (lf 9371864833728054919240) (lf 33538661834773)) (node (lf 70922862583841) (lf 70926889558125) (lf 70922862583841) (lf 70922862583841)))) (node (node (node (lf 4630618117) (lf 13758963909) (lf 9445881521099733975230) (lf 4630618117)) (node (lf 84023517438318590189256710) (lf 135804250415315) (lf 3342663) (lf 84023517438318590189256710)) (node (lf 1008911880453062800) (lf 7315693637) (lf 1135017065582231576) (lf 1008911880453062800)) (node (lf 135802102669491) (lf 16712114405) (lf 1933420) (lf 135802102669491))) (node (node (lf 9731907717) (lf 1044953874296242312) (lf 9482770506747171700960) (lf 9731907717)) (node (lf 48929945346069) (lf 15101272265) (lf 3342709) (lf 48929945346069)) (node (lf 1908873) (lf 2023655) (lf 9297978767246163886132) (lf 1908873)) (node (lf 1116998273120780468) (lf 9372063017957968363702) (lf 1116998273120780468) (lf 1116998273120780468))) (node (node (lf 10604380294) (lf 794697) (lf 3227925) (lf 10604380294)) (node (lf 121506840682637) (lf 16980386013) (lf 918844288233209928) (lf 121506840682637)) (node (lf 1974449) (lf 132507057823949) (lf 8265042170506912530496) (lf 1974449)) (node (lf 16980123837) (lf 141303956283609) (lf 16980123837) (lf 16980123837))) (node (node (lf 12013723795) (lf 16443482329) (lf 3309875) (lf 12013723795)) (node (lf 14966579351) (lf 141302345441441) (lf 9298023783451228373008) (lf 14966579351)) (node (lf 101716973740181) (lf 1153054011597586608) (lf 9298276015816687157320) (lf 101716973740181)) (node (lf 141300197728417) (lf 141304224719085) (lf 141300197728417) (lf 141300197728417))))))
set_option maxRecDepth 524288 in
private def p507338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c1a98254855302641d182af055110362108393039e0d4c206440988420d4c0e78408852b0abc04383930529102e1a981cf0726102a08ac1150b2501be021810300dd01b62c9806d0b19015602a858c81d3010c0e7810301d103ae0438043039e03aa073c1cf010e040c07341cd83ce073c0b181cc8b9716942e5859e85870b0c2ce42778b4209dc2cd427f8b4209fc2ce42898b420a242cd428d8b1e0a342d042738b3a09cc2cd427d8b3a09f42cd428b8b1e0a2c2cd427b8b1e09ec2d042798b1e09e42cd42818b1e0a042ce42918726084c1578290850f163c2d082870b3909d62d082750b390886110859a850716842ce82830b350c5618a85a287730ee42d143bb8776168a1d9c3b30b4506862d181a10b2106be1d1809902c6079c0d745878b0e168a0d9c09903ce0e8c0b181b282df05bc2ca41a38b3216440d1859481ef166407b85928363079c1d180990361062e0b181cf010e062a0c6c0870726058c0c64097812e163a220c4410b490e861d085a086c30d842cf436386c6167a0a5c14b0b3d051e0a3859e8287050c2cb4145828a16320a9c59f02a616320a4c1490b1905562c681550b3d03b6076859e830b16540c2858e831316542c781890b41061e2d081870b2905fe2c7817f0b29063e0b18087039e0e4c0c74191839e021c1c9819083c307842cb417182e216520fec59303fa165a06bc5930b1e035c2c6406b8b2601ac2c641118222164a06ec5970b1a03742c940d98b2e03642c740b181621642059c0b30b210fa6157839307460fa211ec2af047908ee109823a866b0e4c1a98213066908de1578213046d08fe1578213047d16d62d085b50b3516ee2dd859a844b08942cd433d867a168a19fc33f0b450e262d083890b4506ae0d585a2871f0e3c2d1441d8b4610742cc45c78b46171c2ca42a38b22168c151859c87af16841eb85a2833b16440ce8594834b168c2cc81a50b2907060e085968307060c2c7407b80f6163a05dc5990b2202ec2ca436586ca167a10fc21f0b35093e2cd824f0b19015e02b858c84af084c021835304ad0146028858c84a70d4c109825284a3166c128859e82b30d4c02181cf02b108e615782130471053e0a7859e838f16640e385948387165c0e18598829b05342c6415182a2167a2f4c5e90b350096012859a8447088c2cd402d805a166a197c5a1065e166a106c20d0b350a162c782850b3918360da811c835301cc07880bd0139067e0cf81a90281182e03a817b08ca0b140494465824201d41c2817b02d111362268464835716440d58594887f10fc2d2439f873e0d2419a45db8bee12322c5c12107fa0f0a162c60708b50ae6162859c82e705cc2ca429385ba09b415c82928b0f067c2ca435f86be0dfa253c07300660a7421ac0bd094d0bb60c982ec878b027c077805e87870e1403a817b073611140b543bf877e168a1dec3bd0b450cae1e185a2859b030c15940b7816e16420d3c19d034e05020abc02906560892076c59702ae1632071c0ed059a038a1e0c193032a01ec1764037806e006a18ac3c1062a0f12176c1950336176c2ca40b585e20bb405a442f87160e82214c0b50b2102e605c858b085e161205cc4350852161a05ac0b5002a02e223cc47909961202041c08101060b6a304c48f099a1292147c231051d07ee0fd85988bd7181c24644bb898e12ea222c5eb08f10f9e23c8445096e0e620e0c599038216521f2c3e5027a0f9a03dc07b0b29181e22284788c0b1304265848c81c303842c644af86b6112622484ae851f0a3c2cd46038bca130a233c3fd063a0e1423340d981b2164a300c3fd08cf05e41cd414d829a165a126c24d08cd17fe26584668bfb0c8410a45fb87060f341d245d78706175a22bc4a908ad129e078809e8897112c2534285850a166a2fcc06b01ae01622fbc4cb093117d623384cb08e117ce2e6846a87af0f5c2ce45f1860e0e6220bc4170b3117a6195859e856f0a6417c83cd056d060e2cb81830b29093622284a305650906106824d04810e3e1c785948bb308341c083850bb111be226846e8bb317a42d043c7878e168a003c007000a17622f7c467088a128c15a45ed864e0ccc0a045eb899612da2ecc3850bb117a619783188bc70cfc2f145e7800e00141c3816c88d311a42f2c4cd08f511b6225846c8bc710741b7415182a216322ddc5bb0b41169e05f80730b4d178605f80730536028a2efc309060e0a641d745dd802a064c0cd85db82e60e3c2d145d982f205aa2ebc3cd0755025601b8590811f0254002808e8bab01cc05e808e87b30f642d145d381261746006804c8b9f13242e6c4b50939172e1ba836c807700ec2c842ff85fe164a2e4c4cd093507162ca81c50b2d171e00b833f0b7d0946128858c830f06040c381408b8b07d41fc81d28b87007c2db824b092e013422cc44d08b117062ca807b003516fe1c783188b7b0e241948318875b0ae42ce414f829e165a052c17701150286050800b01490ea61d4830d075916ee147858e805b00b42c745b98532089a2dbc01f04960c7c10c45b58506023405f859c8b670c1c18583588b630c2418783588b5f062403d81728177068c03f80ba8b5b0e0c038807f00f216542c7812102f6065c0b445ab864216a612382148b4f0a6c04f404f82f205f42ca858f00f6009c00d404b81aa000e0258003009d) (ReplayFast.packedGroup 6 0x1226245848888ef122c23b400f896a003a22fc4c708bd131626384c48973133425c448f899a123a22ec4cd08b9111e03a84468b6b01cc2da42b7845e0ada219c4330885185e30b80fc878704841e14631806618c224cc339093118e603b80fa8b4f00cc2d34637846216aa0b2c12102c905a6090816882db04840b64625871e18922f1c33f0bc5055e106815682c706540b14225841a0892312c33f034a189210cc245063e008410c410f85fa07e40874635871218ce19f83188c6301dc0cc862f853a028a316c33f0b7911461ba84508c57091410a416b824205aa219c5730ada10cc2ba462985460caa313c33f03260654312c41d077d188e1a6837e885b0d3c1f540b9881e10b405c462187f60d6a30ac1370c2917b610685ec8c3f0fc4204461d827604f411d461b867e00642de4597841a165a1d3c411074d08de07a82368c3301fc308c0950346184230bc07301de03dc05e809e8c2b04e411d45e188fa115625a8454899701a400142cd85f20b3224ec0330bc1029603a80a489330e1c14e8199075d024624e84b508d61264265845b006602fc03985e10122064c0ba81728c27025405b40bb812a02ea2e4c07f012a02ca2cac45f098e120a23dc5c908f5125618f85b7049612542ca83588747009c1d140fb824206540b240a581a2029203ec09501f601f4059460d80ea18321a5c0f500ce017219ec34b067a0c62308c0fd016110fe1ff83df087d183e06b8118817703f405d44c189961302223c121088e05a2306c12102ee03440b482c5858a022a2d1c15d00dd11461ff85a2880f1334228418380f603640c141b381a204220d7c38b080d04ae0d7812b036517e620183a081c3009c03d80e10307060c04b42e380f2025a13fc2e304a509d613f827505b517b619783188bc70e241e984130779059e1c2812102f2059a2eec01d01aa182a2ecc2dd06050b5e16b82908b83009c20c4149828a0522248c4c70921162e18e858a8b7f008419080910436118624984608b5f0ca418c4149829205022d6c0cb039912a600f815088c70b74148444788fe02442548462801f111c00745a58642008423285eb0435124e25a84928b470ca41b241e785ba079a2d0c2e5052110561ec84150629167e07a811c859f01e405b42ab859e0aaa2cec26d0529166e18883668b330b3c16a80848b2f00a401b42398326182a11bc079016504fe11b813f0471165625484b086bf0d1c1af4593874205d404941b1812a00e40d8459180f2009c01b42ef87f20e72056c2ef054e02b22c7c2e1060516362548494885f0e241de4421848e17a21cfc15f02b6110a1a9c60d0b25067e2d1819f0b29069e2ca81a70b21084e1a98213073d0f061e0858e816b02d42c841578b3616340ab859e86bf10841af4037806e1642149c5a1085e1652043c08704260a4a20fc5950b7e168a041c0830b290a3e2c7828f0b4109062cd82410b1910662e0858e8747164c2c785f90b190c162f6859a860316642f185a2855f17642cd4103855e040c2108304822f045c2c940fd8b2203f42cc40a98152164207ac59301ea16420f3c2af08420c02080c4210746079c20f4099820602640f3810086070abc081830281f703ec2c840f381e6164a1f6c4190b45072e0e58594839307242ca40af815e164214fc59d053e168a156c3a301320ab2056c0ad0b210a9e04c82af054d0aae157809907460aaa1c9c2af072610841f643eb88420e8c15783ea887b10f42d243b5876a168a1dbc3b70b450f961578393074610841f243b18762168a160c2c10b390af615e859c880f16542c785af0b410f762ce83dd0b4506062d081810b290f862d083e10b3900ae015858e805f00bc2cd40db8b1e036c2c941e383c6165a06fc59301be16320e7c4210726073c20344018b2e169420085a08807165c2cf84030b4107960f28596810302042ca40ab81561642072c5ad0b2101f603e859080f3164403c858e80ff164403f85948087021c021810301c9038e0438043039e040c07141ad8b4606b42c843db8b3a0f6c2d143d58b420f542d140238046163a15fc2bf0b390aee15d859c846b167411a859a84671674119859a8b7b167c2d085bd0b450e361c685a287230e442ca438b8b420e2c2ca437f88420d4c1bf435d86ba167a192c3250b410cc619885a086531684194859e86470c8c2cf432d865a167a199c3330b350c9e193859a80b301642c640e18b1e03842cb405380a61632027c04f0b19009e2c780270b1900a62cd80290b190dee1bd85a486ef0ddc2cf4417882e16920b1c5dd0b29021604c8163010e0212202c421039e0e4c1a98404841710840e78103041507760ee85968413108408181e70411080e21081e7039e080a089c1130b2510e621c85a483bf077c2cb42018206079c0e78200840b108408181e7039e0812103c42103ce073c08182068237046c2c9411d823a164a08fc11f0b25046608c85928887110c2d244138b4a104c2d1437986f2169217fc5a505fe167221dc43b0b4907fe2d2859303fe165a1bec5a506fa167a1e9c5a50b460f4c2d043ff8b4a167c1ff85a087bf16942ce83df0b410f8e2d283e30b3910562cc85a5082a168a1ecc5a507b216721bac5a506ea167a0fdc5a503f6165a150c5a30542167220dc41b0b4503fe07f8590854b164415285a281f303e42c942558426)) (q (ReplayFast.packedGroup 6 0x1802169c06700c50b0623e828b8b9a089a13cc3cb074d06961fe831d003e092c13c416186e20dd41e583f9082207d420683a881a70e440804047845a16da018c2990bad00160e280050062011c0d785bb035600cc069824b050e0a6c11685b7091a12442fb84ad044e16cc1fd84de81a700c402381af034a06ac2dd818902fe0a1c14d822d01a60584270862c82c307d41dc83bb076e16f427384d709d61094101816109c9034e19483d307fe0a4a023c0d3051601ec0028031071e011c0d5817302ea0ac418e801f045a092c2be821a851700c40a980d300f600c41c78047035605cc0ba8005003e0c84116821b092612f421b83d105dd034e0188579008f00c4023800500660a6c069815307fa08341c7822f09be0cfc18c83d105960c9c169857e84170b942054153841a17a4074c33f083d034e00f8321045a086c24684930bee12f4113830b061a125421b83d10809011e142822b0062071c0bf838f02a60a5c02383fd067e133416581f50416158a023c153052e001401881c702fe011c06982c107f207d419f814701d1011e0a98297064200c40e380050b52125c23b84890516011c160c3d905fe0ae2145c1f301e201a408682f505fa0f6415c4153806600140a984950b6e0c2c1604153800a00c40bf8033038e0c842d4848d0bee089c19b8437028e0fe40fa80e984060dac1b08562808f0fe431e4031800a0ce402385bb02a60a1c14c822d006216dc24685f7044e00242e180d307c500c60028047035e054c0d18287053216ec116801f03260ce41458227006203a406983a2851708b424d85cd091e132414540e9808e054c00281af03460a1c2dd822d039206741f183e505ce03a21f2c1f30a52056c1004153808e00142dd801f035e064c19c8033053a054c11682270936173424784c90b6e071c145c2170436090c2ef841108a1054e1438047808e0a2c0028153053201ec1f282b08517054c019829905150f9619c801f064208b410d848d0bee130411385d7006200cc0c9835981ea02c20a9c285008e054c1f1427984f20d621f1c095074703d40324367845616a21b1c3cb081e172a0a9c153000909e61b184ac82a708ac13c40478672001403d815306ce0a641e6804705630834016803684f7116425f404781a6007c190822d04f6086c2468497091e17dc22c84a5044e0ac40048107008d0d9e002828506420ad21b1c49104390ade22b8486856b034c0348247045616a424b84590005054e019829d02a6030419c822f06c60ada13dc01f064208b410d8609056909e614e80330672089c24d848f0b55054e002828504560a740198339044e126c24785ab05090016002807b0312009c0a9826181ae025a0a9c005050e09e411681af0326054c0d581a50536030407880a10bfe128c17c82b282a70014143829904f208b413d81af004e01ec0a98037012a1384057806482a70304154851a800b0384130800502fe054c13c822d07ca0ff41f183fd045a0c84013807b074600dc121829b006617f41b385b30b1a12c21f2c33f086e0f441fc83e3083e0c8c1c9857f05af0b9416b81ce84c30384002817f02a609e4116826107fa08b41f1802700f600dc060829b0a3e146c172826d05210f8e10885a109d1098619f843707a20bec0fc8261083e0c8c1c98625040a1582130c21108c6138a002c15305320f341c182790642009c03d8005045a0ce406b8261073205d404b4363894617dc1134351845a086a002c0e10706054c1e68279064208b419c829904c20e5c1fe800484c312dc25e85f7092612d4113400582a609e41168339079a009c03d8005006e09841f284e684a70f8c1a8420b82b6080a0a9c279004e01ec129817f06ba082c1d180d701c2025c0ba822b04860c8410a857d086e0d8c0a981f507f2080c2b1457d892612f424884ad07fa16c41cd457980f606ac151861286bb0cfc1c781a5083a189415e83c68417094c0bf8279045615e407083f904160b2c1ae417f871e01ec0bf858702e515e612984df867e10e6209836e84a7094c0358439012a133e07a805e8873094c1d18243067209e4190829d006608ac1b3c2150583176c1134253850209e4013807b099e00dc070822b04a609841e582fd09ce0b042714253841e094c12284de84c30c5c280837503e60d9c27284d704c210e427144cf867209e4002c033053a0e0c190822b044e126c24f848f097211bc10a821b048a001407683770a020f2c202c3f9072d0dde0cd80f1014d0d760fc84050ac5082e21b83f9045610dc0fc833f098a0ddc10584d70ac60d7420f44c5867e0daa21bc33f06ea18ea206c437098a133a202c205038d0b2e20682cb0809140620b85ca84f3083413c80310b810b4e03d8393036e05fc0b94279850a01ec2cb85bb053609e4145c3390c8608bc113427981c208bc19f807b0b2e0a6c0ab85bb07fa0a2c13c82d30af210342058413071a10ec1b342d387fa08bc15382d305d6102c2be82f904c601ac280459b86e20dcc209859a8c87173426481c70336175a0abc25102ad19061c2817902d518fe14b80f5085118f60fa81d6892b0ff424a403b867e05040d6803b025118ee209836882d301dc0cc8168800f180422280068c030e1430044cd88260f641de438d867e0e341f683bc898f066c1d744b58002086a1b2c36507ea0762245c19702cd) (q (ReplayFast.packedGroup 6 0x1cc0318317070a019c145846302d5022e049807301150116241845f001e001406a804483b70b8407340a386420754241849109760d441cd839d07020e0c1e4833f035618a2000c00500020c84010800f014607cc068817d0456086c24b848903a1000600780a303e6000400280d102fa0bfc1fe81db09021214303845508d2040c03a864085ff0834000809502ae0bfc03f814700360184012806e85ff003c00280a300020254210833f06de01941f985ac8147000407e408b812601c403a86108003003c002817d00e602f4000822b0b7d00060008005001e03440be808b07fa071c0f981db0146120a171c37106e60d82051c45f0ba9022e00280bd00e6003c0688157038e00740f980f101161174239806902110006002800f02fa0e1421a8301053a02f40398169033211fc306846d0002028a13cc22d076d08160c980a683cb00cc20a400f801e07120f1c3df057102ce14e809500fe03d405940878706104413c82050326066c31f400f829a053c18182ff000a01d400781c303c6079420083d30bc6104c0ff80870881079619f824b063e0e2417d8373092212b41ad814307ea0dac1bf81e1064a0f541d041e3867e092c067814306de0dac0ee81e3082607940fb82e306be14aa171c24b063e00841718389019e023406183d70b250c0e0e1800500ea003c0a7840d08fa124c17d42ff800a003c190838502f601d40b5802108fa124c152c22b043507be11581930b49003e00781c482570ce40cd83b70be61272090c2ff023d003e007814c813b025407a8046801f0834007832f0c6a003c0e18005013a0f8c03a840d08fe11b40cb849d0505003e0e18005013a003c1f14045803a024a007c38500ea05ec0b5847f08da11f4224801d0242003c0f0814f03c6079418e812b067e0dbc1b5841306e20fdc1ad80450a4d04ae0ca8033053a04ac0fc80a703de14d204ec09d0389093605e82f9045e0a6c12685a6820701fc2cb409d8386001403a846105120a0c06182f9045e11d404e82a502061472152c2f90bc60a94181851c813b00cc07881950536093404e4475800a01d4206829908fe112c159440d870e1032230c005029e118419f8439063a0f0e1fb83c2886b00cc21a4469819e09242654461829e070c002819708ca11f423f845508da129c04a806100ce05340678249000510860ab80cf003a108221ac195035211a423243a5874a11d2210c1970c15105603984348157090c12480290449017e2cb80ab00bd0f3e01980730b4e027c04e8297053a064c20a428f803a0894121808d051e01321d2c45f01190c5e008806485f708ac10c42e388c2087216fc01d044a090c001808d051f117c22940b3852e02ca145c4210486091c112420587960e0c1d241f9870e12643018168801f01cc019800e808f01ac02f4005851e07e40238005051601ac243833f06de018c1f685ac83f30a3c19f843905c60a1c023820507f607e414782e30b760bec1168301026a158c16f855e840b0a3c17180470b7610dc18081f9026a0c5c1168286826b081409a8206862f135c31642df85be187a147c2e3050e0014147819705320e1c145802705c616ec19c83cf075e103c11682c100f20dbc18b8036879f0b8c2dd8005045a0f3a147c2e3051e001424ac33901fa0b060cc82c085170b8c145828685830e1c03b8033053a0b040b6448781ee018a231c5e100050f9618f836687530e1c1f2430d8c060eba145c28b05c6011c1508004846f025411b42a1867e0e24180836b06de057c1f685ad00ca005c2d7831906620562145c339053200141c382e30b7608b4023828b012a03f4231819700ca16b41f983cf0752172a145c339070e01dc0cc83b7093617940b6404785c6011c143426b851611aa023c14d029e0b8c2dd8047091e128424685f70496121c1168005054202541868297067e178c030836b05ee019c1b8826a861b001417185bb045a121c0a78047091a17dc1508095092212b424b8459003e092c18f833f00c20dac033837100920d5c004830b044d0a861db803305360c3418081950541121e17185bb029e001414c814d08c70ce41c3822d008e12342fb8607044e0edc00580fd081b065c0b643e5875e0f3e26484c30b9a17940b6800b044d0ea61e783aa85c700141f282e307520ff40bc80fd012a019407a85ad03e60fcc0e9836f09020cfc303848a875301dc177c179063a0e140b5860705dd0b8e00283e50752103404a814300ca01840a681e103c603d4171802300dd10361c28077081a0c040ca833f063a0e141b7836b029a104c1b8824b02da0fdc257847c881b00cc14e8199054301dc206801100ca05b407782a088af12f4249835087530a140028457056205e41d483010c72181c24085c509bd0ea619c83a888af0ac4019829b000a0e14016840d80ee070c0ca81e103c605b423f846d014e03bc0328015012d101607780a687cb00140a883b9829e0d8c15880950642019415a80f486c705e41c2807702d6181c2f2848109860ee419c829d033212641b183aa877310dc2e28300854311a4053429f853e0a8416d40fd812a03f403243b780660a6c11343a9870a0a641e681690332179426183aa874f0c841b3435186420d42018c321045a00c4302821a856301e415843a386220dba1c8c22b0c550d8620b836c85e70a8417942ef896e) (ReplayFast.packedGroup 6 0x83404080ab083102060568081005209bc112832f011a0a54173805900d603c412640ad80520894197815700e202b2040c029044a0cbc0ab8071010202b6055807e810300a413e826f044a0c4c188808d015a020405781930336031415e83bf07da090414f40c584fa0f1c1f6841b04820b6a057c0ad015e00a4112832f02ae0054106814d07fa013c06283f104150316062817109ea15141338546818b13e42ab82670aa902be03382850066023403580bd01e206a42ff8471029a07cc0d940ad80520894197815700e202ae177814c811b00a407e80ad083a023419f8151015616ec1978389044a0f1c1de82290506064c1e4829b017e17bc24e40ad81fa00cc14e8339015a08a4113849b093e11bc05785bb0506169c0778064815f179403881c30c82071a056c1510052089419780ab80e202ac0e1408d815e0aec057827102a203f4014822505060c6c1888313050a0eb415e808d015a0ab2046c28506ba0abc0bd8627011a111423240af84e203f41548300815b16640e34065802a0192055c2ef038d0296020823c811b0e6c30083f507ee07ec20b844080ab01d40cb8387061a103200bc45d0125003e0be80928003003c002801701aa03440358487013a00cc00480010156039c18f82fb0456123424885f70c0e12b407d82ff067e10e401fc3730c41005e02a803f011a027400780fd03e602540048001000a0bec1158497002e11dc244810f03a20184032838b00fe05d403380ef02e6042408680af01860bd40f14055807e023404a800100aa0182046c0c5000a003c0008009007e0294056803300e6042c17d822b091a125c2fb85ff0c0e113424480fb07160bfc19f808d07ae018c077811503ea13342098297040a0efa08ac1d703a20fd41fd817508260e8c149408d804201cc05f808c8217000400280a501cf08341978283045e04ac31a40c5800a003c0008009014a03c40f980bd01ce0a0c01082fb045603142468017071617fc0f284a7052e0cfc26640e7817a0be42d385f5021502b6033806b00aa02f40f980f105f6042423b8496814b00140078001014a121c0308063017a03bc0568009063e0004007800501560b8c17d848d092217fc2568621079d02960078009007e0004002806b00aa008417d8497089a02940e34055865e00a402a8224818b01cc0bb82c501f502ae122832f015502b614480ad018a039a087c17703a103ee039817701f503ae019819b0c5d02b605e8277050602b414d850e807f003c004803f012a0f8c030815d02b204c403740cb82ba0562063c07502ee05aa01fc0c70012003c00280010066043c0308063019603ac17d822b091a125c2fb860708b211a401f82ff067e171c1b5833102be056201fc03f054103ae13b8289050602b4075822f053614ba087c24900ce0574025815908a60494091849105f6043a063c0090492003c00280fd018e012c22786070602071c0bb8111870e05a2063c06700d2121a01fc075081900260078005001200fc022c0d501a2027201fc009012a0114000800f000a051c1f1815100ca01840f9814b007e038c037861b00fe02a409d8177032e062c2924017826a0bf4294855f018e076a004c00902a1004600b862c801300241158005006601cc0228001001e035412380110006019c0308063002e03bc316833903360a7413580a6802300140048021048e08ac2298491042d002602280010652003c002820d02ae0074088862d00c20ce40cd801100120a0c0bb8387017e111a088c00f02ae001406a820d006601cc02280010652019c127862d03360a74087831701de044405381f508d6114422a82430005043e0398120808b03f418083390a02003c0028033053a011411582270936127c203846f08ee185c0318067021e01ac123804a821f034405e810e808b001403983010a02003c0ab80d5038e04540bb81f9084601140ec4115801e055c00280d500e6071c0bb804503a100fe06a80e300de04ec01f820109aa006a088c111022a045c294825f0a59029605e80a4812301fc1c5829302e60d0c0d34009800a01cc00780d5003a000404882830b6a005405f829b08b60b7c14785ff00ce00241e2424f800a01cc007815701aa007403481f3017a03c41d2810882430a0c05f82de81ef01fc0b9409187160a0c1178091076d02ce18e824b016500060028001004203dc18e800f02fa0914059c57d04390006002800105c201ac04e800f01ee0ff4014817d06a207640668059049e09042c580630396072407780f905b602cc25585ff0b4e09ca059c00105c201ac0148005001e05f407b83fd063a0274039828b06a207640668059048617140e981f10242018c077858b00660c0c1ad839b06e212dc1b685ff082602cc04f4121817e04821a8c00f01ee0c741fe800502fa120c24284bb08920e6c181c31d061e0e0c2d883550b3602aa170c0f7001e0ff4000800502fa007406a81d907c6120c039845f012505862ca809281ef0004002800f02fa03dc0b08021064208ac10d848d092e17dc3038459089a1224170809d006618e417f85c5086d0bfe19c80b3044d0b86010824701aa174a0b0c0f70002003c0028157003a03541f1836302a60ce4059838302fa01cc0cd809302c2116c1b684c1081e0eba07bc00101ee0a2e035848681ef003c00280d5000203dc0be80fd038e)))) (q (q (ReplayFast.packedGroup 6 0xbf40fb809f0ad2136c03e80b7037602e42b5856f086202d421983ef02020a8c040862d059e063c0f040b7813e152c0df83dd0822065c2b7808981ee02d4069407d83ee058404f82fd0ad204bc09e813b008604b40d381b7034202e42b583cb0ade10c41f9843302020494201404f840e0772021c2fd03ee058404f812d06e615a410481b9027604f40de81b50b0a156429080bd008615ec15c822b05060f2c1514043812a027c290854904760a140448531057609f410f807d016e010c02740bd817a0f020b0c15f000208f41a2816682bf00f40004153867e0dba0a2c2970571050e12282828283096c2b2413984060372096c12d02be0db209bc2d1026d04b60a2812d028504de16c8101098904c61b984fd04c615a2096c12d02b6057c0a3813107de1024174824906e6159a098c14707f604b40ad815f06e615ca096c1f5028502e605c812d0ae210ac2b5412d884e10942b4412985e20db2092c2d503990236067808c821308c410c40db80d2033c0014097822e071a025c04b032e119423e85cd08aa048c036c46907c5012e12481c5009603540be83fd08aa12140ec4039863a0a8c1e1803880cb0a0c1238108807701cc091849f08de03ac31881c68073007404f80f5085217240468238805b00b40558079006d00b609f802c804f009c130402b86760c8c18c402380720834107802b004604c409b81c50076056406b806d04fe016201dc039041a00ac09b81c5038e05fc21b81f5040600ec11680ab09ad00ee0e3802b026e05fc0e28437040607d401c81cb050e00ec1fc84dc807301ec0158023006a006a015c02b051a0a1c19f803906de06bc19f8189071e071420983b30c3e0e841928331033e057c1b5403982c218b2015c38f038a071c19f8129005605a40fa814707f204e4096833505960c640ad84dc805704a41c781c5038e05fc19f802b00720194165843880cb0cfc21c83fd013e0cfc0fa820309ba0c6403283db068e10ca032c125066900e6015838f038a071c0bf833f086e0fe40fa8203039600ec26e831906460cb40cf8039028100ee14081ce805704a41c781c5038e05fc19f802b086e07d410183f905ae0f4426e857506320d241c9402b871e071419f807b005600ec165841306d210ec1df81cb02de102c06d809680770e3c0e2802b07fa04a40e3817f067e01940d580f7030a00ec1168153063213a40b3c34d06d502ce00f80b28057009c015815880cb0c840e2806501ae092c0d2801f0616087424685f704f101961c781c507fa071c0bf833f00f6025c0c281530632084414d829100ca13b20a9c3fd067e0cd4109834706d2104c0fa820307a215d2094c38f02fe0cfc106831906660c9c0a98167033e00e601c812882a70e3c19f820d06320c9c0e2815307fa071c0bf8169059607d414283d10726056c2ba4169867e104c1bd836882cf0834182841e821f00cc08741618156001201ec03d00820182063c38502ce031c054415d8246173c24c411780ee0e1c08b41238066048c0874157808201ba0a5c1790c7211e42e2413386e604ca09ac01d00e605f406a81610b8904ce124831d07ee0d6a095c3390581048e11480008217042c20640298052013c00d408183560e3c0404121804e060c14383f907060f2c1908396814b02941434117833205b208ac40d0389043e19c829d044d04361eb842e821711f424982fb050504261158216810701cc04140ff81da03440be81d081cf0c84057c021054902a60c98195032e025415182ce814b0e9c142409f857e0002042c38502f601d40b54083867200cc14e82270be60dda038c61d0c2a080202fc2c30106027c02f808505d6079c0384085815e04ec09b809f0586017c05f80ab069e02a4052842d010902a604f82c300be020c038c0a900e20f4a057c34f047a0b0a052c2f706fe0dcc290408d819a03540ff811a80bf027c1a782c30106023405780a501ce04fc02f40e781860be4067806909e213bc175858e818b099427840a585860d3c05240af85860d3c046823d0082133a056c25705920952054c2ab0551027e04f85bb027e0b0a04fc34f058602a404f83e881530d3c16180a9015a088411f8131066a10da056c2c301060ed41d88319015704fc10640a9869e0b0c1c9809f827608f2046c03d0479020e161834f014a0b0c09f809f05860d3c11e820d0106099412e821f027604dc0468582813f0b0c1a7823d027604dc1068083043e140c12d8507011b10f41bf83eb010b0e4c316408385860d3c041823d027e01041318259043e140a041c2c3069e08f409f8041043e141412e858080e309b42ce8065858e0a9a027c07100ca0a0c027807f029a0bbc0a84081867e0caa027c065050a013c05e806b013d013e0408065057e023400a804f008e03c428882590a25013e040806505760b0c141827d050a09bc114808d00e20054014820d01920214054809900d6016406680dd009e023c22d85ff01d609041c68082815300cc07c82f101520ce414e826b094d02a61c7833f07790196032809f802a0182032c09f00f201fc040804104de0234106806b01860be4055806501fe02a42ec8517032e0e2419e823c81570be4061829502f60b7411e8133027a063428a409f810208a40468071053601ac07880c105f20acc25185ff0066027a040c029044a0cbc0ab8071002a) (q (ReplayFast.packedGroup 6 0xa5c022820d0042022c01b802f004a00440a381a706fa00f2022c383079a120424184c1097617c42eb403d8bd203541118364802701040e280d50032113425f845f0906116c260820d02fa01fc01b81c7005e004c1e6838307320c1c01e85d70bf607ac0e8403d85320062009c1c5008206ac009803d032100fe06a80c303e6038c286815b02b100f60d580130082071406a8019012a01fc0dc80b101ea030c0f980e30a19006600c809507c6057c2d1806080330274020801902060714010861902fa03440f980a307fa039c24b848901fd0086020801d0042040a00cc07f0c220e2c0e2804100220f7c00c8001008a050c1f181f300a60bec24b8489007e00f4192823a808b0714022804080a701040e280d10716040c19780db056e00fa00cc01107be006404f81c507fe0dd4221839f0402014407a85c8809b0c7412483fd009a09ec1cd404786760de41938252806b030c01a4043813e019c03481ff0b3d00c619c8030805b00b400240418562010409f8004808300141428041057608dc02182b50389010e190828680830aec04f80e1017608dc2c8807103e6136c2698259020e041426c84d100a6135201fc1d103ae05d41fa83a0806b033c047402986d60db419b833f081e065c14c83a880470cbc319401b8452001200cc38b0302067407b4015813e0ae2009c38f01ed004602181610082006c04f812d004601ac0088013002a07d401f85870052080c01a811f0002033406b807302fa0064119819f02aa188c098403f8022015400a4029802a004c008801b004601ac02181610082027c09685870406047c06680d700e605f400c820d00ae00a200cc02101ce125c22680928027008c00d806b002603740b0809f03ba047a00ac0230299004e008801b004601ac0b08043013e04b40fa83f90026080c08f80df002a00642a7856d09fe1464134809b00be158a00ac0110036008c0358161013e04b40098203023e035c0be80df07f207d40218041002a065400c854309ba064409380e8802700441fc81f50036008c0358161013e004c08f80df003215b413184fe80330fc40e7401587f2152c2a6854f084e073c1f785508027058402083dd0032004400d809f0372044c009817f015205e41408014802700441fc8161013e05f4009853f05ca0052009c01102fa0fe40fa801b004601ac02182ed0026016412181d309061214248844901ce00fa00cc0110036008c035804302c2010404f805b023a046430783dd06a607c40fe81b9019a037c1fc817d002a058c176801903aa120c24284910892039c0148243007f09441b9831d0c4100561fc853d0a7214fc21381cf07de1502008c01b004601ac021804102c2027c096838900220dcc023805b023a183c01f813d06a607f40dc801502c60dfc29d817702e5011e0b08001057604b400880010c46006c0798161008201bc19f83d7071a043409b8274807f008c00d8046802301040118011003601ac03040238082008c021801b02c201bc01f8283003e01dc0a7828700ca17ac07d4077865203a410781cb039209d201fc02302c2092403b8283063e0f940e28491095a00fa03bc041067e0e240218077032a01e40b6847d09260f942f6407984920dcc184830f06ae12b4157849107c9008e0218079026612ac303802300ee06541c2816c8047071409984b30912010400d85c502fa008a03cc0430082006c03c81c5026a008a03cc055029d01be04f841b01f20bca02ac14b0085013e24d848f0149010600d80550082025407a842901620a5c03f8197009d010602a83390082104400d816100660a740cd815d0246126c24f85cd091e11bc2648087035e01cc05380ef00b60074032405b8036058404f812d00d6047409c811880ab0ce40208411003605840c981b1008600cc14e815d0246126c24f85cd091e12e423784c9010e0ebc184828306ce01ac090805d00e61012028c2bb0001013e19c8411000208a41d4404380360f8a020c4110036058419c80410326010c14e81230936173424784c9010e0ebc1848283015e0a1a021c041036a064c021833900360584208809f01ea06741a9811b00d6013c04384c30bca119406380d8809f027c143804f052e0ae430e8282809f00741c38339075e1324249806480830ce400d8161082201040288095009d014619c829d0336057409181af09361734141848f099208ac01083af0612086a027c0f5085202c414b807f00aa01e2020c33900360102021c339003605841f081b70083021c26484c30b9a179409180e5012a0d6200dc04f008606f409682070372006c09e837f05fa058404f804100a2077c09d80ed00d201bc28584f3072a1422028c329071217e2020c04f008606d40de812d040e06e400d813d06fe0bf40b0809f00820f2c201828306520a4c115861d032e154a020c4110ab601042c481970111013e0968209008704b400d80010c46058404f81f705fa0544034815709f5006e0b0809f05fa013c096801b041206e40da80510276081c021805b00de03b202dc0c5017a099427b40518a4202f42ac40418a4602f42ad401b809e0bf40fb8161013e04b4078853309b615a4000814104ca13ec020806f00a2016c00d812901920262027c04305fa07dc0b0809f025a013c10485690002099427d804100de0542027c12d009e058409780950086) (ReplayFast.packedGroup 5 0x3c002800b0012004415183d90032064c0d081ad08ca11f422a80170046005411a814908d200e200bc00500220f640f780188017002c006c01302a5002e142800f032e001400e8009002208ac1228215091a125c3038459005200942f3814d001a010c02440098012002c1808229001612540e3400b802e002a016c3850009007618e801782a200bc00b802d003a065c2ee814e805b0ee400b401d81fa005c0178035022d005e0e3801d005e003c00b804f024500760178383001e0f340164017805e003c039801d0246071424d817d01aa005a017c02f060100d623d8122805b0ce40cd829d075613242e68122800f0c74003402b800a0622014c0c70009009608a81c2804708cc02340218916001200cc3150027104c008841c800b006400885e3004a001402881930022008c200807500320f4c1c4802108fa05940ba83a100260cba010c025000a014400c83bb071200840054025802200640124023800a05dc028807500320e240058011004a064c1dd816508fa008624981090bd900161438019000a0e24055813f0045006e00d82268033002c00c8075081a11f42e68455000208a423f844b024601b404e802105320b32010c00b003201d40854019803216ec115812a803300b4143400b802200a4235800b050616ec01080bf093a00ec00c4021805211f4010400b802200a423e8035091a17dc01b800f086e0ce4206802b00160a1c11785b8806f00d424685f70022048c21b403589520044228824306ea00a4264821d042e0c1c1848229045a027c1ef843f081e104c01a800f032e05141d74035853a131a014c02909260a1c01a806502a100d600e8150805317340088375045e00bc014810f001d00be0088436804300441ff8329001e01d4206838907a60e840ba816b02ca064c007838707020044010402b80220ffc194800f00ea181c206838907a60e840ba8165002200661c483d303260062012c38900430f4c00cc33f08260efa007c019001e040c009c13f0001003e0078013041a01fc01b8025004200bc0a3838b0b5e00ac1a08186805f004c106807f006e00bc0e38019012a0714020803f01ea032c02e4021801e0e2c03f81730346004c1068019038a010401b802f004200fc1f140218026083403f8037005e0094007838b02e6068c008832f07fe051c04885ae802701040e280d50032008404a82470462085c24b84590006036c1a5400f8082071406a80190042004c31b8247092e116422685d1001d004e00c8041038a05f406a8021012a01fc0098093006a003407a80b103560e0c0268019008207140be8013006a03d404a807f01aa02c40c981ab0b92))) (q (ReplayFast.packedGroup 3 0xc03580628007101c124808d05a6000a005c0050246126c2f28096800f001405f8073000e002c0754007800e070400280bf0c62002e2f98122800f071c0028177006a0442002c0fd0026053400480150016003c00282b1000e115c2334013801e00140098179002e02cc0044017802a0ac2009c015001608bc007800500120ac40ee824b003e04fc056855d0a6e07b40f485770062004a00ac0150016003c01680050022005c1e684de802f05ec1f38084802b003c00e80048017005c0a6800b001e001400a819708ca181c25b801d0c02002200bc00b002a003c002819708ca025423e84550012012c234834a802b) (q (ReplayFast.packedGroup 2 0x2418e848f0721001e002800100660a7419c801b09361794005802100f6066c001849f08de00ac01380f1014203041434003800a0004019829d0672006c2e684c90936123c004800b03360f942dd85d7014900060028073000e027c00082290012002c008819b00660a7409180830936127c23780a701de) (ReplayFast.packedGroup 1 0x34001814d000a0004019829d0672006c2e684c90016066c00385d7050a00140008033053a0ce400d80070936)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok507338 : (runProg 5 (evenMask 217) (s507338,get4 s507338 0) p507338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  intro h21 h35 h39 h40 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u103 := (R u39 Z1977 39)
  have u55 := (R u40 (R u39 (R u35 Z1983 35) 39) 40)
  have u7 := (R u40 (R u39 (R u35 Z1984 35) 39) 40)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u71 := (R Z5874 u7 7)
  have u85 := (R Z5878 u21 21)
  have u119 := (R Z5887 u55 55)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u87 := (R u119 (R u85 (R u71 Z1171 71) 85) 119)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u86 := (R (R (R u85 (R (R Z1072 u69 69) u81 81) 85) u87 87) u117 117)
  have u93 := (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u117 117)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have good : Claims4 f s507338 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1653,Z3197,(R u1 Z3 1)⟩,⟨(R u65 Z449 65),(R u106 Z2175 106),Z3598,(R u65 Z449 65)⟩,⟨Z773,(R Z2482 u104 104),Z4866,Z773⟩,⟨Z1318,Z2893,Z5802,Z1318⟩⟩,⟨⟨(R u1 Z44 1),(R u106 Z1752 106),Z3264,(R u1 Z44 1)⟩,⟨Z535,Z2221,Z3690,Z535⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2530 49),(R Z5047 u76 76),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1377,Z2994,Z5888,Z1377⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3313,(R u84 Z186 84)⟩,⟨Z572,(R u106 Z2280 106),Z3850,Z572⟩,⟨(R u84 Z1022 84),(R u119 (R u113 Z2614 113) 119),Z5520,(R u84 Z1022 84)⟩,⟨(R u93 Z1474 93),Z3048,(R u93 Z1474 93),(R u93 Z1474 93)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R u40 (R u39 Z2038 39) 40),Z3417,(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,⟨Z714,(R u109 Z2359 109),Z4568,Z714⟩,⟨(R u84 Z1226 84),(R u86 Z2775 86),Z5714,(R u84 Z1226 84)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z3094,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),Z1657,Z3208,(R u1 Z8 1)⟩,⟨Z471,(R u106 Z2179 106),Z3604,Z471⟩,⟨Z798,(R u49 Z2492 49),Z4895,Z798⟩,⟨Z1324,(R u113 Z2921 113),Z5867,Z1324⟩⟩,⟨⟨(R u65 Z68 65),Z1818,Z3271,(R u65 Z68 65)⟩,⟨Z550,(R Z2239 u99 99),Z3756,Z550⟩,⟨(R (R Z988 u81 81) u87 87),(R u113 Z2553 113),Z5138,(R (R Z988 u81 81) u87 87)⟩,⟨Z1382,Z3022,Z1382,Z1382⟩⟩,⟨⟨(R Z270 u22 22),(R u40 Z1940 40),Z3324,(R Z270 u22 22)⟩,⟨(R u109 Z657 109),(R u109 Z2315 109),Z3855,(R u109 Z657 109)⟩,⟨(R u86 (R u85 Z1108 85) 86),(R u84 Z2669 84),Z5577,(R u86 (R u85 Z1108 85) 86)⟩,⟨(R u93 (R u85 Z1490 85) 93),Z3052,(R u93 (R u85 Z1490 85) 93),(R u93 (R u85 Z1490 85) 93)⟩⟩,⟨⟨(R u40 Z368 40),(R u40 Z2048 40),Z3424,(R u40 Z368 40)⟩,⟨Z721,(R u109 Z2363 109),Z4584,Z721⟩,⟨Z1259,(R u119 (R (R Z2835 u87 87) u117 117) 119),Z5743,Z1259⟩,⟨Z1558,Z3102,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u113 (R u65 Z1705 65) 113),Z3218,(R u65 Z19 65)⟩,⟨(R Z483 u42 42),(R u106 Z2183 106),Z3635,(R Z483 u42 42)⟩,⟨Z805,(R u113 Z2506 113),(R Z4928 u76 76),Z805⟩,⟨Z1340,(R u113 Z2937 113),Z5876,Z1340⟩⟩,⟨⟨Z88,(R u40 Z1829 40),Z3275,Z88⟩,⟨(R Z559 u76 76),(R Z2263 u42 42),Z3816,(R Z559 u76 76)⟩,⟨(R u84 Z1014 84),(R u113 Z2557 113),Z5183,(R u84 Z1014 84)⟩,⟨Z1392,Z3028,Z1392,Z1392⟩⟩,⟨⟨Z286,Z1969,Z3373,Z286⟩,⟨Z683,(R u109 Z2319 109),Z4008,Z683⟩,⟨(R u86 (R u85 Z1112 85) 86),Z2675,Z5607,(R u86 (R u85 Z1112 85) 86)⟩,⟨(R (R Z1521 u22 22) u29 29),Z3064,(R (R Z1521 u22 22) u29 29),(R (R Z1521 u22 22) u29 29)⟩⟩,⟨⟨Z406,(R u109 Z2122 109),Z3469,Z406⟩,⟨Z730,(R u109 Z2424 109),(R Z4746 u76 76),Z730⟩,⟨Z1264,Z2840,Z5747,Z1264⟩,⟨Z1606,(R u109 (R u93 Z3141 93) 109),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1735 u33 33),(R u119 Z3248 119),(R u65 Z32 65)⟩,⟨Z512,(R u35 Z2197 35),Z3642,Z512⟩,⟨(R Z825 u76 76),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z5010 u76 76),(R Z825 u76 76)⟩,⟨Z1357,(R Z2970 u42 42),Z5881,Z1357⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1866 u99 99) u104 104),Z3300,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z563 u76 76),(R u106 Z2269 106),Z3843,(R Z563 u76 76)⟩,⟨(R u84 Z1018 84),(R u49 (R u35 Z2589 35) 49),Z5516,(R u84 Z1018 84)⟩,⟨(R u84 Z1431 84),Z3044,(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨(R Z295 u69 69),(R u40 (R u39 Z2032 39) 40),Z3380,(R Z295 u69 69)⟩,⟨Z709,(R u109 Z2325 109),Z4520,Z709⟩,⟨(R u86 Z1128 86),(R Z2759 u22 22),Z5643,(R u86 Z1128 86)⟩,⟨(R (R Z1525 u22 22) u29 29),Z3084,(R (R Z1525 u22 22) u29 29),(R (R Z1525 u22 22) u29 29)⟩⟩,⟨⟨(R u65 Z434 65),(R u106 Z2171 106),Z3553,(R u65 Z434 65)⟩,⟨(R u71 Z759 71),(R u40 Z2453 40),Z4836,(R u71 Z759 71)⟩,⟨Z1295,(R u119 Z2871 119),Z5777,Z1295⟩,⟨Z1622,Z3171,Z1622,Z1622⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1654,Z3202,(R u1 Z4 1)⟩,⟨(R u65 Z452 65),(R u106 Z2176 106),Z3601,(R u65 Z452 65)⟩,⟨Z777,(R Z2483 u104 104),Z4870,Z777⟩,⟨Z1320,(R u49 Z2895 49),Z5803,Z1320⟩⟩,⟨⟨(R u65 Z63 65),(R u106 Z1756 106),Z3268,(R u65 Z63 65)⟩,⟨Z536,Z2225,Z3725,Z536⟩,⟨(R u86 (R u84 Z921 84) 86),(R u113 Z2549 113),(R Z5048 u76 76),(R u86 (R u84 Z921 84) 86)⟩,⟨Z1379,Z2999,Z5889,Z1379⟩⟩,⟨⟨Z247,Z1924,Z3316,Z247⟩,⟨Z578,(R u106 Z2282 106),Z3852,Z578⟩,⟨(R u86 (R u85 Z1104 85) 86),(R u84 Z2663 84),Z5540,(R u86 (R u85 Z1104 85) 86)⟩,⟨(R u93 (R u85 Z1475 85) 93),Z3049,(R u93 (R u85 Z1475 85) 93),(R u93 (R u85 Z1475 85) 93)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R u40 (R u39 Z2039 39) 40),Z3418,(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,⟨Z718,(R u109 (R u106 Z2360 106) 109),Z4572,Z718⟩,⟨Z1235,(R u86 Z2780 86),Z5715,Z1235⟩,⟨(R u93 (R u86 Z1534 86) 93),Z3095,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z1658,Z3209,(R u1 Z9 1)⟩,⟨Z480,(R u106 Z2180 106),Z3613,Z480⟩,⟨Z800,(R u49 Z2495 49),Z4896,Z800⟩,⟨Z1335,(R u113 Z2928 113),Z5870,Z1335⟩⟩,⟨⟨(R u65 Z69 65),(R u40 (R u35 Z1819 35) 40),Z3272,(R u65 Z69 65)⟩,⟨Z551,(R Z2240 u99 99),Z3810,Z551⟩,⟨(R u84 Z1009 84),(R u113 Z2554 113),Z5139,(R u84 Z1009 84)⟩,⟨Z1383,Z3023,Z1383,Z1383⟩⟩,⟨⟨(R Z271 u22 22),Z1943,Z3326,(R Z271 u22 22)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2316 109),Z3866,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u86 (R u85 Z1109 85) 86),(R u84 Z2670 84),Z5603,(R u86 (R u85 Z1109 85) 86)⟩,⟨(R u93 (R u85 Z1491 85) 93),Z3053,(R u93 (R u85 Z1491 85) 93),(R u93 (R u85 Z1491 85) 93)⟩⟩,⟨⟨(R u71 Z381 71),(R u40 Z2056 40),Z3427,(R u71 Z381 71)⟩,⟨Z722,(R u109 Z2409 109),Z4588,Z722⟩,⟨(R Z1260 u29 29),(R u119 (R (R (R Z2836 u87 87) u103 103) u117 117) 119),Z5744,(R Z1260 u29 29)⟩,⟨Z1560,Z3103,Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1712,(R u119 Z3242 119),(R u65 Z21 65)⟩,⟨(R Z484 u42 42),(R u106 Z2184 106),Z3637,(R Z484 u42 42)⟩,⟨Z806,(R u113 Z2508 113),(R Z4932 u76 76),Z806⟩,⟨Z1341,Z2946,Z5877,Z1341⟩⟩,⟨⟨(R u35 (R u1 Z103 1) 35),Z1858,Z3281,(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z560 u76 76),(R Z2264 u42 42),Z3817,(R Z560 u76 76)⟩,⟨(R u84 Z1015 84),(R u113 Z2558 113),Z5263,(R u84 Z1015 84)⟩,⟨Z1393,Z3032,Z1393,Z1393⟩⟩,⟨⟨Z288,(R Z1971 u104 104),Z3375,Z288⟩,⟨Z685,(R u109 Z2320 109),(R Z4080 u76 76),Z685⟩,⟨(R u86 Z1118 86),Z2734,Z5612,(R u86 Z1118 86)⟩,⟨(R (R Z1522 u22 22) u29 29),Z3079,(R (R Z1522 u22 22) u29 29),(R (R Z1522 u22 22) u29 29)⟩⟩,⟨⟨(R u1 Z408 1),(R u106 Z2164 106),Z3470,(R u1 Z408 1)⟩,⟨(R u71 Z752 71),(R Z2433 u103 103),Z4821,(R u71 Z752 71)⟩,⟨(R Z1285 u81 81),(R u40 Z2854 40),Z5748,(R Z1285 u81 81)⟩,⟨Z1609,(R u109 (R u93 Z3147 93) 109),Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1736 u33 33) u42 42),(R u119 Z3254 119),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z522,(R u35 Z2198 35),Z3644,Z522⟩,⟨(R Z826 u76 76),Z2522,(R Z5015 u76 76),(R Z826 u76 76)⟩,⟨Z1360,(R Z2971 u42 42),Z5882,Z1360⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1867 u99 99) u104 104),Z3301,(R u65 Z128 65)⟩,⟨Z564,(R u106 Z2270 106),Z3845,Z564⟩,⟨(R u84 Z1019 84),(R u119 (R u113 Z2602 113) 119),Z5517,(R u84 Z1019 84)⟩,⟨(R u84 Z1435 84),Z3045,(R u84 Z1435 84),(R u84 Z1435 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u40 (R u39 Z2033 39) 40),Z3412,(R u71 Z331 71)⟩,⟨Z710,(R u109 Z2328 109),Z4536,Z710⟩,⟨(R u86 (R u84 Z1219 84) 86),(R Z2760 u22 22),Z5644,(R u86 (R u84 Z1219 84) 86)⟩,⟨(R Z1526 u22 22),Z3086,(R Z1526 u22 22),(R Z1526 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),(R u106 Z2172 106),Z3555,(R u65 Z440 65)⟩,⟨(R u71 Z761 71),Z2454,Z4854,(R u71 Z761 71)⟩,⟨Z1298,(R u119 Z2875 119),Z5779,Z1298⟩,⟨Z1636,Z3173,Z1636,Z1636⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1655,Z3206,(R u1 Z5 1)⟩,⟨Z455,(R u106 Z2177 106),Z3602,Z455⟩,⟨Z790,(R Z2487 u104 104),Z4889,Z790⟩,⟨Z1322,(R u49 Z2902 49),Z5863,Z1322⟩⟩,⟨⟨(R u65 Z65 65),Z1761,Z3269,(R u65 Z65 65)⟩,⟨Z537,Z2234,Z3726,Z537⟩,⟨(R u86 (R u84 Z922 84) 86),(R u113 Z2550 113),Z5102,(R u86 (R u84 Z922 84) 86)⟩,⟨Z1380,Z3020,Z5890,Z1380⟩⟩,⟨⟨Z256,(R u40 Z1936 40),Z3318,Z256⟩,⟨(R u109 Z648 109),(R Z2293 u76 76),Z3853,(R u109 Z648 109)⟩,⟨(R u86 (R u85 Z1105 85) 86),(R u84 Z2664 84),Z5549,(R u86 (R u85 Z1105 85) 86)⟩,⟨(R u93 (R u85 Z1478 85) 93),Z3050,(R u93 (R u85 Z1478 85) 93),(R u93 (R u85 Z1478 85) 93)⟩⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R u40 (R u39 Z2040 39) 40),Z3420,(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,⟨Z719,(R u109 (R u106 Z2361 106) 109),Z4576,Z719⟩,⟨(R Z1256 u29 29),(R Z2781 u117 117),Z5720,(R Z1256 u29 29)⟩,⟨(R u93 (R u86 Z1535 86) 93),Z3099,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u113 (R u65 Z1695 65) 113),Z3210,(R u1 Z12 1)⟩,⟨(R Z481 u42 42),(R u106 Z2181 106),Z3632,(R Z481 u42 42)⟩,⟨Z801,(R u49 Z2496 49),(R Z4910 u76 76),Z801⟩,⟨Z1338,(R u113 Z2930 113),Z5873,Z1338⟩⟩,⟨⟨(R u65 Z70 65),(R u35 Z1820 35),Z3273,(R u65 Z70 65)⟩,⟨Z556,(R Z2241 u99 99),Z3813,Z556⟩,⟨(R u84 Z1012 84),(R u113 Z2555 113),Z5143,(R u84 Z1012 84)⟩,⟨Z1387,Z3024,Z1387,Z1387⟩⟩,⟨⟨(R Z272 u22 22),Z1957,Z3328,(R Z272 u22 22)⟩,⟨Z671,(R u109 Z2317 109),Z3868,Z671⟩,⟨(R u86 (R u85 Z1110 85) 86),(R u84 Z2673 84),Z5605,(R u86 (R u85 Z1110 85) 86)⟩,⟨(R u93 Z1496 93),Z3055,(R u93 Z1496 93),(R u93 Z1496 93)⟩⟩,⟨⟨Z390,(R u109 (R u106 Z2110 106) 109),Z3428,Z390⟩,⟨Z723,(R u109 Z2420 109),Z4688,Z723⟩,⟨(R Z1261 u29 29),(R u119 (R (R (R Z2837 u87 87) u103 103) u117 117) 119),Z5745,(R Z1261 u29 29)⟩,⟨Z1562,Z3104,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1733 u33 33) u42 42),Z3244,(R u65 Z25 65)⟩,⟨(R Z485 u42 42),(R u106 Z2185 106),Z3639,(R Z485 u42 42)⟩,⟨Z811,(R u113 Z2512 113),(R Z4974 u76 76),Z811⟩,⟨Z1353,Z2959,Z5879,Z1353⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1859,Z3283,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z561 u76 76),(R Z2266 u42 42),Z3823,(R Z561 u76 76)⟩,⟨(R u84 Z1016 84),Z2574,(R Z5418 u87 87),(R u84 Z1016 84)⟩,⟨(R u84 Z1425 84),Z3033,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u86 Z289 86),(R Z1973 u104 104),Z3376,(R u86 Z289 86)⟩,⟨Z688,(R u109 Z2321 109),Z4148,Z688⟩,⟨(R u86 Z1121 86),(R Z2756 u22 22),Z5615,(R u86 Z1121 86)⟩,⟨(R Z1523 u29 29),Z3080,(R Z1523 u29 29),(R Z1523 u29 29)⟩⟩,⟨⟨(R u1 Z414 1),(R u106 Z2165 106),Z3471,(R u1 Z414 1)⟩,⟨(R u71 Z755 71),Z2435,Z4824,(R u71 Z755 71)⟩,⟨Z1288,(R u119 Z2868 119),Z5750,Z1288⟩,⟨Z1610,Z3158,Z1610,Z1610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1737 u33 33) u42 42),(R u119 Z3255 119),(R u1 Z40 1)⟩,⟨Z533,(R u35 Z2209 35),Z3647,Z533⟩,⟨(R Z828 u76 76),(R u49 Z2527 49),(R Z5016 u76 76),(R Z828 u76 76)⟩,⟨Z1370,(R Z2972 u42 42),Z5885,Z1370⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1869 u99 99) u104 104),Z3307,(R u84 Z177 84)⟩,⟨Z566,(R u106 Z2271 106),Z3847,Z566⟩,⟨(R u84 Z1020 84),(R u113 Z2603 113),Z5518,(R u84 Z1020 84)⟩,⟨(R u84 Z1438 84),Z3046,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),(R u40 (R u39 Z2034 39) 40),Z3413,(R (R u71 (R Z347 u69 69) 71) u87 87)⟩,⟨Z711,(R u109 (R u106 Z2356 106) 109),Z4548,Z711⟩,⟨(R u86 (R u84 Z1220 84) 86),Z2771,Z5708,(R u86 (R u84 Z1220 84) 86)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z3088,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩⟩,⟨⟨(R u65 Z443 65),(R u106 Z2173 106),Z3559,(R u65 Z443 65)⟩,⟨(R u71 Z767 71),(R u40 Z2455 40),Z4855,(R u71 Z767 71)⟩,⟨Z1307,Z2877,Z5781,Z1307⟩,⟨Z1644,Z3176,Z1644,Z1644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1656,Z3207,(R u1 Z6 1)⟩,⟨Z459,(R u106 Z2178 106),Z3603,Z459⟩,⟨Z795,(R u49 Z2490 49),Z4890,Z795⟩,⟨Z1323,(R u49 Z2908 49),Z5865,Z1323⟩⟩,⟨⟨(R u65 Z66 65),(R u35 (R Z1789 u33 33) 35),Z3270,(R u65 Z66 65)⟩,⟨Z538,(R Z2237 u99 99),Z3730,Z538⟩,⟨(R u84 Z924 84),(R u113 Z2551 113),Z5113,(R u84 Z924 84)⟩,⟨Z1381,Z3021,Z1381,Z1381⟩⟩,⟨⟨(R Z268 u22 22),(R u40 Z1937 40),Z3323,(R Z268 u22 22)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2313 109),Z3854,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u86 (R u85 Z1106 85) 86),(R u84 Z2667 84),Z5557,(R u86 (R u85 Z1106 85) 86)⟩,⟨(R u93 (R u85 Z1484 85) 93),Z3051,(R u93 (R u85 Z1484 85) 93),(R u93 (R u85 Z1484 85) 93)⟩⟩,⟨⟨Z353,(R u40 Z2043 40),Z3422,Z353⟩,⟨Z720,(R u109 (R u106 Z2362 106) 109),Z4580,Z720⟩,⟨(R Z1257 u29 29),(R u119 (R (R Z2834 u103 103) u117 117) 119),Z5721,(R Z1257 u29 29)⟩,⟨Z1553,Z3101,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u113 (R u65 Z1704 65) 113),Z3211,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z482 u42 42),(R u106 Z2182 106),Z3633,(R Z482 u42 42)⟩,⟨Z803,(R u49 Z2499 49),(R Z4915 u76 76),Z803⟩,⟨Z1339,(R u113 Z2934 113),Z5875,Z1339⟩⟩,⟨⟨(R u65 Z71 65),(R u40 (R u35 Z1823 35) 40),Z3274,(R u65 Z71 65)⟩,⟨Z557,Z2242,Z3814,Z557⟩,⟨(R u84 Z1013 84),(R u113 Z2556 113),Z5151,(R u84 Z1013 84)⟩,⟨Z1390,Z3025,Z1390,Z1390⟩⟩,⟨⟨(R Z273 u22 22),Z1968,Z3372,(R Z273 u22 22)⟩,⟨Z682,(R u109 Z2318 109),Z3889,Z682⟩,⟨(R u86 (R u85 Z1111 85) 86),(R u84 Z2674 84),Z5606,(R u86 (R u85 Z1111 85) 86)⟩,⟨Z1500,Z3058,Z1500,Z1500⟩⟩,⟨⟨(R Z405 u104 104),(R u109 (R u106 Z2116 106) 109),Z3430,(R Z405 u104 104)⟩,⟨Z724,(R u109 Z2421 109),(R Z4733 u76 76),Z724⟩,⟨(R u93 Z1262 93),(R u119 (R (R (R Z2839 u87 87) u103 103) u117 117) 119),Z5746,(R u93 Z1262 93)⟩,⟨Z1573,(R u109 Z3134 109),Z1573,Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1734 u33 33) u42 42),(R u119 Z3246 119),(R u65 Z27 65)⟩,⟨(R Z506 u76 76),Z2189,Z3641,(R Z506 u76 76)⟩,⟨Z812,(R u113 Z2513 113),(R Z4986 u76 76),Z812⟩,⟨Z1354,(R Z2967 u42 42),Z5880,Z1354⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1865 u99 99) u104 104),Z3286,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z562 u76 76),Z2267,Z3842,(R Z562 u76 76)⟩,⟨(R u84 Z1017 84),Z2575,(R Z5464 u87 87),(R u84 Z1017 84)⟩,⟨(R u84 Z1429 84),Z3035,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u86 Z293 86),(R Z1976 u104 104),Z3378,(R u86 Z293 86)⟩,⟨Z708,(R u109 Z2323 109),Z4516,Z708⟩,⟨(R u86 Z1122 86),(R Z2757 u22 22),Z5623,(R u86 Z1122 86)⟩,⟨(R (R Z1524 u22 22) u29 29),Z3081,(R (R Z1524 u22 22) u29 29),(R (R Z1524 u22 22) u29 29)⟩⟩,⟨⟨(R u1 Z420 1),(R u106 Z2170 106),Z3475,(R u1 Z420 1)⟩,⟨(R u71 Z758 71),(R u40 Z2452 40),Z4833,(R u71 Z758 71)⟩,⟨Z1294,(R u119 Z2870 119),Z5760,Z1294⟩,⟨Z1616,Z3169,Z1616,Z1616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u106 Z1749 106),Z3260,(R u1 Z42 1)⟩,⟨Z534,Z2218,Z3651,Z534⟩,⟨(R Z829 u76 76),(R u49 Z2528 49),(R Z5019 u76 76),(R Z829 u76 76)⟩,⟨Z1371,(R u106 Z2986 106),Z5886,Z1371⟩⟩,⟨⟨(R u84 Z179 84),(R Z1870 u104 104),Z3311,(R u84 Z179 84)⟩,⟨Z569,(R u106 Z2279 106),Z3849,Z569⟩,⟨(R u84 Z1021 84),(R u119 (R u113 Z2612 113) 119),Z5519,(R u84 Z1021 84)⟩,⟨(R Z1443 u76 76),Z3047,(R Z1443 u76 76),(R Z1443 u76 76)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R u40 (R u39 Z2035 39) 40),Z3415,(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z712,(R u109 Z2358 109),Z4556,Z712⟩,⟨(R u86 (R u84 Z1221 84) 86),Z2772,Z5712,(R u86 (R u84 Z1221 84) 86)⟩,⟨(R u93 Z1530 93),Z3090,(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩,⟨⟨(R u65 Z446 65),(R u106 Z2174 106),Z3560,(R u65 Z446 65)⟩,⟨(R u71 Z768 71),Z2480,Z4857,(R u71 Z768 71)⟩,⟨Z1317,(R Z2892 u104 104),Z5786,Z1317⟩,⟨Z1648,Z3195,Z1648,Z1648⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p507338 ok507338)
