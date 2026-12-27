import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s529665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727329366077) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 98966985670680) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705591) (lf 9150548917749667250206) (lf 69823216705591) (lf 69823216705591)) (lf 1810637)) (node (node (lf 81000833945388945089052676) (lf 116061638510497148659695712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1342130966160048138) (lf 6346382602065745772560) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 680003) (lf 8855274920576303972398) (lf 680003) (lf 680003)) (lf 1925349)) (node (node (lf 114909770817677) (lf 3326229) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864371) (lf 9150666003643397701648) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695887) (lf 8855401025763917086774) (lf 1695887) (lf 1695887)) (lf 17114685647)) (node (node (lf 10671579275) (lf 3514795) (lf 10671579275) (lf 10671579275)) (node (lf 138001528627387) (lf 6862972507520915324956) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376071255) (lf 8265105227498765598796) (lf 6376071255) (lf 6376071255)) (lf 65427854778423))) (node (node (node (lf 1335435) (lf 9445872513900345000124) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079196) (lf 864785697394393132) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691372703) (lf 9297942734051098345516) (lf 106115691372703) (lf 106115691372703)) (lf 17114603743)) (node (node (lf 7526974222789667537028) (lf 141304224686273) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812884109) (lf 7895981161854204739600) (lf 130304812884109) (lf 130304812884109)) (node (lf 14362984582) (lf 8855355985369596788782) (lf 14362984582) (lf 14362984582)) (lf 7986815079)) (node (node (lf 14161436819) (lf 3375401) (lf 14161436819) (lf 14161436819)) (node (lf 134702859493557) (lf 1008893184392282136) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 9371864826031473524794) (lf 53331750395921) (lf 53331750395921)) (lf 17248952557)) (node (node (lf 86322065875085) (lf 3482023) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426767385) (lf 9298167932724164952142) (lf 66526426767385) (lf 66526426767385)) (lf 140204310192311))) (node (node (node (lf 122887) (lf 141304358953183) (lf 122887) (lf 122887)) (node (lf 11745419399) (lf 1008906383028650038) (lf 11745419399) (lf 11745419399)) (node (lf 9371810785588751483038) (lf 7600923344060025405484) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106389051217826615441096736)) (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477585) (lf 8264961079325340647440) (lf 4362477585) (lf 4362477585)) (node (lf 13893197963) (lf 9372062977818008420398) (lf 13893197963) (lf 13893197963)) (lf 15906726091)) (node (node (lf 12147925139) (lf 3178813) (lf 12147925139) (lf 12147925139)) (node (lf 7986470967) (lf 918833285130780696) (lf 7986470967) (lf 7986470967)) (node (lf 132505178595529) (lf 7896125303430559924288) (lf 132505178595529) (lf 132505178595529)) (lf 16846348531)) (node (node (lf 2214846479) (lf 3449251) (lf 2214846479) (lf 2214846479)) (node (lf 103916399665325) (lf 8855220868584682405918) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904298930377) (lf 9372063005305799114848) (lf 136904298930377) (lf 136904298930377)) (lf 136905775554745))) (node (node (node (lf 1006739467) (lf 70927023841345) (lf 1006739467) (lf 1006739467)) (node (lf 1908903) (lf 1117015863829921888) (lf 1908903) (lf 1908903)) (node (lf 106115691421857) (lf 8855446056262632734764) (lf 106115691421857) (lf 106115691421857)) (lf 8302034753247350751392)) (node (node (lf 7600842271574581174410) (lf 3195149) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11289920815357227335731) (lf 7600977371862391160848) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14832738445) (lf 9150422830154240180278) (lf 14832738445) (lf 14832738445)) (lf 132507057627309)) (node (node (lf 10256777044239291924486) (lf 3178833) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 12953526455) (lf 963883575726948376) (lf 12953526455) (lf 12953526455)) (node (lf 1990867) (lf 9150666030031676768320) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 999903581619609742) (lf 112161125400643) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9298023808194401697948) (lf 9298023791147809767454) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1728715) (lf 2015350) (lf 1728715) (lf 1728715)) (lf 8523833403)))) (node (node (node (node (lf 90119) (lf 139105067180221) (lf 90119) (lf 90119)) (node (lf 88521357631633) (lf 112161125400600) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823216672815) (lf 9298167906335885885470) (lf 69823216672815) (lf 69823216672815)) (lf 14832738461)) (node (node (lf 81000834017453136398098436) (lf 116061638501487749844697152) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315267629) (lf 7526983229984559317008) (lf 7315267629) (lf 7315267629)) (node (lf 1646725) (lf 7379562416274619760686) (lf 1646725) (lf 1646725)) (lf 1925283)) (node (node (lf 7674638247921714299016) (lf 3277079) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 9372062961325334003728) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434573) (lf 8855446061760190873654) (lf 62127843434573) (lf 62127843434573)) (lf 139654084772046)) (node (node (lf 6862900449933387776138) (lf 3260771) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610995) (lf 7379517370382741323804) (lf 138001528610995) (lf 138001528610995)) (node (lf 16577667287) (lf 8855446073854818779212) (lf 16577667287) (lf 16577667287)) (lf 113038991888536552793096246))) (node (node (node (lf 872488965) (lf 2089087) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 864786790463569966) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 7084369473998944649260) (lf 140200686117023) (lf 140200686117023)) (lf 14967038111)) (node (node (lf 7527046286980976582788) (lf 141303419248833) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877965025420) (lf 9297933711458680799248) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712329) (lf 8855364992568851546158) (lf 1712329) (lf 1712329)) (lf 8121032777)) (node (node (lf 29139004465171) (lf 3195179) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 810742494416699416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843385361) (lf 8855446063959214129210) (lf 62127843385361) (lf 62127843385361)) (lf 17248952529)) (node (node (lf 103914654638229) (lf 3277173) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 9372080982320913285148) (lf 35738221912093) (lf 35738221912093)) (node (lf 12691900403601495359512) (lf 9372062995410194464846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1144050661371592886))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1368199) (lf 1368199)) (node (lf 319497) (lf 1008908582051905594) (lf 319497) (lf 319497)) (node (lf 35738356260897) (lf 9150449846254446313516) (lf 35738356260897) (lf 35738356260897)) (lf 123710025179297)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 8264979093723850162192) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162573) (lf 9297996781644673400884) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637)) (node (node (lf 810733704834072708) (lf 3244351) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841255) (lf 963870381587218456) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 8265069192104676802624) (lf 123709085556937) (lf 123709085556937)) (lf 16309182643)) (node (node (lf 4228112399) (lf 3359103) (lf 4228112399) (lf 4228112399)) (node (lf 139100906021037) (lf 7084369466302363254814) (lf 139100906021037) (lf 139100906021037)) (node (lf 778267) (lf 9372081032898448162936) (lf 778267) (lf 778267)) (lf 136905775325369))) (node (node (node (lf 10403029131) (lf 70927023743073) (lf 10403029131) (lf 10403029131)) (node (lf 1908901) (lf 1144037459110920259) (lf 1908901) (lf 1908901)) (node (lf 141300197744817) (lf 9298239971626505338924) (lf 141300197744817) (lf 141300197744817)) (lf 9445746396616225063072)) (node (node (lf 18143082831885) (lf 3326221) (lf 18143082831885) (lf 18143082831885)) (node (lf 102816619602099) (lf 9150503874056812068880) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116)) (node (node (lf 5972893705) (lf 3293521) (lf 5972893705) (lf 5972893705)) (node (lf 16711688377) (lf 1080981565829988376) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 9150503904843137646664) (lf 1777875) (lf 1777875)) (lf 16712114405)) (node (node (lf 18144022470673) (lf 138549404860483) (lf 18144022470673) (lf 18144022470673)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (lf 1663131) (lf 16980598971)))) (node (node (node (node (lf 1106053) (lf 141304224653501) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 123156241842200) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251527134608856891438) (lf 9372026940224896368670) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510338127)) (node (node (lf 95118293049483) (lf 141304358969569) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234829) (lf 6420241635954756255760) (lf 7315234829) (lf 7315234829)) (node (lf 14430101705) (lf 8855301942174068244526) (lf 14430101705) (lf 14430101705)) (lf 7852630117)) (node (node (lf 1204243) (lf 3375389) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1008892084880637976) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523123217) (lf 9372026953419035902006) (lf 44535523123217) (lf 44535523123217)) (lf 139654084542638)) (node (node (lf 33537319477269) (lf 3178861) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 8265006121918684200988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1777753) (lf 9298239989218691383372) (lf 1777753) (lf 1777753)) (lf 136905775538391))) (node (node (node (lf 9463472261) (lf 115457138711704186634616894) (lf 9463472261) (lf 9463472261)) (node (lf 3557072901) (lf 927840490224205876) (lf 3557072901) (lf 3557072901)) (node (lf 140200551866543) (lf 7896026213243641315372) (lf 140200551866543) (lf 140200551866543)) (lf 9371954918370892693662)) (node (node (lf 43432789811215) (lf 9482770506746634698944) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243183) (lf 7895990169053459496976) (lf 12819243183) (lf 12819243183)) (node (lf 14564335817) (lf 8855446057362144362542) (lf 14564335817) (lf 14564335817)) (lf 16712081641)) (node (node (lf 83417800140907063963435012) (lf 3326251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1008900880973791256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901283135817486237712) (lf 9372026955618059157562) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1990771)) (node (node (lf 121506572181645) (lf 3211639) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 8855211861385427648542) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564384969) (lf 9371954913417183887446) (lf 14564384969) (lf 14564384969)) (lf 66528440393817))) (node (node (node (lf 4899020805) (lf 17114783967) (lf 4899020805) (lf 4899020805)) (node (lf 466953) (lf 1117002666804314179) (lf 466953) (lf 466953)) (node (lf 96716463925156082222497824) (lf 7896125292435443646508) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 141302345474265)) (node (node (lf 113810124972175) (lf 3391749) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 8855301925681393827856) (lf 16174686381) (lf 16174686381)) (node (lf 13758980237) (lf 9150548929844295155764) (lf 13758980237) (lf 13758980237)) (lf 110016382146554406048989228)) (node (node (lf 5838675975) (lf 3375425) (lf 5838675975) (lf 5838675975)) (node (lf 855785096552530086) (lf 927843783054671896) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 132505178546321) (lf 9371873836529263165504) (lf 132505178546321) (lf 132505178546321)) (lf 13724936103172250681444)) (node (node (lf 122606352326799) (lf 3539327) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 8264961087021922041886) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810643) (lf 1310752) (lf 1810643) (lf 1810643)) (lf 9445854497302812360920))) (node (node (node (lf 1155085) (lf 70926889590881) (lf 1155085) (lf 1155085)) (node (lf 1515657) (lf 774698303697911824) (lf 1515657) (lf 1515657)) (node (lf 141300197695649) (lf 7896026214343152943150) (lf 141300197695649) (lf 141300197695649)) (lf 827459)) (node (node (lf 88520417992845) (lf 3260687) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 9150512881256066826256) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448463) (lf 8265060179407863906358) (lf 14027448463) (lf 14027448463)) (lf 9298226494919463764140)) (node (node (lf 2080612379) (lf 3227993) (lf 2080612379) (lf 2080612379)) (node (lf 4228358203) (lf 1117015860944044056) (lf 4228358203) (lf 4228358203)) (node (lf 2007257) (lf 9298167929425630068808) (lf 2007257) (lf 2007257)) (lf 2023543)) (node (node (lf 35736342749201) (lf 774698305241579536) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823350956091) (lf 8855355976573503766558) (lf 69823350956091) (lf 69823350956091)) (lf 8389402717) (lf 16846250171)))) (node (node (node (node (lf 1138823) (lf 139104664395965) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 1008895937198424092) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405495) (lf 7527055302971760164908) (lf 106115691405495) (lf 106115691405495)) (lf 8523604047)) (node (node (lf 112711552868493) (lf 141304224751857) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 7084324422609508073488) (lf 130304007577741) (lf 130304007577741)) (node (lf 14362984648) (lf 8265042160611307880494) (lf 14362984648) (lf 14362984648)) (lf 1941733)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 819741997224149016) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 8855301948771138011194) (lf 53331750395977) (lf 53331750395977)) (lf 70926084186193)) (node (node (lf 85837127663781805736280084) (lf 3309933) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 9298059818845317169180) (lf 35738222026797) (lf 35738222026797)) (node (lf 48934106505241) (lf 8855401038958056620110) (lf 48934106505241) (lf 48934106505241)) (lf 136905775308983))) (node (node (node (lf 1155205) (lf 141304358985975) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 1116991671687995444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833759) (lf 8264979109117012951084) (lf 140200551833759) (lf 140200551833759)) (lf 70925010280529)) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819226767) (lf 9297942718657935556624) (lf 12819226767) (lf 12819226767)) (node (lf 15638143177) (lf 9150666020136072118318) (lf 15638143177) (lf 15638143177)) (lf 1925227)) (node (node (lf 10182836931262867980292) (lf 3277107) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228309043) (lf 1080959575597105176) (lf 4228309043) (lf 4228309043)) (node (lf 123709085573325) (lf 8855337980866691924032) (lf 123709085573325) (lf 123709085573325)) (lf 16577896691)) (node (node (lf 8117414157133615939732) (lf 3309943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714830349899919622172) (lf 7527055295275178770462) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136903762043081) (lf 9150666047623862812768) (lf 136903762043081) (lf 136903762043081)) (lf 113643749955258445145505848))) (node (node (node (lf 9731907717) (lf 2105473) (lf 9731907717) (lf 9731907717)) (node (lf 1368229) (lf 1008919577168183374) (lf 1368229) (lf 1368229)) (node (lf 96718788228421268019740704) (lf 9371864818334892130348) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 123709622460577)) (node (node (lf 113811198828687) (lf 3490053) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497320592) (lf 7896107262643771342864) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027432077) (lf 9298276004821570879540) (lf 14027432077) (lf 14027432077)) (lf 139104127639757)) (node (node (lf 10256777031044749737990) (lf 3547567) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 1107989974220161190) (lf 1144019866924613656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8855446076609906966672) (lf 8855446067257749012544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13724936101522781798452)) (node (node (lf 855771900802187406) (lf 10939293720) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100905971885) (lf 8855274911780210950174) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827027) (lf 1704016) (lf 1827027) (lf 1827027)) (lf 9445854497302006923448))) (node (node (node (lf 24740957888517) (lf 70926621089889) (lf 24740957888517) (lf 24740957888517)) (node (lf 3959808045) (lf 918813493921251344) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595480224) (lf 7084387489496965791790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 942187)) (node (node (lf 114909770817679) (lf 3195157) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929043885775664726162) (lf 8855446040869469945872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1695947) (lf 7896134305132256542774) (lf 1695947) (lf 1695947)) (lf 16175161519)) (node (node (lf 10537361555) (lf 3359067) (lf 10537361555) (lf 10537361555)) (node (lf 3959840795) (lf 1144052852273938456) (lf 3959840795) (lf 3959840795)) (node (lf 1810581) (lf 9298276015816687157320) (lf 1810581) (lf 1810581)) (lf 66528440148023)) (node (node (lf 53328528777233) (lf 1116971880478695440) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956079) (lf 8855364983772758523934) (lf 69823350956079) (lf 69823350956079)) (lf 1843421) (lf 70926889558125))))) (node (node (node (node (node (lf 90117) (lf 141304224768245) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820312) (lf 98960543219736) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 34638576082975) (lf 9371909846634584522782) (lf 34638576082975) (lf 34638576082975)) (lf 2072797)) (node (node (lf 81000834017446539126980612) (lf 116061638510497148659695680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1342130966965354506) (lf 6346391609265000529936) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1679561) (lf 9150422825756193669166) (lf 1679561) (lf 1679561)) (lf 1990885)) (node (node (lf 114910844559501) (lf 3162391) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538661834773) (lf 9298239956233342550032) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712209) (lf 9150548930943806783542) (lf 1712209) (lf 1712209)) (lf 17114685615)) (node (node (lf 12550660251) (lf 3162467) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 7084333436405832597532) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986683991) (lf 8855401037858544992332) (lf 7986683991) (lf 7986683991)) (lf 113039213253971786519593046))) (node (node (node (lf 1335443) (lf 9445872513899808129212) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 864785690951942188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200686117047) (lf 7527082324569524437036) (lf 140200686117047) (lf 140200686117047)) (lf 15101321375)) (node (node (lf 7527046280383705464964) (lf 141303956250849) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 8264916043329066860560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646665) (lf 9150503890549486485550) (lf 1646665) (lf 1646665)) (lf 7986798631)) (node (node (lf 945853788618653843) (lf 3408169) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 103915996881045) (lf 1080950779503951896) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843418129) (lf 8265069188806141919290) (lf 62127843418129) (lf 62127843418129)) (lf 16175177937)) (node (node (lf 103914386186389) (lf 3178869) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 9371954881531346681884) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900407449987498056) (lf 9150666037728258162766) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1144050661371822294))) (node (node (node (lf 1122439) (lf 141304358953151) (lf 1122439) (lf 1122439)) (node (lf 12282290311) (lf 1116992774085738550) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588483047582) (lf 7896071249239915102252) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929471084095537184)) (node (node (lf 87420906365067) (lf 3260675) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583834161) (lf 9150404794865009737744) (lf 7583834161) (lf 7583834161)) (node (lf 15772246155) (lf 7896026217641687826484) (lf 15772246155) (lf 15772246155)) (lf 2056427)) (node (node (lf 99516339626117) (lf 3244349) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091763) (lf 1008905279020367896) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353743) (lf 8265060184905422045248) (lf 132506252353743) (lf 132506252353743)) (lf 16577880275)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665309) (lf 9297942726354516951070) (lf 103916399665309) (lf 103916399665309)) (node (lf 1117015867454570696) (lf 9372081019704308629600) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 141303956299993))) (node (node (node (lf 106507) (lf 70927023808625) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 1117015860944044099) (lf 1450149) (lf 1450149)) (node (lf 141300197744829) (lf 9150593961442522431532) (lf 141300197744829) (lf 141300197744829)) (lf 9445746397716005191840)) (node (node (lf 7600842271574581174406) (lf 3244301) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11289920813158069854226) (lf 7896125277042280857616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 15906480269) (lf 7379562420672666271798) (lf 15906480269) (lf 15906480269)) (lf 139104127590605)) (node (node (lf 2214797333) (lf 3211601) (lf 2214797333) (lf 2214797333)) (node (lf 16711622839) (lf 1008919572671741976) (lf 16711622839) (lf 16711622839)) (node (lf 1728659) (lf 9298239982621621616704) (lf 1728659) (lf 1728659)) (lf 139104933028069)) (node (node (lf 999903581552459918) (lf 113260637044803) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401632412) (lf 7527172388865490616350) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056403) (lf 2097280) (lf 2056403) (lf 2056403)) (lf 17114833147)))) (node (node (node (node (lf 155655) (lf 141304224719085) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 113260637044760) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216672799) (lf 9371954882630858309662) (lf 69823216672799) (lf 69823216672799)) (lf 16980353181)) (node (node (lf 86321394720907) (lf 141304359002337) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234853) (lf 7895918111459421437968) (lf 7315234853) (lf 7315234853)) (node (lf 1876173) (lf 7527136368864564609070) (lf 1876173) (lf 1876173)) (lf 1990819)) (node (node (lf 7674638256168252850316) (lf 3293463) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64325524299797) (lf 819740897712504856) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523155985) (lf 9150593966940080570422) (lf 44535523155985) (lf 44535523155985)) (lf 139654084772014)) (node (node (lf 1286173) (lf 3342691) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 8264961085922410414108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577650899) (lf 9150593979034708475980) (lf 16577650899) (lf 16577650899)) (lf 113039213253971785714155574))) (node (node (node (lf 1409359877) (lf 70927023792191) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 1008901984982138926) (lf 1368227) (lf 1368227)) (node (lf 105015911309487) (lf 7379517379178834346028) (lf 105015911309487) (lf 105015911309487)) (lf 17114587343)) (node (node (lf 1171471) (lf 9482770506747171700960) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 9371720687753653223440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777865) (lf 9298086850338686091310) (lf 1777865) (lf 1777865)) (lf 16175145189)) (node (node (lf 15944596496389) (lf 3244331) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857885867424759972) (lf 819749693805658136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 9150593969139103825978) (lf 62128917192721) (lf 62128917192721)) (lf 17248952497)) (node (node (lf 103914654638221) (lf 3309941) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 6420241643651337650206) (lf 68723839311917) (lf 68723839311917)) (node (lf 103972048137830297584074776) (lf 8855446079352376918102) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1144050111280234678))) (node (node (node (lf 1122313) (lf 17114816759) (lf 1122313) (lf 1122313)) (node (lf 303113) (lf 1080966176089964602) (lf 303113) (lf 303113)) (node (lf 70922862583869) (lf 9298023798844391161900) (lf 70922862583869) (lf 70922862583869)) (lf 123710025113761)) (node (node (lf 96216999387271) (lf 3326211) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686383) (lf 7527136352371890192400) (lf 16174686383) (lf 16174686383)) (node (lf 14027432139) (lf 7896125296833490157620) (lf 14027432139) (lf 14027432139)) (lf 68727060930605)) (node (node (lf 5838675987) (lf 3277119) (lf 5838675987) (lf 5838675987)) (node (lf 135802505322675) (lf 1008906378532012056) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353741) (lf 8855365002464456196160) (lf 132506252353741) (lf 132506252353741)) (lf 9224480056519836713138)) (node (node (lf 6375596047) (lf 3383707) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021021) (lf 7527091324072197799966) (lf 139100906021021) (lf 139100906021021)) (node (lf 1007643) (lf 1146892) (lf 1007643) (lf 1007643)) (lf 141303956283577))) (node (node (node (lf 13624254603) (lf 70927023743041) (lf 13624254603) (lf 13624254603)) (node (lf 1515697) (lf 1144050653250650179) (lf 1515697) (lf 1515697)) (node (lf 141300197744801) (lf 9372062976718496792620) (lf 141300197744801) (lf 141300197744801)) (lf 843877)) (node (node (lf 44531361898509) (lf 3162383) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945179827) (lf 7896134284241535614992) (lf 133602945179827) (lf 133602945179827)) (node (lf 1504253957957607498) (lf 8265042165009354391606) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 9298240007368016167084)) (node (node (lf 5973155865) (lf 3342673) (lf 5973155865) (lf 5973155865)) (node (lf 1116998273120780468) (lf 1117010363385823256) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2007251) (lf 8265105225299742343240) (lf 2007251) (lf 2007251)) (lf 16712114357)) (node (node (lf 35736342749213) (lf 139648916504643) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 9371846796239801221150) (lf 35738356244535) (lf 35738356244535)) (lf 2056347) (lf 17114816755)))) (node (node (node (node (lf 1138821) (lf 141304224522429) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 123151745310744) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251527134608856825886) (lf 9298275992726942973982) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8523620447)) (node (node (lf 112709673787525) (lf 141304358969537) (lf 112709673787525) (lf 112709673787525)) (node (lf 59927477723149) (lf 6641602564839673528336) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181575) (lf 9150449847353957941294) (lf 13893181575) (lf 13893181575)) (lf 15906709733)) (node (node (lf 172051) (lf 3391773) (lf 172051) (lf 172051)) (node (lf 103915996995749) (lf 1080949679992307736) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192783) (lf 9372062982216054931510) (lf 62128917192783) (lf 62128917192783)) (lf 139653681889454)) (node (node (lf 33537319477261) (lf 3195245) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004372998078618) (lf 8855301932278463594524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526963769431) (lf 9372026965513663807564) (lf 66526963769431) (lf 66526963769431)) (lf 136905775538359))) (node (node (node (lf 10000343173) (lf 14093889002893577273406) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 963869282075697204) (lf 12148121765) (lf 12148121765)) (node (lf 140200551866527) (lf 8264961094718503436332) (lf 140200551866527) (lf 140200551866527)) (lf 1843297)) (node (node (lf 43432789794827) (lf 9482770504547611443392) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879702671) (lf 8264925050528321617936) (lf 11879702671) (lf 11879702671)) (node (lf 14027399305) (lf 9150593962542034059310) (lf 14027399305) (lf 14027399305)) (lf 16175145161)) (node (node (lf 10182728842672787832836) (lf 3162419) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424645268) (lf 1080958476085461016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461298487312) (lf 7527172407557188288576) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7986913395)) (node (node (lf 121508719730837) (lf 3228023) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 6715398556030482104350) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711885015) (lf 9298239994716249522262) (lf 16711885015) (lf 16711885015)) (lf 70926621139033))) (node (node (node (lf 4899151881) (lf 17114783935) (lf 4899151881) (lf 4899151881)) (node (lf 860217) (lf 963882481382768716) (lf 860217) (lf 860217)) (node (lf 96718788228421268288241712) (lf 8265060173910305767468) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 123709890961569)) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953460881) (lf 9298023783451228373008) (lf 12953460881) (lf 12953460881)) (node (lf 130305886871693) (lf 9298122882434240004148) (lf 130305886871693) (lf 130305886871693)) (lf 110016824881924623630434348)) (node (node (lf 5838921753) (lf 3408193) (lf 5838921753) (lf 5838921753)) (node (lf 1107989974287311026) (lf 1135009369000722456) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8855446076609906966728) (lf 8855401031261475225664) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 112434676557187077582389300)) (node (node (lf 122608365609119) (lf 3178881) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472877) (lf 8855256897381701435422) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810635) (lf 1458226) (lf 1810635) (lf 1810635)) (lf 9445854497302812360888))) (node (node (node (lf 15944059559941) (lf 70926889525345) (lf 15944059559941) (lf 15944059559941)) (node (lf 1908921) (lf 783705503086870544) (lf 1908921) (lf 1908921)) (node (lf 141300197630113) (lf 8264961095818015064110) (lf 141300197630113) (lf 141300197630113)) (lf 876647)) (node (node (lf 97316511015053) (lf 3293455) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213598867) (lf 8265105194513416765456) (lf 133603213598867) (lf 133603213598867)) (node (lf 14966989007) (lf 8855355989767643299894) (lf 14966989007) (lf 14966989007)) (lf 9298240007367613317292)) (node (node (lf 3959660571) (lf 3277145) (lf 3959660571) (lf 3959660571)) (node (lf 4094124083) (lf 1135030259721961496) (lf 4094124083) (lf 4094124083)) (node (lf 1777813) (lf 9371954905720602493000) (lf 1777813) (lf 1777813)) (lf 69827109511255)) (node (node (lf 53330676293663) (lf 963849490866397200) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211759) (lf 9150503881753393463326) (lf 35738356211759) (lf 35738356211759)) (lf 6510321693) (lf 9372081034555501134010)))) (node (node (node (node (lf 1204359) (lf 139104127525053) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 1116978477548462108) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405487) (lf 7600842279266732589100) (lf 106115691405487) (lf 106115691405487)) (lf 6375989279)) (node (node (lf 112710479093893) (lf 141304224751841) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 7379472327789397770256) (lf 103915460010125) (lf 103915460010125)) (node (lf 117661570236550) (lf 8855337970971087274030) (lf 117661570236550) (lf 117661570236550)) (lf 15906676901)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 864777994168942616) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 8265042167208377647162) (lf 62127843418185) (lf 62127843418185)) (lf 62129722499121)) (node (node (lf 85837127663780156267462668) (lf 3342701) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 9150548916650155622428) (lf 35738222026781) (lf 35738222026781)) (node (lf 66526426882073) (lf 9298122896727891165262) (lf 66526426882073) (lf 66526426882073)) (lf 140204310421719))) (node (node (node (lf 11074183301) (lf 17249067259) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 837769597188259894) (lf 6912598055) (lf 6912598055)) (node (lf 7084410014100092207262) (lf 8855274919476792344620) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287299617)) (node (node (lf 81605370723237347941498886) (lf 3195139) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780697969049742) (lf 9371729694952907980816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893214411) (lf 9298239972726016966702) (lf 13893214411) (lf 13893214411)) (lf 893035)) (node (node (lf 10182836931263069331460) (lf 3309875) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65425170161715) (lf 1135002771930857496) (lf 65425170161715) (lf 65425170161715)) (node (lf 132505178595533) (lf 9298059838636526469184) (lf 132505178595533) (lf 132505178595533)) (lf 16846332147)) (node (node (lf 8117414157133615939724) (lf 3342711) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714816837451367415836) (lf 7600842271570151194654) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101272265) (lf 9298240000213807661152) (lf 15101272265) (lf 15101272265)) (lf 141303956300021))) (node (node (node (lf 13490069641) (lf 70927023841401) (lf 13490069641) (lf 13490069641)) (node (lf 1450151) (lf 1117010366271782998) (lf 1450151) (lf 1450151)) (node (lf 96718788228420168508112928) (lf 9371873825534146887724) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 141302345441441)) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 8265042144118633463824) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 9372080995515052818484) (lf 121510062301325) (lf 121510062301325)) (lf 132507057823949)) (node (node (lf 10256777044239291973650) (lf 3375433) (lf 10256777044239291973650) (lf 10256777044239291973650)) (node (lf 4362543129) (lf 963882476215304216) (lf 4362543129) (lf 4362543129)) (node (lf 8855446076609906933904) (lf 9150593972437638709312) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13724936103172250566708)) (node (node (lf 999887088878043278) (lf 89620667195420) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 139100905906333) (lf 7600923336363444011038) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827019) (lf 1769560) (lf 1827019) (lf 1827019)) (lf 9445854496202495295672))) (node (node (node (lf 42334217674757) (lf 70926621089857) (lf 42334217674757) (lf 42334217674757)) (node (lf 7181131823) (lf 963849490866044944) (lf 7181131823) (lf 7181131823)) (node (lf 9445602264933327044768) (lf 7527109347266800336942) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 876611)) (node (node (lf 114910844559503) (lf 3227925) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061900174174208146) (lf 9150593946049359642640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 13893197967) (lf 8265069186607118663734) (lf 13893197967) (lf 13893197967)) (lf 17114734799)) (node (node (lf 10537361547) (lf 3318163) (lf 10537361547) (lf 10537361547)) (node (lf 8254873651) (lf 8264852999531353325596) (lf 8254873651) (lf 8254873651)) (node (lf 2007189) (lf 7896134317226884448332) (lf 2007189) (lf 2007189)) (lf 65428660084791)) (node (node (lf 53328528744465) (lf 89620666875928) (lf 53328528744465) (lf 53328528744465)) (node (lf 69823350956063) (lf 9150512888952648220702) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037) (lf 70926889558077))))) (node (node (node (node (node (lf 155653) (lf 141304224768189) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 102265520603160) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216705583) (lf 8855446048566051340318) (lf 69823216705583) (lf 69823216705583)) (lf 1810589)) (node (node (lf 81000834017453136398098442) (lf 116061638510497148659564608) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1342130966965370890) (lf 6420178585559972954128) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 15369609417) (lf 9297996778346138517550) (lf 15369609417) (lf 15369609417)) (lf 1876131)) (node (node (lf 114910844690577) (lf 3211543) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325524299827) (lf 9372026932528314974224) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523156041) (lf 9298122883533751631926) (lf 44535523156041) (lf 44535523156041)) (lf 15772278959)) (node (node (lf 12550627475) (lf 3195235) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 8855220867485170778140) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384979) (lf 9150548943038434689100) (lf 14564384979) (lf 14564384979)) (lf 113039213253971786519593014))) (node (node (node (lf 729663413244969092) (lf 9335178535360133824700) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1008911880453079184) (lf 1008900885470511148) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691307167) (lf 7896017206044386557996) (lf 106115691307167) (lf 106115691307167)) (lf 14967038159)) (node (node (lf 7527046286980976582794) (lf 141303956250817) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877965025444) (lf 8855211853688846254096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1477229061658451976) (lf 9371864819434403758126) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1612353544764842022)) (node (node (lf 1220629) (lf 3506473) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 1134993975837704216) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192777) (lf 9150548933142830039098) (lf 62128917192777) (lf 62128917192777)) (lf 16175177905)) (node (node (lf 103914386186381) (lf 3195253) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 9372026939125384740892) (lf 35738221977629) (lf 35738221977629)) (node (lf 12691792317210438467608) (lf 9298239990318203011150) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1144050661371822262))) (node (node (node (lf 11208351879) (lf 17249067231) (lf 11208351879) (lf 11208351879)) (node (lf 819750800901554310) (lf 1116992771199623222) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9371806279240076607646) (lf 8265006130714777223212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 106390194929471083827036192)) (node (node (lf 96216999387275) (lf 3285391) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 7084387473004291375120) (lf 11879702701) (lf 11879702701)) (node (lf 1053955576194228362) (lf 8264961099116549947444) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1925323)) (node (node (lf 12147990677) (lf 3277117) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669491) (lf 864791188308672536) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573265) (lf 8855355995265201438784) (lf 123709085573265) (lf 123709085573265)) (lf 16577880243)) (node (node (lf 34636831121423) (lf 3219847) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 9371729702649489375262) (lf 139100906021045) (lf 139100906021045)) (node (lf 761931) (lf 9298276037806919712880) (lf 761931) (lf 761931)) (lf 141303956299961))) (node (node (node (lf 122891) (lf 70927023808609) (lf 122891) (lf 122891)) (node (lf 1515685) (lf 1135030262339436640) (lf 1515685) (lf 1515685)) (node (lf 106115691389089) (lf 9298167914032467279916) (lf 106115691389089) (lf 106115691389089)) (lf 9445746397716005126304)) (node (node (lf 7600842271574514024582) (lf 3260685) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920815357093109778) (lf 8265060158517142978576) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130306960629901) (lf 7527136373262611120182) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 5972893717) (lf 3244369) (lf 5972893717) (lf 5972893717)) (node (lf 12953526453) (lf 1135020364117164056) (lf 12953526453) (lf 12953526453)) (node (lf 16309215443) (lf 9372026958916594040896) (lf 16309215443) (lf 16309215443)) (lf 16980582645)) (node (node (lf 1318945) (lf 123156241842243) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 8265042151815214858270) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1728667) (lf 16980599027)))) (node (node (node (node (lf 155659) (lf 141304224719037) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 117658683621400) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216607263) (lf 9150666011339979096094) (lf 69823216607263) (lf 69823216607263)) (lf 1826911)) (node (node (lf 95117487743115) (lf 141304359002305) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094009357) (lf 8264852992934283558928) (lf 4094009357) (lf 4094009357)) (node (lf 15369609349) (lf 7600923345159537033262) (lf 15369609349) (lf 15369609349)) (lf 133056612303010)) (node (node (lf 7674638256168252850312) (lf 3326231) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93091568025198314593222676) (lf 927827290380009496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 9298167919530025418806) (lf 53331750412361) (lf 53331750412361)) (lf 131957100495022)) (node (node (lf 33537319477275) (lf 3359079) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261234) (lf 9297996768450533867548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16577716439) (lf 9371954907919625748556) (lf 16577716439) (lf 16577716439)) (lf 113039213249465437307715638))) (node (node (node (lf 1409392645) (lf 14093889002893577470046) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 7527091331768779194412) (lf 105015911309471) (lf 105015911309471)) (lf 14966972575)) (node (node (lf 43431850270727) (lf 9482770506747171700928) (lf 43431850270727) (lf 43431850270727)) (node (lf 1433647) (lf 6862972500923845558288) (lf 1433647) (lf 1433647)) (node (lf 1908937) (lf 9371873826633658515502) (lf 1908937) (lf 1908937)) (lf 16712016101)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 837764092583575576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461298487368) (lf 9298167921729048674362) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16174948529)) (node (node (lf 121506840682637) (lf 3342709) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 7084324430306089467934) (lf 68723839311901) (lf 68723839311901)) (node (lf 12691900407449987383320) (lf 9150593984532266614870) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2039929))) (node (node (node (lf 1140924421) (lf 140204578889919) (lf 1140924421) (lf 1140924421)) (node (lf 466993) (lf 1008911880586788928) (lf 466993) (lf 466993)) (node (lf 70922862583841) (lf 9371810775139363586092) (lf 70922862583841) (lf 70922862583841)) (lf 141302345490593)) (node (node (lf 113809185431687) (lf 3350935) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460909) (lf 7600923328666862616592) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082829) (lf 7896134304032744914996) (lf 114912724082829) (lf 114912724082829)) (lf 110016824881924623630630988)) (node (node (lf 3691241497) (lf 3326271) (lf 3691241497) (lf 3691241497)) (node (lf 135801968418983) (lf 1080963973643681816) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353737) (lf 9150512907644345892928) (lf 132506252353737) (lf 132506252353737)) (lf 2007157)) (node (node (lf 105014166282395) (lf 3473791) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 7600878300367170224158) (lf 106115557138605) (lf 106115557138605)) (node (lf 104576584825608356753915930) (lf 1163278) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956185305))) (node (node (node (lf 10403045515) (lf 70927023611969) (lf 10403045515) (lf 10403045515)) (node (lf 1450121) (lf 702640708586242064) (lf 1450121) (lf 1450121)) (node (lf 106115557105825) (lf 9297969756748374245422) (lf 106115557105825) (lf 106115557105825)) (lf 876645)) (node (node (lf 44532435656719) (lf 3211535) (lf 44532435656719) (lf 44532435656719)) (node (lf 102816485367955) (lf 8265069165716397735952) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448523) (lf 9298059833138968330294) (lf 14027448523) (lf 14027448523)) (lf 8855504637150434525356)) (node (node (lf 48930482233365) (lf 3178841) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1135024762163740696) (lf 1531963) (lf 1531963)) (node (lf 1728661) (lf 8855446071655795523656) (lf 1728661) (lf 1728661)) (lf 16980549813)) (node (node (lf 18144022437905) (lf 79169333690384) (lf 18144022437905) (lf 18144022437905)) (node (lf 35738356244527) (lf 7896125284738862252062) (lf 35738356244527) (lf 35738356244527)) (lf 9224371956932425629850) (lf 17114816699)))) (node (node (node (node (lf 1204357) (lf 139104664527069) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 136347495456792) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608588390430) (lf 6862972516317008347180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510338079)) (node (node (lf 95118293082253) (lf 141304358904033) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 6715389541134645952528) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430052487) (lf 9298023799943902789678) (lf 14430052487) (lf 14430052487)) (lf 1908965)) (node (node (lf 3422724115) (lf 3440925) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 1134992876326060056) (lf 103915996995733) (lf 103915996995733)) (node (lf 53331750412305) (lf 9372080996614564446262) (lf 53331750412305) (lf 53331750412305)) (lf 1974385)) (node (node (lf 33537050976269) (lf 3244397) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 9150449837458353291292) (lf 1548349) (lf 1548349)) (node (lf 53332287348761) (lf 9372062994310682837068) (lf 53332287348761) (lf 53332287348761)) (lf 140204444672215))) (node (node (node (lf 1122437) (lf 14093889002893308837950) (lf 1122437) (lf 1122437)) (node (lf 15369347237) (lf 1008905283517022260) (lf 15369347237) (lf 15369347237)) (node (lf 105015642808479) (lf 9150404810258172526636) (lf 105015642808479) (lf 105015642808479)) (lf 53332690018385)) (node (node (lf 43433863667727) (lf 9482761497348356702400) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 8855220860888101011472) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564335817) (lf 9298167915131978907694) (lf 14564335817) (lf 14564335817)) (lf 16712016073)) (node (node (lf 10182836931263069331474) (lf 3195187) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1499191) (lf 864786790262095896) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298454544) (lf 7600959383852160712768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7852679219)) (node (node (lf 121508719730829) (lf 3252619) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 7084333437505344225310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709622509769) (lf 9298276023513268551766) (lf 123709622509769) (lf 123709622509769)) (lf 70926621122649))) (node (node (node (lf 9731907719) (lf 17114587327) (lf 9731907719) (lf 9731907719)) (node (lf 860169) (lf 1008918477656555596) (lf 860169) (lf 860169)) (node (lf 96718788228421268288241696) (lf 8855355984270085161004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141302345474209)) (node (node (lf 113810124955787) (lf 3424517) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174817457) (lf 9371810759746200797200) (lf 16174817457) (lf 16174817457)) (node (lf 14832771277) (lf 8855446060660679245876) (lf 14832771277) (lf 14832771277)) (lf 110016824868412175078228012)) (node (node (lf 5838921759) (lf 3506497) (lf 5838921759) (lf 5838921759)) (node (lf 1107986675685277862) (lf 1008911876090232856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8265082710607389065360) (lf 9150548936441364922432) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13724936103172250681396)) (node (node (lf 105014032031887) (lf 3211649) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 9150404802561591132190) (lf 139101174472861) (lf 139101174472861)) (node (lf 2056413) (lf 1540156) (lf 2056413) (lf 2056413)) (lf 9445854497302812229816))) (node (node (node (lf 24740152582149) (lf 70926889525313) (lf 24740152582149) (lf 24740152582149)) (node (lf 1908873) (lf 810727101253746704) (lf 1908873) (lf 1908873)) (node (lf 9445602264933595545776) (lf 9297978763947629002798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942183)) (node (node (lf 114908697059469) (lf 3326223) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 8855401004873196158992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609573945487) (lf 9150503894947532996662) (lf 122609573945487) (lf 122609573945487)) (lf 17114734827)) (node (node (lf 85231410240267290920763402) (lf 3293529) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124059) (lf 1144037459110920216) (lf 4094124059) (lf 4094124059)) (node (lf 16443449493) (lf 9298239987019668127816) (lf 16443449493) (lf 16443449493)) (lf 69827109511223)) (node (node (lf 18143888220177) (lf 1008895936393117712) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356211743) (lf 9371864810638310735902) (lf 35738356211743) (lf 35738356211743)) (lf 6241755165) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 9445872513900345131228) (lf 1335431) (lf 1335431)) (node (lf 864779649745649808) (lf 1008895937332641822) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691405471) (lf 8264925065921484406828) (lf 106115691405471) (lf 106115691405471)) (lf 15101321431)) (node (node (lf 112711552966797) (lf 141304224751809) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 7527046280379342618640) (lf 130304812884133) (lf 130304812884133)) (node (lf 13826064518) (lf 9371846805035894243374) (lf 13826064518) (lf 13826064518)) (lf 2007269)) (node (node (lf 14161191059) (lf 3244321) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 918821190502694936) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 8855337977568157040698) (lf 44535388905489) (lf 44535388905489)) (lf 13577380161132188991536)) (node (node (lf 85837127663781805736230924) (lf 3285391) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504349) (lf 9298122869240100470812) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287234073) (lf 8855446074954330406990) (lf 53332287234073) (lf 53332287234073)) (lf 140204310421687))) (node (node (node (lf 1220741) (lf 141304358985919) (lf 1220741) (lf 1220741)) (node (lf 6912663591) (lf 918834390481076278) (lf 6912663591) (lf 6912663591)) (node (lf 9371810785588751548590) (lf 7379562415175108132908) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 70925010280481)) (node (node (lf 81605370723245044590043146) (lf 3219847) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 4362477615) (lf 7896017190651223769104) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 9372026949020989390894) (lf 15772262603) (lf 15772262603)) (lf 1941739)) (node (node (lf 99516339626131) (lf 3326259) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405351) (lf 819754091852234776) (lf 3691405351) (lf 3691405351)) (node (lf 114912858316945) (lf 9371846814931498893376) (lf 114912858316945) (lf 114912858316945)) (lf 16443662547)) (node (node (lf 8117414155484147122316) (lf 3375481) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187765) (lf 7895990176750040891422) (lf 106115557187765) (lf 106115557187765)) (node (lf 16711950553) (lf 9372026976508780085344) (lf 16711950553) (lf 16711950553)) (lf 136905775554793))) (node (node (node (lf 900799099506311300) (lf 70927023841393) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515687) (lf 1117010363385823299) (lf 1515687) (lf 1515687)) (node (lf 106115691421881) (lf 9150548925446248644652) (lf 106115691421881) (lf 106115691421881)) (lf 141302345375905)) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 8855337954478412857360) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323533) (lf 7896044233139708969014) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091597)) (node (node (lf 10256777044238889271302) (lf 3424585) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 8120639513) (lf 1008918473160097816) (lf 8120639513) (lf 8120639513)) (node (lf 8855446076609772716176) (lf 9298167925027583557696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16712114419)) (node (node (lf 999903581619609754) (lf 89620801413150) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7084401006900703232156) (lf 8265006123018195828766) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2056415) (lf 1933420) (lf 2056415) (lf 2056415)) (lf 2056315))) (node (node (node (lf 42334217805837) (lf 70926620958785) (lf 42334217805837) (lf 42334217805837)) (node (lf 1342104577880981514) (lf 1008885487810838544) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 9445602263833815416992) (lf 7600896323561772761134) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 942147)) (node (node (lf 88520417976457) (lf 3277077) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 9371873831031705026614) (lf 1827023) (lf 1827023)) (lf 17114734767)) (node (node (lf 12550643867) (lf 3440993) (lf 12550643867) (lf 12550643867)) (node (lf 105016045559987) (lf 9297870667660967264284) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098999269854691476) (lf 8855365009061525962828) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 69826975162455)) (node (node (lf 53330676293657) (lf 89620801110040) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576148527) (lf 9298086841542593069086) (lf 34638576148527) (lf 34638576148527)) (lf 16980386013) (lf 70926889492541))))) (node (node (node (node (node (lf 548869) (lf 139105067245757) (lf 548869) (lf 548869)) (node (lf 87046201075363972785569808) (lf 105564055535640) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 69823216705567) (lf 9150593953745941037086) (lf 69823216705567) (lf 69823216705567)) (lf 16980353229)) (node (node (lf 81000834017453136196747268) (lf 116061638510494949099438144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 7084261372214724771856) (lf 1417261) (lf 1417261)) (node (lf 1876169) (lf 9371783754641110941742) (lf 1876169) (lf 1876169)) (lf 1990891)) (node (node (lf 7674566190327676371080) (lf 3227927) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412517) (lf 9298275985030361579536) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 9371909859828724056118) (lf 53331750412365) (lf 53331750412365)) (lf 17114456239)) (node (node (lf 12550627467) (lf 3228003) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 9297942725255005323292) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967054551) (lf 9298122895628379537484) (lf 14967054551) (lf 14967054551)) (lf 113039213253971786519461942))) (node (node (node (lf 1089541) (lf 9445872510601273245884) (lf 1089541) (lf 1089541)) (node (lf 1008911880453062800) (lf 864786796906020910) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200686117039) (lf 9371756731943835041836) (lf 140200686117039) (lf 140200686117039)) (lf 17114587351)) (node (node (lf 7527046286980775231620) (lf 141303956119745) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 9150359758868735950864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12101532535098593320968) (lf 8265069182209072152622) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 8121098345)) (node (node (lf 15944596496403) (lf 3162411) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460757) (lf 1144001175226662936) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750363153) (lf 9371909862027747311674) (lf 53331750363153) (lf 53331750363153)) (lf 17248952553)) (node (node (lf 88521223348365) (lf 3228021) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 9372062967922403770396) (lf 68723839311925) (lf 68723839311925)) (node (lf 12691900407449987498008) (lf 9298276019115222040654) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1117028513516011702))) (node (node (node (lf 1171591) (lf 17249067199) (lf 1171591) (lf 1171591)) (node (lf 466983) (lf 900822190994817082) (lf 466983) (lf 466983)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (lf 141302345490649)) (node (node (lf 113809185431691) (lf 3293443) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460911) (lf 7896044212248988041232) (lf 12953460911) (lf 12953460911)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 12147925125) (lf 3211583) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 918834384642424856) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595473) (lf 7896134310629814681664) (lf 132505178595473) (lf 132505178595473)) (lf 16846315699)) (node (node (lf 2080595983) (lf 3416479) (lf 2080595983) (lf 2080595983)) (node (lf 103916399599773) (lf 9297969747952281223198) (lf 103916399599773) (lf 103916399599773)) (node (lf 761883) (lf 9372063014101892137072) (lf 761883) (lf 761883)) (lf 136905775456473))) (node (node (node (lf 9597722763) (lf 70927023808577) (lf 9597722763) (lf 9597722763)) (node (lf 1351817) (lf 1144037461594194016) (lf 1351817) (lf 1351817)) (node (lf 106115691323553) (lf 9371954890327439704108) (lf 106115691323553) (lf 106115691323553)) (lf 9445746397715736690848)) (node (node (lf 1187857) (lf 3293453) (lf 1187857) (lf 1187857)) (node (lf 11289920815357227327506) (lf 8855355968876922372112) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 8707854109071898132620) (lf 7896071254737473241142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127393965)) (node (node (lf 5972959257) (lf 3260753) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 1008923970718318616) (lf 16711622837) (lf 16711622837)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (lf 139104933028021)) (node (node (lf 18144022470681) (lf 131952334995523) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 8855337962174994251806) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056395) (lf 16980599019)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304224653533) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 106113677910161) (lf 117653516083224) (lf 106113677910161) (lf 106113677910161)) (node (lf 96111964126363120197550110) (lf 9298239963929923944478) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6510338135)) (node (node (lf 112709673787531) (lf 141304358969585) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315365933) (lf 8855148803294062952464) (lf 7315365933) (lf 7315365933)) (node (lf 125358017413252) (lf 8265006131814288850990) (lf 125358017413252) (lf 125358017413252)) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3195163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447603) (lf 963856087935844376) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434569) (lf 9371954895824997842998) (lf 62127843434569) (lf 62127843434569)) (lf 1144046262452601006)) (node (node (lf 18143888187405) (lf 3457383) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004373065261210) (lf 7600923335263932383260) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101266) (lf 9150666036628746534988) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204444672243))) (node (node (node (lf 9592469058911473827845) (lf 14093889002893577470014) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 3020201989) (lf 918833290969448500) (lf 3020201989) (lf 3020201989)) (node (lf 105015911243935) (lf 7600878308063751618604) (lf 105015911243935) (lf 105015911243935)) (lf 17114587295)) (node (node (lf 25840603766799) (lf 9482770506747171569856) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243471) (lf 7084333429808762830864) (lf 4228243471) (lf 4228243471)) (node (lf 1646729) (lf 9150548926545760272430) (lf 1646729) (lf 1646729)) (lf 15638241481)) (node (node (lf 29139004465157) (lf 3309867) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 864785690750451736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553310987325458780586000) (lf 9298239979323086733370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445818463007429755056)) (node (node (lf 103914386137229) (lf 3162487) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 8264916051025648255006) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (lf 70926621139061))) (node (node (node (lf 1677795333) (lf 17114816703) (lf 1677795333) (lf 1677795333)) (node (lf 401417) (lf 1117002669690388552) (lf 401417) (lf 401417)) (node (lf 70922862567457) (lf 7600977387255553949740) (lf 70922862567457) (lf 70922862567457)) (lf 123709890961617)) (node (node (lf 96217938927759) (lf 3375365) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 8265006115321614434320) (lf 11879686289) (lf 11879686289)) (node (lf 15906480331) (lf 8265069185507607035956) (lf 15906480331) (lf 15906480331)) (lf 110016824881924623630630956)) (node (node (lf 5838725145) (lf 3350935) (lf 5838725145) (lf 5838725145)) (node (lf 135802505322663) (lf 864793387331960856) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 9298086860234290741312) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867061)) (node (node (lf 105014166282383) (lf 3506559) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 7896026205547059920926) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827037) (lf 1212436) (lf 1827037) (lf 1827037)) (lf 141303956054201))) (node (node (node (lf 13624270987) (lf 70926889590897) (lf 13624270987) (lf 13624270987)) (node (lf 1908913) (lf 711647907975200784) (lf 1908913) (lf 1908913)) (node (lf 141300197728417) (lf 7527091332868290822190) (lf 141300197728417) (lf 141300197728417)) (lf 942181)) (node (node (lf 44532435656717) (lf 3244303) (lf 44532435656717) (lf 44532435656717)) (node (lf 133603213615283) (lf 8855364976076177129488) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712335) (lf 7896125297933001785398) (lf 1712335) (lf 1712335)) (lf 9298240007368015970476)) (node (node (lf 1269787) (lf 3211609) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 1080987063388209176) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810649) (lf 9150593976835685220424) (lf 1810649) (lf 1810649)) (lf 9298276040563618513076)) (node (node (lf 53328528793625) (lf 774708755769425936) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356244511) (lf 8265060166213724373022) (lf 35738356244511) (lf 35738356244511)) (lf 6510321741) (lf 16846315707)))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 138549404860440) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251522628260181950494) (lf 7084333445201925619756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8523604055)) (node (node (lf 112710479126669) (lf 141304358772929) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812916909) (lf 6862963493724590800912) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430101639) (lf 9371810776238875213870) (lf 14430101639) (lf 14430101639)) (lf 16443613413)) (node (node (lf 417811) (lf 3490077) (lf 417811) (lf 417811)) (node (lf 134702859460787) (lf 783713199668314136) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843434513) (lf 7527136375461634375738) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761)) (node (node (lf 85835946946058649289785356) (lf 3260781) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 9371810766343270563868) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526426882121) (lf 8265105228598277226574) (lf 66526426882121) (lf 66526426882121)) (lf 140204444672183))) (node (node (node (lf 10000375941) (lf 14093884496544902398014) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 1116991674574110772) (lf 15369412773) (lf 15369412773)) (node (lf 140200551833775) (lf 7084387488397454164012) (lf 140200551833775) (lf 140200551833775)) (lf 53332555800657)) (node (node (lf 81604190059559036492267526) (lf 3162371) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819226791) (lf 9150368766067990708240) (lf 12819226791) (lf 12819226791)) (node (lf 15638077641) (lf 9371954891426951331886) (lf 15638077641) (lf 15638077641)) (lf 1117024664621449416)) (node (node (lf 10182836929063844724740) (lf 3227955) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655859) (lf 1008901980485435416) (lf 3825655859) (lf 3825655859)) (node (lf 101553901350691461164236816) (lf 8265042170506912530496) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7986896947)) (node (node (lf 8117288054694580748428) (lf 3277175) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899919687724) (lf 7379481342685233922078) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904298930391) (lf 9372062999808240975958) (lf 136904298930391) (lf 136904298930391)) (lf 66528306077785))) (node (node (node (lf 13490004103) (lf 9445881521099733975230) (lf 13490004103) (lf 13490004103)) (node (lf 89464347826477860477239304) (lf 1144026466477916236) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 96718788228421268288176160) (lf 9150503889449974857772) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345441489)) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 7527172381168909221904) (lf 16174686353) (lf 16174686353)) (node (lf 15906513101) (lf 9298167918430513791028) (lf 15906513101) (lf 15906513101)) (lf 110016824881924623227781164)) (node (node (lf 10256632915856673882118) (lf 3522881) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 1107989974287311014) (lf 1116998268757737496) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8855378520966094717072) (lf 9298122889031309770816) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13724918087124272316468)) (node (node (lf 122608365592719) (lf 89619861889040) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 8264979101420431556638) (lf 103915996946589) (lf 103915996946589)) (node (lf 1810587) (lf 1556542) (lf 1810587) (lf 1810587)) (lf 9187586568371679461560))) (node (node (node (lf 42333143965709) (lf 70926889394241) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009300832780424) (lf 900799095143333904) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9445602264933595545760) (lf 9371765740242601426990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 843843)) (node (node (lf 97317584773263) (lf 3178773) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061901273753084066) (lf 9150548910053085855760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448463) (lf 9371864823832450269238) (lf 14027448463) (lf 14027448463)) (lf 16175161551)) (node (node (lf 10671595675) (lf 3342681) (lf 10671595675) (lf 10671595675)) (node (lf 4228341811) (lf 1144050653250650136) (lf 4228341811) (lf 4228341811)) (node (lf 2007261) (lf 9372026963314640552008) (lf 2007261) (lf 2007261)) (lf 66528440279095)) (node (node (lf 53328528777241) (lf 1080953530431176720) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956087) (lf 8265069173412979130398) (lf 69823350956087) (lf 69823350956087)) (lf 8389369885) (lf 68727732084845)))) (node (node (node (node (lf 1204363) (lf 9445872513900345131196) (lf 1204363) (lf 1204363)) (node (lf 1008894837821505680) (lf 783720897659125804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691372719) (lf 8855220876281263800364) (lf 106115691372719) (lf 106115691372719)) (lf 15101321423)) (node (node (lf 6346382602072256233604) (lf 141304224686305) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 7600833256674315042832) (lf 130303739076749) (lf 130303739076749)) (node (lf 14362935430) (lf 8265060175009817395246) (lf 14362935430) (lf 14362935430)) (lf 1876133)) (node (node (lf 12013756563) (lf 3277089) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 963857187447488536) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 9298059835337991585850) (lf 62128917192781) (lf 62128917192781)) (lf 16175177961)) (node (node (lf 103914654638235) (lf 3375473) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 9150593952646429409308) (lf 33539064438813) (lf 33539064438813)) (node (lf 66526963769369) (lf 9150593980134220103758) (lf 66526963769369) (lf 66526963769369)) (lf 135805995245751))) (node (node (node (lf 1105927) (lf 17249067255) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 963870386754863158) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588751548574) (lf 7527136367765052981292) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 70925010214945)) (node (node (lf 81605370723245044590043142) (lf 3227907) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4362477613) (lf 7896026197850478526480) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 9298276001523035996206) (lf 13758980235) (lf 13758980235)) (lf 16846266603)) (node (node (lf 10537312403) (lf 3424565) (lf 10537312403) (lf 10537312403)) (node (lf 7986405427) (lf 837768490630152216) (lf 7986405427) (lf 7986405427)) (node (lf 123709085573321) (lf 7600977398250670227520) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515)) (node (node (lf 1302559) (lf 3424633) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 8264925058224903012382) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711885001) (lf 9298276029010826690656) (lf 16711885001) (lf 16711885001)) (lf 136905775554777))) (node (node (node (lf 1138699) (lf 70927023841377) (lf 1138699) (lf 1138699)) (node (lf 1368201) (lf 1080987066810892384) (lf 1368201) (lf 1368201)) (node (lf 106115691421873) (lf 9298122878036193493036) (lf 106115691421873) (lf 106115691421873)) (lf 9445746397716005191888)) (node (node (lf 7600842263877932630150) (lf 3178765) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289668611578937106450) (lf 9371846788543219826704) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 15906611405) (lf 8855274924974350483510) (lf 15906611405) (lf 15906611405)) (lf 139104396091565)) (node (node (lf 10256777044239291973638) (lf 3359055) (lf 10256777044239291973638) (lf 10256777044239291973638)) (node (lf 12416639157) (lf 1080976068271767576) (lf 12416639157) (lf 12416639157)) (node (lf 1761491) (lf 9371954901322555981888) (lf 1761491) (lf 1761491)) (lf 16980549875)) (node (node (lf 8191210140627843104910) (lf 105564055560256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 8855301933377975222302) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1826971) (lf 1998964) (lf 1826971) (lf 1826971)) (lf 8523849851))) (node (node (node (lf 80999653353768227677749252) (lf 70926084087873) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1342130966965370924) (lf 1143993478645219344) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 614467) (lf 8264979110216524578862) (lf 614467) (lf 614467)) (lf 13060808272824844976194)) (node (node (lf 97317584773261) (lf 3293461) (lf 97317584773261) (lf 97317584773261)) (node (lf 1482805) (lf 9371954874934276915216) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 8265105215404137693238) (lf 14966972559) (lf 14966972559)) (lf 16174932143)) (node (node (lf 10671579283) (lf 3490145) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 7084324429206577840156) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761367) (lf 9150512914241415659596) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 87045020344130017658339344) (lf 94568939094040) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638576148511) (lf 8265105202209998159902) (lf 34638576148511) (lf 34638576148511)) (lf 15101304989) (lf 68727329366109))))))
set_option maxRecDepth 524288 in
private def p529665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56448288bd12523a467478283051e3a32747c02b1b9e00a46e580270d763a3641b8ddc9d1700ac6e78b591baa00a46e5804f004e001400180010e8a214c3d588370afe37740ac86bb051e242c14188c9125d06360b981c7009e0014000818d067e1cdc0ab8e8985ce3a1e4828781938a24d20c6c70f055e05bc0b9818b038e00ac6e780291b96013c128824f004e00140018001031a375441b8ddd0d760a3c1418781125e17240ab48378d32138c35e86ed014e1bc439085790af6008441087e50d191c3e1578dd702e6071c0158dcf009e0144002800300020a1c387833502ae240c48288b9117a25b44948935050619e41738dd3069615cc7438de08e1f0a1c15782ad02de05cc0e3802b1b9e013c02880050006000438781571206241445c88bd12da24a449a82830cf20b9c6e988370ae63a1e2bd8ddb1bbe160c741c7b10b511c3e14382af1bae0ab40b78173038e00ac6e7804d009e001400180010f02374c116811b106e37cc6ef873316b237543bb8e8305f20bfc2b98ddb0b061ec40ac8903120a241c48588b9117a230446489a3125223bc4dc8283017219b433986bb09d21d4c3c18ddd0ff620a43878de29d071ccc1578dd7055a01340278005000600043418e83017213a43898829108e378c3d78e8502b2241448588bd119224a44dc82830ce61e0a742c57f0b06376c25584989d0700a46e5804f004e0014001800111da23bc45e88c11252241c14181590d76160c6ee8ddb09c612ac24747778e6608b400380030d0e1ae435e82f90506377417f892712561a4440088b91182268c4c387530eee19fa5acc11b045a0c541be82f4906f00ac6e7811b045a0a1c6eb8173009e00a4128824f1bc206343a2885305f21dec18c870b0d1a0b4434c82a48f030abc6eb82ad02de05cc0e3804d009e00ac0148251049e00140018001067e3784429818d1baa1dec38984e9017223b447788bd118224a449a89070506056433c857f05ca1eac18287391bbd1dee002800300021a1c35c87ab050615fc49781590b932324485418d9bae37844298dd10b9617242e3839508c20674488891311ba234c4e48953106e11445ac416f831a37540b981c70056373c0148dcb009a013c0038005000600040b782870542377435d8283125224ac45e88c111da24144c380b9016e055c0ac84e9055a0abc19a857f1bae39e46f087811be61dec33f86911bbd05be0f281730316071c05580291b9601340258027000600040b780b711da22f449482850d721aec6ee869909c61bb405487230e4a04320b7c18d1baa062c0158dcf004e0ab41578dd702de3a066e98e7f82360c540a4416f831a37540b981c70056373c026804f000a000c000816f05fe0c9c6ef873505ca24d445e88ed120a02e40ab815909d20cd419f857f1bc239e64298e7882df06346ea81730316071c0158dcf009e0014000816f02ae241445e89351cfb0b9c22fc7351c9905be0f281c702de02ac0148dcb009a013c0258027000a000c0008335067e37844298e7b0886111c231845f08ba378c73e84e9017223ac47788b911822464483820502b218fc31e857f1bb2376c3d584d9096a1a0c2474e7d8e221c4c34086870d121af411c87a50d6209dc397824509b200640534e7b83b618a43168e798f561a1c3894e77828a373a73ac74505f939ce1418e7191be39be4e189269cdb39b44974e2386e6388a736c0bb11e723244794e6b90a61c4a734c8ed117a24d471b4e67860a0c0c6ffcdff1bbd39960b281369cc71b643464e61822a0c0c1b782e49cbf0abc72e4e199bae0ce41a08dd31c32378272ec0650181396e1b782e09cb3006c008831102910bbe17781489caf0c141724e55859e0422729c9291ca327144764e4f808e3732726c57b1bbd392e3d887889c9319b414382809c8f0abc01f8e45839202da721c6390f66168a720c9c5125138fe3a282f89c7b072471dc2af016d38ae33783e707c60bfc1b6837d1c5538e61c0880907c538de3378e3586e60b9209dc13b000a04d2719c11302c604d2718c46b1ba11f0e3e18de09c5f1af439086ea9c5b06fc05c4e2b85ca374a70cc6bd1c31232e46688ca9c53270c46f4e2785ae04226a6ce271a9a367c43d8d489a9b21e443f8d4c9c4f368c6ce887d1a95389617a8dd29c470a341414e218886375a387c6bd0e421c3a32dc65b1ba1032e164805501960422709c1171c25387e19c82e69c3b373470dc0eb0175386600e8de69c2f138c6e54e1588961fec1db4e13867238461bb82e68937128c274857f008e126a474c8cd11d1383e27b87230e1938360c781329c17046c0124e098fea1b52703c7390d2e1a322d7c5af1bb53816004800d02c112c62af858e82bf15fc2c1849b0962376a0adc41712922304483800b82b6002c0af47878f0e19d43c54e038fea1d443aa8691061638066ee88111ba937fe2bd8dce807b00f46e74dfd808e140424e4dfb8ae204cc0b28dda9bf312ac6ed4df78cd619cc36a4df58cde19e436a4df3866a0cfc6e9822d0e7e37c618e811b05f137be39987b10b061e1a6f6c745045a0bf41a6874505fa0bec1a2831304ed37ae6e58039014d37a6182830b1ba6373c116811b006e00926f3c7450d193796247803d0af913c639a867e8113011c27880de810b02140018088817f071405ec0bd001202fa07ac0f51b95) (ReplayFast.packedGroup 6 0xa0a13dc14503360ab40158dcf0052372c02780050006000434386890d721af43618ddd055e375c13d81af1baa0a3c1418929117a241474c833502ad09ee6ee802b1b9e15e4001827b1ba615ec6ef8eb31baa2094147880116fa0a0c5c6842d1252271474c427b9d223a7c45e89351cf905160cd82ad0056373c0148dcb06da0abc13d82791bae3abc7548335162a06bc6ea83731ba608b408d814505e92c56754833506da00ac6e7804d009e001400180011d62374c116811b0af62d6417e8ddf1baa1d143a385791bc23a940ac8907118223bc05c84e90e26211c6f188210ff62c52754c04d009e0014001800102ae241c48588c1119223bc4dc80b909d23aa2757c0291b960db40158dcf0d0e1a2475781af1baa0dcc6e9811b028a0bea757c6890d0e0db40158dcf1d7e0cd47588eae9d7f1af46ee86890d0e00a46e5836d0056373c026804f004e0014001800102ae240c4828907117222f44608991126a23bc05c84e91d6e3ab41fe8dd3023615ec17d8ddf062a3af64008dd487fb0db41b983fd1ba93ade35e8ddd0d021c5438888471bc61c646ec84d90952123a1fec02b1b9e00142bd8ddf0e6a092417f82e283370ab40b7802b1b9e01340278005000600041fe815712062414483890b117222f446088c91322268c49a898511de26e405c84e91d6e0db4157827b04f2375c75486870d121af46ee819b1ba6046c2bd82fb05fa377c17f831506961a446ea8de107423aee399875883371af46ee868106da062c0158dcf004e00141b98dd503361cdc17182ff1c9a1a4412486d51d5a131c284848f04ab12a46ec42498fea1fe41f084631bc5066e35e8ddd09d200ac6e7802904aa09240038de110a61c4438a8ead0bee066c48888dd131a15ec6ef86a509e31a442784eb98f5e393275bc02b1b9e0014000804f07fa055c0268003120e230447780b909d2242c46489b9120a22f449a8929055a0abc6eb8ea90d0e1a2435c86bd050637741478dd51cfa3ad66e98eb382360c541be82fa9cfb00ac6e780051cf93aa60158dcf1cd637842bd8ddf0e263a1441488470f0e1ebc6f143fd83160ab40158dcf009a013c002800300020cd4754836d07fa375c74c88bd134a3ac46e9822d02362d6417a82fd1baa0c7434387451bbe378475281591206241c48588b9118223244e988ef137202e42748ea69d6300a46e5836d066a02ac026804f00a2009c0028001067e0dcc6f08dd510a610f4222844708c6118473d8de31ba201a475886810d0e1eac3d2857f02b2240c45c891912da0814751863f09b23762758c0291b9601340278051004e000c000870b0e261c5427480b911d622e448c8961040a243c31f80a10a8e3762757cdd302360bf2756c6cf1d571a447264ea99d060cd40c582ad0056373c026804f000a000c0008e99117a269474f8dd302362d646ea877b1bc237cc6ef8ea502b2240c483890b1172230446489d311de26e405c84e91d4e1dde19a86bd0eee0a3c6ee4ea78e661c4c3868829108e1c546f187af0ff61e0c441866b074a1d4a752c02b1d433a746e74e8b8d7619fa3bdc04d009e001400180010e8a214c3d5857f02b23a2c483828711821dec477871309d202e274fc3351d3222f449a89290056373c0148dcb009a013c0258027000a000c000833f1bc2214c74f857f02b2241c46088ef017213a438987110d7a1b0c362877b1bba0a1c1478dd51d4201a42bc858b0b1a17b2751c7ad0afe123c2dc85a91bb53a8605580a7013e136427082d7021a118421e858b0b1a0dfc2f64e9f90a600ac6e780291b9601340288027000a000c0008e790f5613a434387310e7202e438582e51bbe23ac38a82ff060a22e46ea896106ea243c74bc0a7003e0522487c4c709b214c46ec437580060a1c150828302eb1aec6ee416f8056373c026804f000a000c00081c702de3a5c6e9822d02360dd405b88ed11de22f4460890f120e05d40ab815906da0cd417e87451bc23a762c18e9b8ae6376a1bac3751d070abc6eb43758056373c74b8dd3023608b40b781c7009a013c02880050006000474d83350696055c6f08903120a241c45c88bd118225b448788ef02ea02e41b684e906ea375418a82fb0e7e15cc7428ddf1d06376a74dc2ad0056373c74b8dd302de071c002800316b2375474c88bd121e0dd40ba4e99809a013c0028003000223b448280b902b213a42bf8e791d0a378274bc16f038e00140018e91117a243c1bc81749d2301340278005000600044768905017202dc0ab815909d20ab419a833f067215fc387cde11cf2375a2e3c0050e62399c172417382021364050416f82e6071c0158dcf0052372c0268003000205bc05b88eb11da22e445e89a312520a1413e866d0cf21ae435d82871bba1a6427186ed0de21c842b9857b0fea378c1d7cddb1bbe06363da875082df05bc6e881730316071c2e3802b1b9e00a46e5804d009e009c002800300020ab41578dd70e1e063419a8157120a241c45e88c1125224d447780b909d20ebc6f08e931ba63a547488dd49d2b118418a837d07b93a4e002873705cd0ebe19a802b0052094412580050006214c1a587131ba61ae416f82e705061cd41d7830d033a24fc4e08914831b1c3c1578dd702e6062c0e3802b1b9e00a46e5804f004e00140018001031a374c5ac85731baa376c7458de10b06)) (q (ReplayFast.packedGroup 6 0x1dee466890c8b8f24440ff8ea9038237440df81450056373c0148dcb009a014402580270006000473d8dd3123e0db458a8de11cd62df4523870b09d2293c6ea80bb11da22f449a819b0b8e110e3bd8dde83ff07fc38086f5028a00a46e5804f004e3adc59c41ff8d7a37740158dcf0af21b0c3438145009e1ddc0df81c11ba207fc19a844308c211ac6ea8de310461ff459d41ff8056373c0148dcb0d0e1ddc0e081bf0d7a377435c8145009a009c001800103fe37541478281124e24a42bd88b9117a377c4c888ed100202ec75684e91d6d07fe6e886b90d121a1c0158dcf00063acc2308dd308820db40ff82848eef0514026804f000a000c00080b711de2304483815702b20cd42bf8ea502df1eac6f04145828a07240e080b502de1dda0cdc00503351dde0158dcf0052372c6e88dd7037e0ab402880270eee0cd40aa8b511ba615ec5ac85731aa2211c429884f10aa3a0c1778ddf1baa378c3fd8de11bb61ecc34a86990fa2207c73e8da685df069c08d822d05de1a32741cddf1baa378c3fd8de11bb61ecc08d822d05fa0bd43a483110af2163c3ea88211b6935460d385731bb615ec6ef8b59088a110c6a8838908ca11ac6f087d50f62377c6ea8de30ff61c4c3858e7d103e1b7c41b4e7d9af212446da4b51866a00ac6e780291b96069c028804b004e0cfc6f088531cd62df438584450886293c1b6844708c2119c2358b510d061a5434e87a50ae61f6a5a8cde31baa1c540158dcf0052372c0268051004e001434687310e72377c18287fb05ca24cc45c894112c20edc4878287091e20dc35985410e5d1dde0158dcf1ba2375c1568b511ba615cc6ed8e7b1052211c4298de31bc2160c3bb4e7b8056373c2b98ddb0af6377c0278051000a00046a88de10f62160c0ae89031caf22e44b685a89aa308b43a2834b16fa1a343d284430d2a11ac3ed4b519ba2375c156802b1b9e00a46e5804f00a2012c01380050002244448f836d162a37847358a470e16375438a8b7d149e2d44341868f0d321a746ee8ddf10021cd418282e7126624d445c88bd134624143a9815d0f5a34d62bf87a2949f069c010822904562d4c2b98277149e376a5c6c9a30eb12df61a384650885293e35986b10e4e15ec5278de30f6a377a5a9c0ff05a2027a5a8c36d05b600a46e5804d00a2009c002868d0e621d041738391126601a40c288b9004a25844878493091d2c560158dcf009e00140008e93126a22f44828e9d02b9291e4888461123e0dfc1c08e6b0056373c0148dcb034e15e41fec3fd0ada13e42f6491f85b600ac6e7804f00a2012c0028001088a11041b084611baa0dcc48f8de106aa3a4c1218935117a24140ae857f0b06376c255c4ab093d247e235846708c20d841a7870b123e244c49fc6950d3e09da489c57912261a3248fc229148e1acc13b49139bc6375439c87411bbe20843fd8b52922300ac6e78829108e214c6f18de11d3a1dde0158dcf009e0014000830d82ba242c46489b91d721e1a0b7c02b1b9e1a1c34481450392375c0b78dd31d6637542bd8ddf02361ae40df82ad00061af46ee828f10020c3419a82f905fa0bfc1b682830eee249c6f088b910a625042218447076d0c360158dcf0d0e1a240a281c91bae05bc6e98eb31baa009c0148dcb0af6377c35e8ddd10021a4414786c50d86046c2b98ddb0af21ae4156804f00060c341b683870506249c45c89911d5a3adc2b6845189fa17b2186c00500020bec17e82ff0696378439985830f6205743a9827b9206092e4e189a282df1ae43438681028a07046e881c91bae02d40df82ad0052372c026804f00a2009c00186bd1bba05bc1b9828f0506249c45c896112da092c19a833f1bc2214c3d587a508863a8c23584d9121e378c128c7191bb1092e00186b906e61af46ee828f050607fe49588c1126e39f20b7c145038237440e48dd7016a072c0df82ad02de375423081ff04960cd419f844310a63782125cdd71baa013c6e8846104f60dfc36286c30052372c0158dcf0af2069c125819704a20ff42b685ec84a337440158dcf0052372c0d3804f1619093e49d85c902b9092e6eb8dd5009e01346e8846104f60dfc36286c30d7a00a46e5802b1b9e15e40d3805104a2093c00280011222244c48a88dd11a6235c4e48953127e11441258935117a24140ae856d0bda0ff442a830c87fb187c110430d9aa234d456687111d0a20d416b81010d662164397424b80560944125800505be0b9c39a830c84f711043808b5083ff1af46ee86b90056373c0148dcb028a07046e881a70392375c0df82ad009e009c002800106da09e421d8441066a214c3808de11d0a05744818905117222f44c8893507fa3adc756419b8e6a395a0a2c19b055a00ac6e780291b9609ec0a281af034e06846ea8e831ba201340278005000600047548335123e378475281591206241c45c88c1123223bc0ff80b9089e13a438988471bc5247e6e880ab009a013c001800110a639ac73d84e9088602e422388f103fe231448f414584f6051415683a31d05220e17f81488ef71a7434643a38056373c026804f000a000c0008ea9066a3a7c74c8dd3117a15ec5ac877b125226946ef8dd51bc23a9439981591206241c48588b9118223244e988ef137202e427487130e1a20a442387151bc61fec3d78783110619ac33987530746) (ReplayFast.packedGroup 6 0x10bc1b68251061a05d43bb8837140b1d146e9483782ea07fc186825108fa0db4217841b0eee1ce46ef802b1b9e00a46e581a7028a000c41b8dd508be24dc460892b11070a1413e82871d1d20de0ba81ff061a094423e836d085e106c3bb87391bbe1d0c3a08731004e00a46e5802b1b9e069c0a2804d009e0144002800300020dfc4418155106e249c494892b117222f4460896d132223b449b80bb05ca13a417f87090e2a28145398ddd0d76293a539c1a709c60a8474b4a4f8d22244a502c5731bb616a42d287b50a0e247e6f187291bb1244e36886cd050e1fd41f348378052372c0158dcf0af2069c0018285106e0dd435d801900d637742f684e30dda1bfc2c684a0910700ac6e780291b96069c0a28027000a3a4445e8929126a20dc172801f11051dde0158dcf0052372c0d38335028a009c001868d0eee1e9401081550f5a15cc6ed8913050a09f441b86bb050e3a32489c02b1b9e00a46e581a7009e014449388b912da16ac3198220906f00a46e5802700060a141ba86bb014e138c6ee447d861a07fc15b82b102ea0cd4025847d0d0624fc3bb8465037e10fa23ec02b1b9e05d419a8a3b1ba60944186804f08fa10fc230846b106e0dcc6ea4837940a244a23ec0291b9600ac6e7857904a20c340df81d3039a1ddc3a087430bda134403584f9098909460158dcf061a05d419a8145009e014400186810d0e1ae435e87770f561e946ee81bf02aa1eb41288573087e376c1b682851cae249a128c02b1b9e00a46e5804f00a2009c001846108d637546f1828f0ffa0a0449388b912da26447518ead09b20942186c1ff056e0ac40ba8335028a02ac0158dcf0052372c026804f004e001400180011ba2070405b877711d623b447786830d0e1a2c39887450e7222e445e88c11ba6377c48c896d134624a449a890702b215fc3d487ad08be37540d78837061a0db414282e506ea19b417f83e7075f1fd43a8430d8052372c026804f00a2012c013830d087e1c241d7847c906f111c2318a73040911f631681db00d205fc01243af892613bc0868a76861b37440158dcf0052372c0258027061a0eba22fc37303350ebe3d6804f00a2369c3e487c51bb6378c31e85ac861b1ac41b488a508fa09dc14d8323047105d60ff8175105200ac6e7804f000a000442388530e0e378c6f08e85061905d60ba8de10056373c0278051000a00042bd8e9d0ae6377c0ae8ddb12061ec472b417583fe0adc1588b7d0b8e07046e881bf028a00ac6e7804f009605d422f836d075e374c116811b0e8a1a343d282f906ce24fa1d7c02b1b9e00a46e585c7038237440d38145009e0014000891f09d21c241d78929125622f44608905126e0574173857f0e621eaa1d7c02b1b9e00a46e58027000a000c142827d0cda19e435d828705ce3774499869909c61c8441b88b90de2378c4d187f5102e15cc1d7445f887e1184232846b1baa24fc22f83731ba628ee116811b1ce9117e51d891282eb0adc158802b1b9e00a46e581a7009a01440258027000a000c000841f08560d2c1a38dd302ea249c494892b117222f4460899111da24dc05d84e90e121c545278d5105ce0b8c1b982ff1baa0f841ee87f5050e0a846ee86bb1d5905d60158dcf0052372c0d3804d0006000473d870909d202ec47688bd126a117c0ba4e7b809624fc0158dcf0052372c0d38051004e293c6d3c02b1b9e00a46e5804b004e15e434687390e82369c35d8ddd0e3e09dc14f8239064620da6d3c02b1b9e012c0018281050a0a1c1b98dd507ba0f8c19182770e3e1c9c40e4d518e621cd42214175800a000c17382e306e60bfc6ea83dd050e0a840ba828096fb171c0e08dd1037e07fc0a286b90d121a1c0158dcf0052372c0d3804f000a000c00082b70d7a37745be8de11d3a057448288bd12520a041428287051e0db46ea84611d660f7421f835f06a92df635e8ddd0d721a1c0278005000600045be87ab0afe057448288bd12520a04142828f06da3754230843e96fb1af46ee86c50d861c140148dcb0056373c2bc86b90d0e069c02780050006000420f842b06960d1c6e98b7d02ba241445e8929126a0a04143828f1baa0f7417f832705c61cd46ef4b7d8afe15b43d185730932128435a8019003606242f686310c9a15ec3ed4b5186da0a1258ac7450f5529ce6f1863f0c7a37646ed84d9096a123a523c34b0f55247e02680050006000405d88ed117a24a449a82e70cf20a122e3c145009a013c0028003000202dc2a8c157074723bc177c9b5120d07fe0a2802b1b9e00a46e5802703fe171c19a83a3108e214c42788551bc20cfc6f98dd316b215440e081551ba215cc74182ef1bc6377c6ea87fb1bc21ebc34a86990fa2207c65f45518746214c6f08541828a013402780050006000405b88ef1182241c75281588747171c19a81ff028a00ac6e780291b9601340278051004e15040d385511ba6247c1b683a3037e05546a8491f887a11141078a728aa300ac6e780291b96069c2e381ff067e378473584e916a206fc75883a28a83171c19a81ff028a02ac0158dcf0052372c026804f00a2012c0138005000600046e881c1016e23ac47788b9118225844b6890702b215fc2a08de10efe2aec64e870b0aa20b5c08645419cd61ea438587ab09d21eb438a8683121e123c2b985411bb63764488c63b0b59))) (q (q (ReplayFast.packedGroup 6 0x12744778019008602dc15687130e221ae439586d1021a0a1c04f4ce39bb6377c6ec825113460ff46e98745094637f46e68005000215fc2cc87ab0696375c0e48ee702ad0ff62518dfd1b9a138c6ee869109c2001400087351dc622f448283fd02ba05840b385a1039237443ab87511bae069c17f83050fea11ac7628ee91ba90ff639a84a31bfa37343488005000215fc2cb859909321d5c0ab875105fe0c140df81c1039237546e88dd7035e11bc124838106fe0ff2615c0671713011c6bc4251898e138c6ee8ddf04a237440d384e1004e00140008ee5171222e44818eef02c2374c0df822d02361d1477c81491b9a120c245831503921a346ea8dd70d8620041a5882519d92e2626384e31bba09446e881a709c213440138005000225847788161037e3bd42c6858b1df2373476281c91dee023c04c8dd71ba635e42358e95069612546ea8c2b17120ea46714ef980ce03c4023850101b93bde000800502c206fc0d3800700063b140e480e71bae11ac11086330a6e14bc38a84e9016a1c2435c86c300a213c470581ff130e0db4460892b05093bd6000800502c206fc2638edd1b9a3b140e480e71bae11ac11086330a5e13a4779c48309313bc64c884c709c637741288dd1034e1a440138007120a22f44c28ee31ba608b408d87450292122c18a868d1baa1ae4400867f1dd70a3c6fa4ee589c637746ef8003000215fc76e8dcd1dd622e44758ee51ddf260c7704eeb8afe131c2718ddd1bbe09446e881a70d22009c4d18eeb02361d143d187ad02920bfc18a8ebd9d7a1d6a775cddf098e138c6ee82511ba215fc77389a312da258476e8dcd034e1a4427084d1004e374c39a8eeb0906127c24c8019003613a427e852d0a5e1c54073809f1dde166c77681489ddf001400081570b5a06fc0e487ad1bae1e8c2358741009a22b40ff83c910493bb617f87569dd71a4400280010c66164c2ca875102ae1d5c3fa8801037e0bfc6ea846f04463ba604c83e69dcf3b746e684e31bba000c0008905120e22f446088ef1dc63b966e987450f560d2c6eb81c90906126427482af01813b8e4c28ee1800e1aec2784251800a00040b3863b106e15fc0ae8251120520de00280011dba37340e0883702ae258476fc9c312053b760238501094120de00280030002070407681570a5e14dc48384e90e2a230438888ef106d3b6e002800102c206fc0e4821f1db303c46e64ed78bf6197a76ac7fd1da70a3c36a4ed182ce18f42d54ecf8e661ec43c14ecd8d222644765c6bb0da93b263998ec79c9626c445e89851ce938a6002800102ce07040c98159010a38a44814e4b8e66392a762c005000205840df81c91bae11ac10e4ec3831606a404282931ba9038e0028e1e81c3038400c80e29d83266475fc97b11cd3ae61488eaa9d6f0014000816703860562758c36f03353abe408846f11613aae35d800305021b44754c92713862642752c4bd09761c4a74fc027000a00040b083391d013a761d180c09d33000c72bc6b9050125d60028003000205642b9c3a3017112a600187090e221ae41568280805718e438c852c805300ac6e785730051056e0258ddc809f23244ba404b8d7e1a32014c04b1b9a011c0148dcb00ce00ac6e7804f004e37f428084a90942395c6eb82b901ca07540eb841b1cd6163c0ba87130ba2056a72bc04b1b9a011c28084a10afe009c0158dcf0052372c0338d791ba615ec6ef8735009e0014000833906ee3a240ae4da7921625ec4dc415b9052019c0238d791ba61404250857f1b4e03c474b80df01ba0ab415c81bf1bae0ce40ad4da78c4e376c6ec8dd10cc218ec6d3858f0ace28440124da78c4e395c425858b1b4e009274bc04700ce14041bb80df0572375a255c58909553a4675586d09d1f22c46f14e8d9b9a3a0e2418dfc9cfb22cc6f14e7b80ce03c40d380a092cf26744b34e75800e1a447454e57907e21446e88de31bb2199431f8a109c1704746d3c1190bd935e61168e0a96fb241c4da89488e471c8c6ee47bf8f7e376a58ac929138a241253bc96114e7270c47548838f621ccc2d4896d12de22e445e89af134a1e0c3358756906f0ab405b4777938625b22e3c8471bad151e34c8ddc8a8325b42d6447d917210c64d18750883715b4028430d8c76169217acdd5062a374a128c8b912da16920ffc06903420622026c7410e8601320bac4d100d613120a2c5470219014636186c5009b15e42f6404b8056373c0268003000205140258dd7039202dc2e388f1066a0ce41a088c51ba637844a5822d02361d1451d82f906da0c546ea80511052104c225883f1bc50146027804b1bae07240028001009a000c0a280b711de230448381590afe171c1a08de10672374c19a8b14809705d419a81ff0056373c0258431108e214c42788550e0e3784742833f1be6374c5ac85731d05012e0ff82b7056205d40a2802b1b9e09446f0833f1be6374c2a081bf038205546e88de11bbe00ac6e780291b96069c2b98ddb0f620cd45ac804f00a2012c2bc82f506da395c001892711050bd66f08ddf1bb61ec45ac8dd5023608b417a82fd087e0c4418c874708d61f5413b8de310421fec2568d7884a307fc15b82b102ea0cd40158dcf0052372c025830d034e11f4217841b04a21a0c49f87ab0f4a1f243e28221043a187408085790cbd09460ff847d0836) (ReplayFast.packedGroup 6 0x26243d286791e371eb43a84f0190021a4439a8f00931713c419a82511b9637647848dd30672375c4c58e4989be392445c88eb1c3b000c00087210d7a1c2c38482ad057213a470e4e499de239246ef4f198e821afc3f94f139e223732783c63b040139264d1881108c6000c0008dd90e421af438588b10e120ab415c84e909fa373433080eb0176394c724498b866a3c246e983391bae3bc46ef87351bba262c77a899093170cd47788ddf1bba372c2638f131ba61cd46ee8dcb1e0e3c5c4c589309e0f118c6ee84c71d4a139c2fd86090c0e22c435d87151e0d3c5e00182ad0d760a4414044f184a2372c6ec8ddb09e23bb46ee4207888e11ac6e881670c76064c1034f158e8a3b92788c0470b1a13fc2504ee7800a0b9c171836d05fe3b9c1f080ef1e1f06a46e84eed8af6377c34c800300021c8435e870b0e12379c15684e90a02374c6e680eb017623ac47688ef117222f446089a3125224d44838eed19c63742776ce491dc237526f3c22d1bcd39263908699000620440d4846f1c5e22b41438e4904fa1eb4140836d0cf23bb41f04f0586e60a0a4c4c003069628ec4c2c36d0505165e237898903863742278ce4d0d22165c45c88eb124e260c2788dd50d8e0c344c24ee1800a1cd418282e289e3372c0018dd91dc2375c2788dd3045a046c3a2831505f60db4741c6bb05220a0a278c007000600042788e830d72373407581c9017202dc27482ad0e253b867708eff9ba63ba61a58b58930b180427345978d22372c6ec84c71322165c6eb89851ba63c3c3a2811b045a000c18a82fb06da1aec1488283125222f44768e8d1c7b000c00080eb1c79261639a8dcb000a37647418dcd01d607244c28e109dcf3b9c1f04989888e11bc6e881670c7608124c2c0070006000449a8939117a23144768989017202dc27884e9055a1ae43894597934626443488dcb1bb2131c7888dcd01d63c4c6e987351dd23c142318e750e6a268c46f8691000a000478a82ff1dfe3b843a8859713093c5639a800500020b8c3ab89350b2f16842cb88bd120a0572789c69106962d64787cdd5052620047654ee99346264434886c71b96131c39a8ee91baa0a4c4008305061a1b5c3a984e70e2a1eb42fd860711553ba673a84630e6a37646e584c70d2226447888dcd01d6258446f86c71e260bfc7878eff0d0e3b8477489871ba22304761892b07c20f74303828709ce1b5c25d871509513c4e4d189610eae1d643d687f5115a22bc38a86330a6d3c4628082b90e220a4438987150d721b42787ce7508c61cd44d1896111be1a446e580050002376426380eb1dfe1d443d687a30afe3b844c288bd120a338c0ae81611ba2167c0df8ec31d8a14bc22080cb09063c36274849c9ceb1cd4002836d05ce24f44c5ce75119a262a77fc7f504923b9e1ef818b050e021275ec7451dcd0c3626384bd09763a9438482ad0e2a0a3c75542519bb2376c26384e309a213846ee8251066a3bc46ef8691061a3af445c89831dc2374c116811b0e8a0be43d282ff062a1eb46ea88010eb6269c24588c10d1a265435c8ed29d7b128c19a8ef11bbe1a444d18eff1ba608b408d874505f21e9417f83151d793bfe4d18dfd1b9a0cd47788ddf000a0004786857f1dfe3b846e8898502ce070445e890502b13c3619a8ef11bbe1cd44d189910d22000c3d487ad1dc2261c3a8875711821aec16e892b1e1a1b2c1414f0d8d220cd436688011baa06bc7838f0b9ba63c26116811b0e8a0c5417c4f078d221b344008dd50da20a1c3fa8007000a0ce439a84f11bae262423188c5149e0f8c49c82ff06da0b92778c7390f761e92186c33509c6377427084d1004e131c6ef8ef10b1a162c18688b913063b846e9822d0e8a30ac51d8ced1dca37346eb8dd503922004241848b0d1a1b0c028882503062fa2186cef10b161634348833512da268c1868dd11dfe374c116811b0e8a0be43d28ee505fe3af63d68ebc9dff162c2c68691066a0ce439a8dd71dfe1d040268e0b1df63c166ea8f0390023c0618287589dff1cd43d287ad1dfe046470580511cea2624462893908be37544028efc9dff1a443a887f51002375477d85ed00a23bf61c087f29df7073477bc37f03fd0c362bf816706193bc619a8edd0f561ea46e686870e621d143d68dd30672375c7788ef59172260c73a4ef18d2225844d18ee91ba2069c2358e75130e262446088c5125624e422f8dd50ea21fd43ab82ff05ba0dd41f34eeb8036382c27e84a09dd318ec07685370a5e1c54274870884a315ec12843fd82ce00140008ce302ba37342bf8047093d09466ed8dd904a2128c6ef84e31bba13842688005000237f46e683fd1172240c7778dd30e8a3a540b081c91bae3b9e2b6834b19da16343d54e958e8a0014000857f0b321eac0ab834b0392375a671c0050002059c4bac1c102ad0ff66ed8dd904a2128c6fe8dcd09c637746ef8691004e001400084c7123226444d183fd1ba6046c6718975034e3b9c0ae81611d8a16840e480990292375c74a82ff1d793b9e6ef825113460ff46e98991120a3b9c45e898509c6377426884e10e8a16342c58ee51baa20042638eeb1ce93b9608d822d062a0bec1c183850bd933b61a58a3b070e0e242f64975894637f46e68027000a000c0008dd91ba2059c31d81c101da05744ba8201120e13a4287818b1182)) (q (ReplayFast.packedGroup 6 0x37646ed8de30c72221c6ec8dcb1b9a03ac57d8db91c4e010c02d849e9113137c2678ddb1bb2378c31c8ed70bda37040d18b9f00f2318c37386e11b7e21746dc43998f461f6c35a849f003a09d635e868c833715ec0cd40dd81ba37320cdc275066a09446f18dd91bba1c646ed8639004e3c5c0cd8dd706820ce46f08dd30e8a30ac51d87ab0f4a37342c68ec903923b5c602818303c5066e1288ddf1bba09d419a84c70336378419f87331ba62d6477a8dd48337378c6ee8ddf0ff2376c3da83351bb21c6431c84c71ad637540cd8dd30e8a291c51d87a50b1a0e247648ed7103e36ea0cdc7f90d221cd41828753134626944d388b9117a230449989d5132a066c44483991d9535ae78b8ee91ad6374a78bcde31bba377c3fc8ddb0f6a376438c86391e6239d46df8ec91b7535ae6f18ddd1bbe1fe46ed87b51bb218e42708d6b0b1a3b5c78b87410f2220746df4f179bc637746ef87f9066a376438c8ddb0c721e947648a5f1b7620743f487e71a521a3416e86ad19aa3bce18f87da9d931ac4397826b0fb535ae6f18ddd1bbe1fe419a8dd91bb618e43d58741103a1e2c32f88878c3e3bca3c5cdaf02a62dca13ac2511bc637646ee87191bb618e4002800104ea375c6b58de10b061ecc415878b135e26c44dc88b9117a23244e989351216220444381610ff21ff41f78ddf1baa3a4c1938f171cb3046c6e94d6b8af635aa726cf33132135ae1288de31bb2377438c8ddb0c72377c3fc8ec91ad637542708f1d104e374c72687450cbe187c334858d094212640d387a31cb23bbe25687da9d93378c6ee8ddf0ff2376438c8ddb0c723cc47268e758bf6197c2ed84e69c9b376c6f18ddf0f6a36fc6dd8d0d06c639d26b5c7b51bba1344270856d1ad6374c3a28ee5090616346d9c4fd093135ae3fc86911dde1cd423e427584ea376c6ee8de10b063b2472647779bb6378c6f087b31ad633fc6d58dad0d660d8c3ec44f18eee240a13ac25104ea13c42bd8de31bb2377438c8ddb0c72377c3da87f91e6236cc2c68ed71a1a1e646df4f318c0e139c2f3881c9b67376c6f18ddf0f6a34146da8db3068e39d635887da89e337741288de31bb639d46ea8f311bbe1ce4278822d069637c2798cf1d1ba613442708ebc9ceb3ba4278427584a2378c6ee8ddb0afe291c6e98f310af609d270ec68d003a128213ac57f148e13c46e982511bba377c73a857f148e374c6ef87351bc637743fc8ddb0f6a1a442638edd04ea1d0470e8dd10352118479a860710393cd639a800507c60f8414382ff1e3e0b8c799c8b9126538762bf8edd1b9a338c4868e1d0ea109d66ec8dcb1b9a03ac6f18ddd1bbe1fe438c87a30f560d8c3ed826f04ea1a543588109160627dc300881d0fce1a32523c745148d13c61288dd309e2376c6f18ddd1ba63cc66ea8e4d1e3b1ff43488ee1060a1ed439a8e29927a1d4c70ec8cd135913c61288de31bb2377438c8ddb0c72131c0d78e4d0d2239d477787b50ff21cd445c89911346274c36b875311120a1c17f844707b909466ed82511bc2160c2788e1d1bae0d0478e8005000226e4464890b02c207246e687210d7a14043844e1d898e376c6ec82511bc2160c2788f31066a0cfc6e98b591baa138c6e584cf09be081e34c822d0e421af43848e1d0d1a13f428088eb0e921d1c6e688b90bda03ac1468919070e081c714843f039b07346e84f318b06138c6e58f1d136623044778e1c9e5f1c8435e870a9e5b26d449b4f1d9c963932773c1af1b9537ce39b8005135e26c445c88bd11be24d477382e31d26372c17f836d035e0f82278cde11bba13c46eb83411be6375478e8e4c9e5723c44ce894a9e53000c793c6bb1e4b0a3c1414f1d8b061ccc3d88e4b0d22200423e89ae9be737846eb83410b06009c0018df31ba608b408d83151e2e241448588bd119224a44dc8e4b1bbe1cfc17d836d0d760a0c1428291055e372c6158dcc9e2f009c75b8dd1035205226f9cde11bae160c39b8341000a000c00086bb06ee3a4c49a8937117a230448289b1125605843c6840d050913c66ee84c709e2375478b8dd31e3a37cc6ef87331deb3bd4766c801051e3b3278ecddd0b063c746ee8dcb0526131c7268e4b0d2220044db8ecb132f23144cb4f1d804e30ac6e68f251e3a377a792c11b045a009c001831d0e7e0bec1b686bb051e0a0c49488bd120a338c6e881a702913c762c18ec89e2f37742788dd5067e3b1e00186bb051e0dcc7498eb39e460a0a740c781136113c62c180050002118c2788dcb1d02374c1168b5906fa3acc19a873f1bbe392c4d889b9117a2324494890b02c206fc78b84409d03393419f87370b063b1a278c027035e3a040d784630b06000c19f84f11bbe0c9c40683e107ce0db41438e9312721aec771c2831317231449644f19c963b8c4e289b084a3009c12884f1066a3bc46ef898b1baa3c7434c8f211bae386419c8dd31476379c6bc86bf030e0e3a790cdcb09be133c7788ddf1bb23af47908dd29e4724dc4da892a9e43387447688bd126a117a78ecdd5066a372c6ec84c71bba0a4c4008f1d1bae0ce46e9822d02361d1451d82f90f4a0bfc3d68f1f117223ac6eb80271c7a37340238dfd1af212140368de70d860e3a78fc6911322268c6fa87529e3b131c6ee86911b960a4c4008ecb132a23044d389911172249c7808dd30e8a) (q (ReplayFast.packedGroup 6 0x14ac384870b0a020ab46e68751039202dc22dca731345091e2638ddd1bb218ec6e8846f1cc60e5431b863310b219cc3358029097a38643fa86071d92139c36686d500e21c5c38d8513045e00bc46788d111aa237446988d7131a254c48a86a5033a091c11d845b17061c145c74cd585fe0c5466a8dd2860f376431d8dd11bba19cc33584c708d6398c1838dd510023b247694307898e37746ec863b1ba211ac73186330ee219cc335812503523ba46e98cd5060e0bfc70c87f50c0e20142b68ec90d9a1b5438a828707ba1c241bf84bb08a13b2633a866b1d63265446089a70ea1398e31986730cd6001400087ad0b26167c45988af02ba1c543fa890d0d9a2e5e466899a860f335417f8307060212f41ca8dd90c76374423583e90c6e18d431988591bba00a42638e190c0e139c038802f119e234446a88dd11a6235c4e48953122a20d422a819d172d386645887150db1335633a866b000a24c61718885926622e43c1c9a30ead1b66339866b00060f9c1f08913050e0db44cd828304eb2334498419b8af6066c3c18db11bb637646f186391bbe1ed466a8cd304ea37841cc85831b5a189c2c785e310ad09d66eb87b50c7220a470c8dd50ff6112c44289d3117224cc7588dd3045a1d1434c868d0db209d270ccdd71c320cd419c8f0a9c331ed431c8cd91c3235ae53087971481334e6ed8de31bbe1ed46ec86391052334a66acddb0f06378c6ef87b5033636c46ec8639105233546b58de10732160c5308dad0c4e163c2b28e198d7a1a643464db18c423b5a6b5c853033533663c7879d1a1533566ed8de31bbe1ed46ec863919a7131c6ee87190d221fe444089d5117a264c5e3c6bb0d991e0e2bd819b178e37843c183410b8d1e0e6ef8bc71bc21ccc0cd88291bb6160c3d88783137223244858005000212c62588160998f11bc0d4822091b7236c48b44b1908a211c6eb81c91b9a12c476e4c63845a374a62ec28d18b9302e3408e19071e061c6bc4bc7907e066a5c4cc2b1ba528965c48dcc943322e44938f28833715ec0cd42679bb6378c6f087b304ce298434642678d1a08ac1168a4106c60d520d0c1a11b9509460b38b4a8337376c6ec82511bc618e46ef87b504ce37842c18399033622242e785d10bf6163c6d648899bbe378c6ea87fb0732376c3da8dd90c72222450c85dd0c3a20846df4a199bbe378c6ea87fb0732376c3da8dd90c723b5c2c78dbf0bc62082444cddf1bc637543fd8ddb0f6a376431c8dad1b6a197c2ee88208337099c6f0819b0fab0cd41a0833f0fa3375c5ac8dd28337094413383991bb637842c18de31bbe1ed40cd8dd90c7200140008e4b13722324485815d02c2059c0df8dd103521f442af858f0c3a08846e084611056375a3e8cddb1bb2378c31c8d031b6e36b441585fb0cbe187c6eb86bd0e121c4c23086e10dba10ac1f143998fa209cc3ea42679bb609446f18ddf0f6a066c6ec863904ce0cd426f8ac10ada1a642c68ed700f237543fd83990f4a36fc3a088208733377c6f18dd50ff6376c31c879104ea1b646f3868d1ba6302c1828a3480f33b5c6ed8dd91bc618e46ef87b50d32138c6e584df099e0cd47848dd30672375c6dd85ed1112068c1bf879107322f1c37386d90d1a286403c8a24978f376c6f1863904eb299413a43999bb6378c31c87f507321af43468a5f10ba299a560cddb1bb2378c31c8ddf09be0cd43d587a90e8a1d046e98ac11baa20843fd83051816335c669865f0c4605545e34c0b86ce0cac13487da95830cd43d587451ba61d0c3a087310d0e1a0c3d48ddb1bb2378c31c84e315823c444438c0b0fb61ad46d94c0b9bb2372c6e680eb04d609c40848a7d02a62bca560c3391bae376c6ec8de30c72377c3da84e31b96137c267800300023b5c2f681a306fe2b043c586dd1dba1c243858dcd09d20ab407580bb11d623b445c88bd134624a43a8866d050a0b743aa4ac18672375c6ed8de30c721fd41cc86eb1582217443a8db11abe1c2c0aa842518152b066de8d2910c20b746ac83cd19a90e6637086b11de60f92133cddb04a2378c6ef87b50336376431c8ac11baa1fec133858d1dae1a641cc8d0b1a1a29043c88e6287331e7c3cc8a611cc636fa133cddf04a2378c5608dd50ff6066c6ed8dd90c72138c34c84df04ce1eac3d487450e82374c41083051a1a331c32f861f06ce3bbc24c42679b96377c6f18dd50ff6376c3da8dd90c720e643d187450e82374c41083051b7e336432f835f06563c4413182671b9a04240758b069583376c1288de31bbe1ed40cd8dd90c72138c6e5856d0d321e4c2c6804b9dae2b046858ec914821e440254ac19dae1a646ed8dd91bc618e43cf879911122984025479398c6375c6e586990ada376c6f18ddf0f6a376431c879307321eac34387411d923c444438dcd1582072438a8bd10c5a1c223c9cdcb0ada1e8c34387411ad50e661b187930731318e6e5856d1bb6378c6ef87b518c616346dd8ec90f3222226ddc38110123c62631cdcb0ada36ec3d587a90d0e1d047648f11110e318c560cdd91b9637340758ddb1bc618e45608d090d62389c13887da9d93137c2678ddb1bb2378c31c8ed70bda343c0d18b8b00f230cc37386e11a1a21746844dbb9bbe372c34c856d1bb6378c3da834707321a1c3a087931ad722247888b9f18c71c5427e8708973f) (ReplayFast.packedGroup 6 0xf8a1cfcddd09a2164c6e543078ada038c76482478e821b0c77e40e38b1a074c27e863080eb377c6ee819b1bb6131c12380751baa200407185fb08620c1c38a8ecb09ce165c6e9839f104a1f9c2458de6873f009c40085971ba630ac6e687450236069c2fd80050002131c1cf8dd7039222ac45c890302c215fc74a87a30f56052445382e9090634ec68f839b173122ae40086730cd6264476945978cea19ac1828ee107fb24cc45c8b8c873f3af42358dd307fa22b2183cddd100219cc3358027000a00046ec84c70d9a264445c8903124e24cc7708dd303fe375c18384e7097a12ec25f8de71af2121402384991b9a15fc0e48160860f1d14339866b0d9a265446089a7132222e44818675004e069c6158ea50ea2373407387ad1a6a3b120ffcebd131213441498dca81c7377c6ee8dd51002066c339866b000600046ec8ddb098e038c0ff8607104a17742f385eb0fce1fa427381a7060e1c54384870b09d214041568dcd0b2e375c0f181c917ae2dec060839f11ea2e5c36a45979d7a11ac6e988b307fb0c143d68cd4860f069c40086730cd6009c36689911172240c4998ea51dc2039c6e98ebd1856078c10f41ff9bba20046ec8d0d03fe1c5445588b10f3211ac76e8dd71b9a0724604820f15fa14a42418d7083ff37744008d0d0ce619ac0138dd9098e1b344c889991172232449988e71dc2374c3a2834b1bae07fc0c58609034e372c2738293010a03ac25f8a2483ff19cc33586cd132a23044d389911172240c33a8ba11d4a1d4403987ad1b961e8c2bf8eda81c7377c6ee8dd51002066c00180011bb2376c2638dd101c6181c41285e70fce139c0ff87150e121c2c2748501055a373467181c11d3908ee46288f083ff2004339866b004e0ff436680ed1322373445c8c2b12663b846e940e39bb637440b38b7280eb376c0cd82471bba19d4339866b004e131c18385fb086206a432685971bae01d43fa8805113e3b2c2738e0b0ada17b403481ff01c6027c49982871172264436a41ff835208440ff83c50291038e78a8dd306ee038a03ac2470b2e375c237864d035217ec3b88ddd0cea19cc0018dd900ea1c5445687ad1d96139c2b6823b06da3c546e980e3126e2304495837505060f9c36582ff19a908ee00283e107c60bfc18a8dd305c60ddc49c898b06e901d623781a903ca0e5433a86730cd6049400284c70db20bfc18a8dd305c624cc49a8937117222f44608961132223b449586cd0da21ffc14383e306da08bc3398029000601d4017823b11aa228c46b8915033a2e4c7798ba480eb01d471e85370f6f37342518dfc847708bc3398029000600bc46788d511ba235c4c68915033a2e543db86a504760a125cac003172a2e9c779c3f90509165e32685fb0b2e201444f8eef9d963ba62b68ec89d9712f425d87089d93139c7058efb0bd9165e7748dd308c606a46ee86750cd600142cb8715115a1eb4498cec905fe24c2764c6750ce6001400183e707c20a1c1b688379d660b9a2cbcee91ba619d4339866b000a131c36c82ff05c624cc45c89910da20a1c2b683e307020dfc2f68291095313446e544319bb2376c6e8866102ce163430f8499094620da183cddd0336009c6ec8ddb098e0c1c6eb8e6311a610c423783d31ba211f448188b91232165c07380ef01da372c6e68067013d10c62638dd91bba375c73188d30c0e1fd433a866b1d2e11f46e8822701ce3a9438a88b30f5a10c417f831519aa374a218c7ad004e10c46e9811b029110c600284311172249c49982e706da0f741438099095212ec2734eb983923732752c6750ce619ac00280010d9a264c4ca88bd1182258c4d385370a66128c27484990afe05742d087509d2f19d4339866b120622e44c889a30d9a1c5478d88b29cc7062c0d481af1ba2372c0b381c308fa03bc714c9070402230448e48d38cea009c00288d308de374423e8903120a22e445e8919126a165c07780ed1b9637346158e111ba5234e33a866b000a22bc70c87ad05fe0c544988dd288fb001400081670386055a183cddd033619d4339866b000a376c26384631dd2374c18387f50c0e38a423e87ad11661c543668991117224cc17182e705fe0db41ee8ddd098e37647318dd1044e02644694e638cea0014339866b0d9a264445c893305ce240c1fe8ce301ce03bc6e68e971b9511f67748dd30cea19ac66a82ff08f938a630387f51bba376426381a9035e37446e584e701de12f425d83fd0e2a1c221fec6730cd61b344c88993117222f4481896307fa128c29b447d88fa2e3a66ac6750cd6001471482e28497092c4994b8f898e3ac4765447d9dd2374c002828707ba0db4173847d1265254e75886cc860f118c6ee819b1bb622c438a83070c1206bc469cdcb0b26139a306c2d714f9164e33584c71d4a0ab475c430788c622c438a8ee91ba60fa41ca88590ee219d4339866b024a00a400284c71c320bfc1718933126a22e445e8991120a1b3436887f7050e08bc2b683e307020dfc14882891b9600bc27084d1119e23442f688dd11a6183478889c912a637344188ce308ae357a123c7711bba19cc335800500020c1c6eb82471baa20045c789911d9222e42c9859f120605725c7c801098e3b4a123cdd90c7637443198ddd0cea19cc33581250006000426381a908de398c66a82471c321fd476486cd0e2a))))) (q (q (q (ReplayFast.packedGroup 6 0xc562dd830d8a7e197a053c0a71b950c1e02089748603217c42e8d6c84cf19b411ec063050508c620e8dd6845f126c6e6404b823e04842f640478096011a103c22d0e7e1a320cdc373117224cc172404b8af6066c6ec8ddb1bbe012c6f085830f62081c6f183990c7208bc6ea88890ff617ec3038dbe845f376c6ec819b1bbe012c1038de30c720e646f086bd0f62160c3ea84e30d3208bc6d88dad14c2189c2c785650d1908be34c8ddb1bb2378c31c83990d7a377c6f087b1045e13f438486e10dba08c46eb882b1b8218746db423189fa1c2438a8713057208c46e9831516b20df420f83de846317742ec8ddb1bb2378c31c83991bbe37843d882db173e1d2c30e8266845f376c6ec8de30c723b5c1338dad0aca163a103cde11bb61ec42c18673098e08c46ea84e31b96133c26f822f066a0d0419f8dd71ba6211c103422f9bb637842c18005000208bc41487871372232448584b0845f0a3411742318f62160c33980050006000440887d509c6372c34c8e2f050e08bc41488470f0e375c4d889b9117a2324494890b05020a0c2018160845f1c8435e800300023cbc38482ad09d214046e680eb035f02ec03cc8ed117a24a4140404b9bbe066c33a866b1bb606bc6f187b5009637543fd86990d7a379c6e98305060d012e02583351e12374c19c8dd710a606bc025856d1582163403c404b9bb6377c0d78de30f6a376431c8699009636c466c86bd1ad61a32025cddb1bb2377c0d78de30c72138c6e586990f6a1e4c2c6858b009506be41f8027035e0cd41178dd50462375c19c8dd314761a646f386bf181508c62718f20845f06bc19a8dd91e12374c19c8dd709c639246e541af9bb2376c2718eed1b9506a6466893c808f15ec023411b938a25ba071c4631bad011e6ee819b1bb6131c6ef804719a6038c6ea88010cea19cc335883f1bc21ec40d740e399a620a46ef80271bb2376c26381a91bc2160c3d887d50f0e211c4dc8dd71192046c48580e31116225c73f8df31ba506a641f8cd2823706a4731863b1ba1011e6ef8ddd0336376c26380471bc21ec408d8dd50cea19ac4008673035f3ac4769411b9bbe376c6f087b11bba066c33a86730cd6376426387d50236378c38c87f912a5046e6ef8ddb1bba066c6ec84c70236375c0d785fb0c12181c46941af9bae066c6f08ddb0f62160c6ee8dd9098e06bc3198e63045e176c2f084bb1d96163c38a88a91146227c25086d91a06012418a8358845f37646eb8e631bc2160c01384e7045e241445e89351cfe374c6eb8de106ee3a4a117ceb71d3e37440df81c903ff3be46e641af833637846ed87b10b0637746ec84c701c6241c46088ef035e372c2738e3d0bb617846e6858f1db906be48188b9134619d433581af075e234a08dcddd0336131c11e81ff0bf6182408d41ff88c6066c6f08ddf1bb61ec46ee86750cd6376426384e700e206bc0ff822f1ba60c541be83dd050e2e3a117c6a10d461ec433a86730cd604940148cd512a608c4180871b005e095c46889c7124507fe3fa81ff1ba60c541be824883ff118c6f08ddb0f6219d433580051261046e2318de11bb6160c6ef80e31d2e1fd470c88b1115e0c7c39387d681c70014000815d02c2059c0df8cc71ba1011e02384c71bb637646ef8ddd1bc61fe40cd86750cd61ed433980758e32254a023cddf1bba066c0138dd900ea0cd40718dd5100208bc2fd811b0bb6179c2f484bb097e20940ff8dd70672374c3a28d790f4a1eac0238495114637340f181c917d22ff42878c0e83ff200433984c7073e264418688b91ba6249c0ff411b8bf637744008335033619d433584c70236200475e8dd3061a0e7e339866b1da50c3618286750cd6265446089a70eb108be6ee819b045e3754335830c845f377c6ee8dd510020cd40cd86750cd608bc08dcdd70672374c116811b0e8a0be417e87a505fe0db43d687531432268a117cdd51bbe37740cd8dd9098e0e7c303822f045a046c3a282fd06da2864766439f9bbe37746ea8801033619d43358dd9098e3af46e98305045e20943a087a50f5a0c1e3a989a3117224cc22f422f9bbe37546e98305100219d4339866b045e11ac45888af0e2a1eb43668753132a091e4da89a6845f376c6e881670c762dca071c075066a3c246e983391bae038c2fd822f100a226c44f87a90b1a3bbc330422f83360cd47848dd30672375c6ee823d0bf608bc32682471dd108be2fd86610b1a221a071c19b00ea0cd47848dd30672375c6ee822f060e181c40280e3047a3ba2183c1a9066a3c246e983391bae118c6ee84c71162386438a8306845f376c0cd8ddf00ea37746e8839f045e08f62688dcb1d961c542c9422f900a181c3fa81671bba376426384e7066a3c246e983391bae0cdc11e87710cea19cc335802908621b3436a87170e3608bc3528257131a272c49044318ada26444ca88b91182240c4d384311e361ea2218c005000215fc2c681591c1617b40df8ef6873f066c19a8f091ba60ce46eb84631bba131c458856d073e1f9c30484e11c32372c17f832308610e7e38a839e8fcf118c45887151bba19ac26384e7035e1f9c1c0837f0bda163427e8e79085e18c23f3c3e3087a0a1c1568eaa860f0bfc191839f060e13846e584318fce0f8c16884308fcf19d4339800500060db4172859792720a447714431854e) (ReplayFast.packedGroup 6 0x794087410783ca01c428180ab020d0426055850300e204224a9c0ab00e2140c71345458a8a3762065c0710a06032a07ecdd101fa372a04cc0991b95030e0618dcc811b02346e541019ba237640808dca81eb373407a8dd8811f023c6e540c7818e373221fc43f1bad11162228dd6837701c41ca81e503750e3e1ca83e9071d0e4e1f482db07250e2e16d83e9072a0e2a0dec12500e20e540de41b9872a04940f281b88e971dc416d874d0e95036606c8dcc81af035c6e640d181a23732066c0cd1b99035606a8dcc81a7034c6e644ef89de3762280c5011b9913fe27f8dcc89eb376427a8dcc81bf037c6e642fd85fa374a17bc2f71ba511062208dd681c303846e645bf8b7e376a3b2c7651bbd15ae2b58dde8ebf1d7c6ef47698ed2377a2bbc5771bbd051e0a38dce8ad315a46ed456f8ade376a2bcc5791b9d15b62b68dce8aeb373c6ef85751bb51db63b68dde8ae3377c2b88dda8f531ea46f047a18f4237823cfc79f1bc11e5e3cb8de08f3b1e746f043538ee20b6c1f48352887310e46eb47e78fce37821aac77105b60d521acc3e90ee20b6c1ac42e985d2374a20cc4191bad0d1e6f083471bad10b62168dd68693375c1a48dd2869b37841a68dd2869f37841a78dd6886b10d46eb442b8856375a21bc4371bad107e20f8dd6915b22b46f149379c06378a498cdfd1b99073e6eb8dd1039e373227dc4fb1b990ae66eb82b91b9913de6e684f71bb101160228dcc86af0fa43b8835686a30fa416d835086530b6c1ca812506510cbe092874d05b60cba196c2db072a1d34092832c854701c41ca82a288e7378c2398dd088d3378c2348dd688cf37442338dd688db37542368dd085670acc6e640f79ba203dc6e642b18562375a396c72d1bb103fe6e880ff1b9504166e881051bb103ee6ec80fb1b9903ce6e580f31b99040e6e581031bb105260a48dce915f22bc6f1476f8ede377a491cde31c5e37721f1c3e31ba90f861f08dd487bf0f7c6ea46eb8dd63772378c6f11bb924866ea8e2b1bad1b7e36f8ddc8dcf1b9c6ee49158156140c0388e54812b02546e542959baa0a546e5429d9baa0a746ee42979bba0a5c6ea42999bba0a646e5429b9baa0a6c6e5429f9b960a7c6ee410b82163772152c6c7072a0a923b0c7611bbd0c4e6e983131ba90c666e983191b9d0c766e98dcf063a377a18bcdd51bbe0c5c6e942eb85d6374a188cdcf0622374a195c2db0e9a0e54195433185b604941ca874d06611dae3b58dde878b0f146ea43d987b237521e7c3cf1ba90f0e1e18dd4864f377c6ea83271b9d0f5e1eb8dd4863f373c18f8dd4864737541918dce879b0f346ea43c1878237520a0c1411b9d0bb61768dd2827b04f46e741d39bae074c6e841cd839a375a232cdd108ca375a0d3cdd11b9e069c6e5490b9ba23b646e54209841237420d5cdd51b9606ac6e849019baa3c3c6e7465d9bc6374432e8dd88cb337446ec86591bb503e66e88dcd01f237623ebc5910e9a1dc43eb48e79bc237546f68dd291bb37ec6ef48d78e9a16446f2455b8ab6376239ccddf0e72378246aca051bc1214e6f088531bad1efe6ef87bf1bc116262c48dda870737541c18dd2861f37541878dd2869737846eb834b1ba50df66ea8dd306fa375a17ac2f51b9d234e72c8dce85e30bc46e946e98dd23772268c4d11bb91bb63768ddc8ab315646ec45578aae376229dc53b1bb114e629c8dd88a7b14f46ec454b8a963762270c4e11b95137e26f8ddc89ab13546ec44cf899e3772265c4cb1bb1135e6ec84d71bb91b6e36d8ddc89cb372c2728ddc813b02746e546e58dca3772371c6e31bb9139e03886c70a06139a049c0931b95134e6ee84d31b9513366e584cd1bb113766ee8dcb09ba3762468ce171bb913666ec84d91b9515262a48dd885571b1c038839505550aa603886c7072a0aa234ec69d1bbd233e74d8dce919b37746e68e0f1bb10bee39f8017002a0db41b882fb062e3752464c8011d75219e0898163112e219c09b48c58226070c0b181569183004424e48bd8022128244bc11302c60c1a1a1c349068609da06dc0db1b990d161a2834d04ed04e608a83091172225c09c433386be0cca45cc1150e6a0c2417145898b123782459c8cd120122c617f830905f122ae21c88570bd6077a454c2af162d225e79988f68b87170c6ed488980ca0a021c4cdd30712375a443c11302660574433cedf11ed213600b8015066a0cfc17cc2f91ba5211e020811302c620460e081588fcf0d146e947ab8db61cba3d3cef11bc10f9e1f38dd48f4b1aec76a47a3866a08b23c9c44d0386080a3a2c735022a0c243ac824b05c91ca63d28de08e37144c2838d668de71e8c6f046ef8f4e3782370cb3b18da04b45c346d98d7609fa35fc2fb1ba51a660b685a48937126c6f1442f885e375a1f2c3e51ba919d66f0884d1bad164e089857b8082003a271c62b0c4e1262150c0390d32123a085cdd50542372a083c10b04da041a268c6f30d021bba22ac015003e027a126c455049a115a25fc2e906a112c634387a289371ca4384446b8afe1282078c1bf034e088410f846b01e23ae46eb422d86720d046e98de1045a38fa231c73f0edd117e0c1842d071d10c61a582f6883b09a413782a4861b170418643af875e363c43e8d88875f21ec43f8d8a873f0e7c6e3886d1b710e7e43e88671b79)) (q (ReplayFast.packedGroup 6 0x12e0258dd29733164442c85031dad2e5e6e88dd51bae372c77d8dce972b33646f04a479bc2375c5238dd2972735ac6f04b8f9b9e3b0c6e840479b9e16442818046828b0794055814482eb05d46e54a3b9b9e374c51d8de0971b378c6ea8ddd1d5e3742487c90f1b9501366f0804d1b9d01460288dce8837106c6e74b879d5a373a5bdcdcf1af2374a5a9cdd116a6372a0b9cdd91ba205cc6e54b599ba2373c6e58e7b1b9912ae6ed84ab1bc12cee7538dd69583375c7358de09227244c6ea4a4f949e3752124cdd704923752512cdd51b9e3ad46eb47d19baa1f446e743759b960dd46ea46698b22079442c85030cd108361068dd0842308446e8466590b2140c0f286648cbf164442c85030cbd198e42c81e50b22198a333c1e50b222164281866690af21643b883e910ad07760f283e903b919862c881e50a0619820f1c3e90156078a0edc1e50156076a0f0c1e507d202ac0f046559bc619546e846539bb6194c6e846519bb619446f1464f9bb6193c6ec421d843a374244ac8951bc5222e4458de2886710cc6eb41d59bae07546e6483d9bc620f46eb48399bc220e46f1483b9076378a425c84b1bc1213e4278dd6943337746eb8e391ba901a60348dca80df01bc6e6406d80da3732035c06b1b950e166ea83851ba50e1e6eb83871ba50dfe6eb837f1ba90e066eb83811ba903160628dcc8f371e6c6f047958f2a37822dbc5b71bb516d62da8dda8b1f1dc42c8858e8b0b16146ed458b8b16378221ec43d1bad1f6e2c8874d10b21f6a3e9c8590ee21d343e947d990b21dc42c887d8912322446f1489b9136378a451c8a31bc51e663cc8de0873316443a6877110b20e623c8c7911bc11e3e3c78de08b7b16f46ed45c18b82376a2d9c5b31bb516e62dc8dda940b374c6e78df11bbd1cee39d8dde8e7b1cf46ef47678ece377a3aec75d1bbd1f3e6f187cf1bb51f266ed87c91bc11f166f087c51bc50c866ea83211bbd1f2e6ef87cb1bc51f066f087c11bbd0c966ef83251ba90c6e6e9831b1bbd00ee01d8dce85770fa405582ba834306846e741a39b9e068c6ea41b19b9e06c46e5419f9baa067c6e843c7878e37520d6cdd1035a372a0dacdd5036a372a0d9cdcf036637520d2cdd5034a372a048c0911b95050e0a18dce8117022c6e5489f913e378a402cdd5100a378a410c8590e9a0e5441048079baa201c6ef48039bc6200c6ef48159bba20546ef43cb87963752406cdd51bc620346ef48199bbe20646ea481b9baa206c6ee43db87b6375240bcdd51bba205c6ef48099baa20246ee43c987923752054c0a91b9502960528dca813f027c6e540a38146372a090c1211ba504fe09f8dce823f047c6e941198232373a08ec11d1b9d0f761ee8dd483bf079405583e903bd07660f280ab07d207620dbc12500e207940db42b7856e375a3e3cddb0f8e37823decddf0f7a3782018c0311b9500ce0198dce8a7f14fc6ec45bb8b76376a2d8c5b11bb5153e2a78dd8897312e46ed454d8a9a37624e3cddd1bbe381c6f047438e8637823a0c7411bc11d1e3a38dd28e931d246e9473f9bbe1cfc6e942f385e6374a38fc71f1bb91b7636e8ddc8e5f216428186c70e5d150e2a18dd88ec71d8c6ef46979bbe1a5c6ee46938d26377234dc69b1bb902860508dca931b373c7738dd4812f025c6e544db9bb2136c6e5472b9bd2372a04dc09b1b9500de6e780371b9500e601c8dca80cf37340338dca8e4b1cac6f147238e4a37722e3c5c71bc513b62768dd889671c8c6ec43918966376216dc2db072a0e421c6c2db072a0fa41c642b59bae0ad46e6412385b6049409144b7896e376225acddb096a3762044cdcd011237620afc15f1bb10a9e03886c7054d207642c86c70e9a207240fc859072a1d34363881e8d831b046ee46bd8d7a3772210c4211bad0f4e1e98dd488f721640f283e908f522964528de2914f229c6f143d187a237521dec3bd1ba910a62148dd688eb21641f4839508e9082e1058dd08427084c6e844238846375a22ecdd508ba375a449c8931bc50efe1df8dd488ef21640f283e9072a11da23cc85907d20e540f2847887ab0f546ea421984323742230cdd51ba211846eb421b84363742212c4251bad22364468de288e3378c2388dd0913b22746f14427884e375a110c2211ba108961128dd08447088c6e84227844e374210fc21f1ba115762ae8dd88aa7154c6ec45558aaa3762450c8a11bc522d645a8de2907f378c41f8de09027378c4098dd4901f37744078de28e4f1c9c6f1488f911e378a32dcde30cb6376a44cc8991bc511be6f18dd108de37523ddcde31bc21eec6ef480b9bc637744058dde8f9b378c3e68dda9087375c6f188431bc11f0e6f187c31bb51c866f187211bb926266f18e311bad038e6f180e31ba925d67008de28caf378c6ed86571bb110ee21d8dd681cb03946e6464d9bc619346e8458d8b1a3782420cde310823782422c8451bc521464288de090ab21546eb41d79bae075c6e648499bae21246f1464b9ba2192c6ec46499bb619246e841d19ba207446e645878b0e376a279c4f31bb1191e6f186471bb5209e42c874d072a1b1c413482390b21b1c1ca88228afb1644092874d0af9209636383950e9a209210ac2151ba1085e10b8dd0819f033c6e640c981923732107c20f1ba104360f2850301560432087c0710a06) (q (ReplayFast.packedGroup 6 0x31242fc865f1146226c0b28c4b0a9e37fc01e84bb0916248c2738801011e0f9c253c141004908be69a8c4483eb2cbc0f6c483036d079e3558502836f014c24e40cd819a2a64293812a82971cec2f640cd8a7a18cc06686250c5a1d320a2c6030afa1d92022c04506ad0336066812b890630f2066cc450a1a3104066850081a70a0c414836d088103366228525188e0b5c2868c410b3a128c073809b00a6288c51086fb0dfe127c2bf85850b1201040668109012e023c0498b7f044200940df811100ca02e447789b5120e22fc0b0800f067e04ac5bd40cd982e313462084bb098e097c13880cd175a088420686091c4211041aa817d071217b2066c0fd00c2010407381bf041202e45bf88eb1386237c25380828137026c54c80cd00b630f40698c4503de14642868bad187e3104068862d0289034e04d8a99019a016c61e81b7188e052c069850f1882187c0a241b780a6026c54c80cd00b6127404d8a99019a016c61e861f0bf2059c33285af0b7a225444f8c431892313462589450c2e0d7435487df0f7226f44e589c91059051604d8a99020e033402c80531442025c0478b7f004a079c0a28bac8137014c51081f503f603b40778b7f188a019c0b385bb187a147461f809b004a058c09f40cd819a06dc62281ef03ee2eb45bf80d11882141c2898c3f188e347c04b41b7819a034c16b810f036e30fc0f68c410a0a30f40b385ba83db03443b841b7812e059c5bf85bb03ce30f45d680d1188208bc6d840d3988e052c2fd81670b7630f42878c410c3e03440698665175a305c36381e708062dfc61b809702fa06dc467414b988e30fc2a785090a3617f46208c3d0c3e07b2066c053020e043416b82c9188e305c0668c451b76188c0a58c3f0a9e146c2fe8c3d03db19842dd414b8c46041c5108093011e00940a2c17f03b503360fb851f16fe025c61f4053819a30f402981ed188a124c6208507090630fa066c05303da311401f8a230b3a149c28c850d0a4a2a6461f8c41188e015416b80cd12a6051404b8b7f044206fc24b8c430296019405c88ef136a22fc00784a78256233a029c6ad00a612d461e44a59176003a07cc91f0ab503264e089be80a7014c25186ad019207b462284a501f231242e186a9092e129c620895b12ba272c4e0895f12fa19042e284ea894b184430788d681f3393c25180f90d5a03240f68c45094a191432085f30bde2dfc61f8177041216cc6218153185212fc623855b10d218b462681e3087112fe29d8498894b014c356897d1382257425240f98d5a03240f68c45175a089430a80f9029e05340e48c431852125c24a8c41187a02d40298c17086e313425f85b3189112fe3548865094e19144ae89c112f903260b381ed188a07bc5d681f716fe05dc0fd8a99019212fc620862d03b5153e6238c3f1896151636484d0897f07b462281ef175a07dc5bf817703f62a6406484e9096a076c314849883db35e40f684bf0a8a153c24c44bf9a7607b402a84bf021a0b5c1648c47182e36ec31185f90cc2058c4674dbb975a07140f380b516fe31042ff861f0cca1b1a69dc1ed1af2310c06487ab829e2eb20f6c4bf153207d40f68b7f175a17fc3118d3b01da19843d54d3b897e2a640fa8b7f03da2eb40bb8d79188600640088d3b014603a47274d3b8c46152429c8c3d1882076c11744bf897e34ec7274db18b5e310a3d5c0d7188214443d544bf84222eb425f8d798d5a16ba69dca991a7636ec6bc4d3b8cb21ab67278d3b165e059c6d88c490d5a19744518c471b762eb40a78c43092e1254620850f187936ee00c8011041a084454c80eb013d36c62d0859b187a125462146ad9a76393c59781670d5a085c1068a991af32eb40a780b111af310c24b8c408d5b2cbc0b28d3b0036004451081490bf20d9c3b587db07321ab435a86b1187a311c2cc8c430c3a1e543c8855f0cbe313434688d710ba135c361881d189534ee6228d3b188635ae2ca8b2e9a77311424a8c3d1a6b16745974d1f85ae043a4a2c895114631343b98c4891570b5c0a248598e721bca3d5c5bb18791dc65d6861f03ce2dfc2ff86610b5e1d3625f8bac8d8f187c5978bad03ce2dfc2ff866103da1c543a6851b0d8e30f23a6c5c716fe2a6461f80970976139c08380850d7a034c47285470dd611044ce87f512ea0db44a283b88d8f16d425fc14f18850e562ca8c42868b16bc24f434391b6255217dcddf05f6374a199cde1068a374a0f2cdd70686374a092c3950e9a049419940ab90b207943b880ab115503c66e88de31b9e03c46e543e987d212fa218cde11bae10c46e944b18962378222fc39508bd0a866e582a11bb9107636383950839140e42c85030f55118e6ef84631ba50c5642c831488ab11546e5430d90b20c3224dc49b1bb133b67488dce840f374c1038dde99c7374c6f38de099b33bac6e747779c16373a2c8c8590b221dc43bb47a79bbe1e9c6f14cc79ba2378c6e78cc71ba91f566ea87d51b9d33566e78dd31bc233b46eb4cd39b9e37547728dd298db374c6eb8de11d7a373a615cdcf1bc2374c78a8dd4981737546e78dd71dfe3782604cdcf1ba637847848dd497af37747978de2971337346e78b891b952e9e76e8dcc83ff372c0ff8dd0974b3c4c6f040718b2201c4363850310b239d25d0cdd71bba37546dd8de0973f21642c885031b61) (ReplayFast.packedGroup 6 0x26b43ab87550cda1a443fa8255095e20c412284691c4219140b3891088d32294453898908d21bac0b3863b04ee08cc5a148318d06248c3a6c2ad06da0a1c13f4645839a0b6a31bc49103321ea419c88428c1f1a0c0b745f5860a08a41958a348b97262421f45818c76059c253c1c11641066624886451236257c3d681991122228c44d816f0d0e1a0c39888d5022e129c18282e3127a253c4d687570d22256a253c49112be19140cc889102de235431987c30f5a246c25184a70c1e1604249803d004a1304248895f0c8a0664448816f0e861a0c34388a70c3e1dc412a8579090617b43a68181030e33dc6728bcb07f610fa2c0c49112be19140cc889102de235431987c30f5a246c3b884a309f2129c2fc8cd8894f22e449a89c512de05942d643b38c3e12ec2fd8776833319144af87c309221dc430782550926066446a816f1086223c1d9816516962d3428f8483168d0ece469803d181228ec0128253830e0e3a0ccc64512be1f143e187ad0922246c1298735022e066418282e3127a253c4d684a7065a0cac119858116561d541d98e77161516062ca8755186639dc1d98b8a894f2cf42ca8cc48333124424986451236045c39a895f0f86183c12a825303320b8c49a89c5120a23b425385810c7605b45a54581822e1cd4171893b12f623fc49a89c511da13a42378165169604ec09b848303160004001802d168e0884113890b0a4238b2253c4e9007a09442378cc70b3206fc07380d10082055c05c859500be129c6624199895e19144af87c30922246c12a825305fe0c2401e858104a211bc4808cc70b32052431680d1090605fc0f186370b2a33a45c58cf1049a17d44a88955139626044e489170332172c42188311a1d18de237859912022d2c5a28b47161618dc126851f12aa2d344c08953122e0672128c63b04a1257e2488645107e1ea24aec3fd05c5256e24186e8928b17e42be491b8e721eec3774907861222e401688d7927604dc45dc97b11fd222e461800e8ee320e43b847ab898220fc2f687718e8205ba3b4cf2d05c51d861b6843e8e9b13042f6806909921c844ba86e88e3b019c01246459bf2183c24886450d8f1aa40b746ad8fb61da425f46a9890e12fa322c2550c72191424887410e7223543a187b51a161ad43ed8367198a0c24182803d0af213f427c8cd90bda068c0a446458c3e095422b85ba8c8306ac052463582161bc230bc5f90619183e12a84910d1605bc377862b107e183c52084570b81183e31c85be857f1a5c374425389de0afc24882530c7233fc30f84578bf2197a129c2530922115c2df87a888af2e9c38382af18e10afe24882bf0dde1ea46818df90c1e225422b8cfe8c1f115c67f888b0906183a22bc59f16910afe41f87c50f761f0c248816f1a0e1a1c341874111aa1d0c12a8253057e187c453889b1146339c30783f107f612ec2fd8cdd179e060c2f642bf9a0e33fc31d82bf08ae229467383f90dfe31c222bcd051d1e11bc182880119861bac161c23306550afe44e889919ce34041f883fb0a3e33745e78cef0c5a060c25d86070bd9094e24884fd10a61ea4523816f1a0e1ad439c8df90c2e1f141298cff0c6a18ec41a89891392339c4e58951049a0c14661832b046630c415f845906b62d22129c73910a6341c3d488a71136228c6738d051a021f7c161882f1392272c4a8899f0c1e17ec330845708b22004129871c8c1f340468286830d0e183c67746178c721f6c67f83690cbe339c2fe88611a0918464e589c88c1f1b2437445ef8f86210c3d445c582ce2d222cdc9891c41153e1b186b50fb506de1ca854f036e2cba2ccc901044d153e02982548a77157c2be4503903a1af2275c6810e1112fe380868c814b029400980a8872b014c277422f8bb2177c09141f5938a246a0f6c60709cd052e30388ae8257273c46d8196819b1cf40a5409b8022006404f4053965e014c04d8c450b360e5204dc053165e026c0668c43045e07d204dc053165e30fc04d8c3d0b321414621822f1881026e29d8039165e026c029812b1532085c05385f900d201ac61f8211175a242c51084bf1882153c28480b50c3a311c60b86f90abe121c32f85ed0d1a228c39d87410f623122095c12b187e142c25f8c4082570334621822f0b8a3102066c5990255014e597809b00a615c40668c450a06196a066c5ef165e033461f854f0a3213ac61e40cd819a07b22f7c5af188a166e1178c410a0e07d461f453b8b3630fc29d81f48b8b1444095459b8a763104597809b1442142c283850509922a646228c3d0a8e08445d6854f0c3a16d40b2814d0ada30a42c7879f0d7a1a322a7cb2f013631042838c450a162a64108874c8a7708bc29d84eb187e310c597809b187a147428c8a99188a08443d5453b845e310c597809b00a603346228483187a166432d85710a0716f462487af095513ae6fc84bf987e08bc62184bf188e153c28f8c450c3e17f432f8b2f1136166c62444bf845e310c25f861f09d512fe1178c43097e13ae6b58c44897f17e4621865f114631242cd8b2e845f08bc54c84bf187e147427544bf825612fc312822f1532149c2948c45188e2e644518c490b422cba275c491187908be117809b165d08be11784bf892230f42d78c450a3230fc0668b2e892f1d84346422f892230f43128a21092e08bc10b8b2f0b42)))) (q (q (ReplayFast.packedGroup 6 0x70c0638113031e00b4099820103ea23e2063cc6301de124c01e88d316f6077c5378107018d03460a38df9027a03bc0b3863b066a13a4251811708fa19d40684b2f899229e233ac1c10a0117d633a8ba081a307ac27f85f514fa034459041eb808201842b98306827b37e40b3863b095e051c19a84930922128c01c813d0696070c5978113168a16b40f5896c968b23543d687b5167b20fc3794b2f98c6234c5c481df01da0abc5378b170592043209ec147066a1ab409e41eb9386240c0f54b2b89d214bc07685009617019c05146ad8e6a13a43d5850083d70c1c280413d8946051c6fc847d022e1cd401c81670c760cd424984e9068e07ac18282e3126a27144828963060e13fc033813d0d5a0b0c5a185f58af2198209ec3050c7606c433085f5168604f401246ad814e027c26380e70a5d07ae2578df9028e0d1c1a784a308fa045c39a81670c7612b419a85790d5a038c28080ed0082070418381eb1c511ab631d87b50a9e19a45b841eb931a045c0f58905138a24d417182e705fe0db41ee86ad149f0a5413b41eb82ce18ec183815709fe07ac3308b5488fb045c0b3863b066a22e41848935127627144bd890512de23fc18385ad1c6604dc27f87b50322000423e80e302ae07ac48b8b54946b25d44914a238c0a15f209cc02d0271288607380eb035611524e4c297053a09da09cc1950271270603282af04f926fe39186ec937b0bfc1848305007a267e480814892bf2674496895b86ee256635d84c085c31a4439a836f10020ff41704957920206ac01681389243088410e863301ce14d4364852e923717ec33041df807a077c01249178bf219820f8c2250c76059c5908b5503e229f218ac5f9062918de01b8636922300dc5bd488f850e131c05347ab8392010408b837700ca0abc17380c11ca224d23b8c323053608e2363c7fb0eb11ab6191829b07b91aa614c829f04ed18de4c6810b014d185e3a086750de515ee030857a8bdf0abc05e458192ea22d21d9c18b0265051e2448146865b0c2446a88b0856b1cd41848756845b1f0c2f7822d0ddd066608584d0828f12440a387390d3a05bc0cc8c63097d06660a384910e7216040b741479bf2066424881470f5a1ed437787a9108608b619c88d4828f051c248822d0612318c46a86c6845b124411687310e6a05bc63186a8845b37e40cc84910c6e0ad419c822d18c623540b786ef06ce0eca15ac6371bf2051c0b282550926124425188530f5205bc3458743004a0ad43e2805f148e059408984e9174e0104196445b92b2255a196c1450afa18142fc832d0c7626247478221044e1c840df80e70d2202e422d8756865b16b45a1896d12de0cb419789c3138a038c1198933134a24843ab42b589221ea415a863906ce2d0c27e86168c6f37e40a3849100461b1c46a87430a5b048c2eb857c8237046c47c44c180ca0abc1424469800204da1d9c6b50d5a20fa0a3c199028e302419c83b283bf18b406a818103bd0ece24883b310a605ba228c993138a258a1d9c3b310861e3c315873904aa06642488df90f6a18e42bc865f16e2054c6d643b389221ea41d985be885f11840e78220876712443d486b50e861a2c31b8147092600f41d984690af210bc01281490982068c228442f892218dc27e84f90eed0ece248803d0e861a2c31b8147092610bc1d9802509fa1dc40c086010f550ece21784bb028e038c2488637076614b4710878b102633623c5c6ff1d1d14b62488637085e0ecc08884bb098e051c07182550f521eb439c8731181213a4251862d0eee06cc3038e8f0e2a14b439086ff087a0db435d878b0a62039c113478b92c2258c4e189c51266264c17282ff149d14b626384e90c76059c2968965136a25c42d6442f828e12443d487c50e8618dc3c5842e8c8b187c330442f8d16124c01e802501c6124427c8cd9102610bc3228e20885f124427c868b09261ad401e802519b2204c0d984fd01c6223c21782b1056e1bfc341868707c20f8c3748323054e09dc01b805b0141223e071843d06fe20c62bc85ec8f17051c2488637098213f43b881810099191637f86448ee3038c2608743087e38841bf86ff0bda204c322c5f91d1d18de3a0867502dd11a6193831f0fb5113e4c680a084a71184113419b867230220a3c4930922066c63188d5140a234c51d816f0dde0be43f686b506ce37e43ed884304a6051c5bd419b9bf2066419c84910336214c3d4419b889e066419c8117033612443d684690b0205bc21f87310e720db418287fb05ca24f44a789ad0ea916060cc833910a511a635a819b06d21f6c6ff444f83320ce40cd8491089e10a43d483690569113e316819b089e115c29f444f83320ce40cd862d089e073424882550c7211a4429804d02dd11a62f385d31bfe1fec410878a889f18f4227816716aa199c29f42b58f5205bc35a87db0e71066e0cc849103360ce42f7419b8922246c18287350ee2066424986370f5a1f1408b8339108605bc34386830d161914418888f087e066c4c488a708d209542c082b4911f0ab408b830509d206fc06c8041111e39a472e488f860a1cd40cd48319086045c3e287ad060a1cd4122843d08d2066e3ab819b134511a644e86b50d22095425784688c8b1a2c3418687022e1ad43d683050e6a124c251836d05ca24d449c893d138a26744a7896f125a) (ReplayFast.packedGroup 6 0x17b253bcc6305fe0c2c1be8e2494eb00dc469898d14db0bd40a44a6781fe0792527c1c102ce076c58f4a3398c60e243a382fc94071ad41b187d6937f072403481e3055e2ef44d3c23f057622d6135835688e711cc45a46ad8a9e18e418ac3151b590c3603d873309222e9c274833b0f5501ee03d8254828f0a0475486ce80f71ab403d869d19c637e40a3834b18c61ce42488ba709fa11f449384bf0e0a1bdc0e486390e320abc3798bc11962078c2eb830c92bb270c4758e5e924f1af44e346ad8d5a14023b4c60109cd1ab6356807b028e1244274806101d6249c1a783470ed21ce425188530de61ad43df84af12ba132438c802b12c60a4435d89c511c2264c4b4c083005a33b24aec8530d7a271c11482770e46255e158870a924f01ec6fc86ad01d6018424884e9094611f44ab84c9005625844e1892705221aec1bb828292af37e4248807b08fa18e427e86bd138e0abc1158315145627d416482ba8d5b1ab4280492982ca2dba3b4c7390f76210c37946ad8d5a01ec39c849110a61bcc35a87bf1252120c01c807b0d3a124423e87190c7213f439c8dff0ed2059418a8b6e925301ec24887390d5a214c37987bf0d6a11f427e8147068e0d3c34b86bd138e08a449486a904ee23444df4929802e008c31c805b12522e644fa8a1101da05940d3876b029124a6010801701460284085837312ae2924215892892af17fc1864929945627d452480af085a2872483c61f173123d64bd89688d5b37e403d8739092213a425184fd08fa18e435684c7173212b434e88d10e3200ac4b089c3124e23d452f868d0d720ddc26048f58df61bdc37f872f05aa1a345268a2b07f2299a356cdf9092201ec23e863909fa1ce4256869d00720c5435687190ed2297c346870511e30abc65847698dee1cbc34682d105ae008405146ad8d7a0abc4e3822b14561bfc15d82c50dd911f639c87bb167901ee03d8254835b0a6c14a8332826b045c2bd40c78e6a0c1472d407b9bf2051c24980c700f60d2c23e81350a02062c27480410392018407580b911d6270c46f81f509922e3c0168080826b062c6318335007206ac0d681a702260594185813511ee270c481853100ce0094090857c8a6301040e4815688fb051c03d834b018e37e424884a308fa140446a84e90082072403080eb017223bc47a89b5129e269c4b5899b03ea1a44264802b0a5e14c43198715107e1bcc3d686ad10020a4c6fa87508d5b20fc348846f1d1e1fd43a882911be911f603d80c71bf2051c24984e9007207d423e80671216165e24180a088fb0d2c46a83350082072423e811302ca055c2a0c909133a23c472f447d98c6234c5bd805f055e1aec06088ed138a24a4260836d06e20bd435f41f58a8e056e35e8ce280f701ec28040a98316255a03ece4d0d9d01ee23e815b022e1cd40638147066a13a4251804100f602a403e80eb099207d44808b8f060a1da447141f5890607d2233c73505c60b9c17f830506da11841f041f580f6128c2748147095e031c0ad847d008202a403e84c900c20d1c08b81f5122a042413184670a820c14149832b184515063488735066a0b841ee83e305fe1fd44ae42e186da0b9c35d859683eb128c2748147018e056c23e804100f602a403e80eb165d02a634881170e6a0cd445c8309126a24ec49e89c512f6253c482896311fe26b40ab81350eb206fc0c5880108c2248203ec07b028e056c1a3834f022e031c25684af066a120c0d380390d221cd403e80ff127e09dc1148771060a20044ae407d80721cd405480a1050e017c01086bb090e01f418283731d660b8a03ec771149d01ee23e8117028e0cd4170890705c203ac030847d022e1cd406384af1bf2051c19a807d0316240418282e31272267446188e50d5a03ac73b8b41140629d42bd891500f62ca203ec2e108fa051c0ad8347069e120c2a384ad095e03ac03e8953122a1af4376407d94da29e403e8a71139207d41828a7485c3010423e814702b60d1c1a78117095a12bc6fc833509d2128c01c88d100ca1aa417088b90612214c49a893b126627144bd89c311da23fc09a818b0152039c05d82ad17ae1ed431c854085c312bc25680c7028e056c1a783470072069c170447d88fa14024dec4611202087233ac0631c45185e114827688fb11f46fc84af092213a4251806101d6185c2648675090613240758ae3122a0a446284675808216540a7852f14ee02e230bc47d01d601840208df902ca045c39a80c7095e051c19a849109d2185c0c58901060a0b8c49a8939138a267447688c311ca02e40a786750d5b131c02380808ceb03ac08b8e77199628cc55e857b122a01ec61246178a8e11f40758df9095a059401e814702b60d1c1a784af09fa13e435e813d029207d424185790dda254c39087b50c72153c32f8afa88fb120c23e80c71bf205940d3856d007a051c0ad8347069e045c2578335092213f427c8617003e008c08c80a10836013407f893f0d19185e3488735137a15e4171893d129e26b43ab87590f5a200430b8b970bd911f60638df902ca069c256803d028e056c1a3834f095e0b86468854709fa13e435e813d029207d4053802100d2013434641f5858627220efc92b1e5a0b9a0adc147066a1ab209ec5470af2008c3bb874102b5034618282e0818f37e40a3863b02ce04f407780d10696)) (q (ReplayFast.packedGroup 6 0xe961b9892b1e5a0b920e5c7b30c7236e20a5c9891cf904d64da8986815f105c1738f2d129101ee40582be805701ec249849109d2128c5d384fd09f204d46fc80af074a01042c181650226072c39f869d040e1c140328593099203ac01682910296020c46f88e113862714481896302ba056401581bf066a15ee2bd81968b271a7410386c30e7e318c2bb804b0ad61f922bdcc6303922af41a082af1765072e05781131bf2059403d858309222e9c02083a509fa1cdc19f815d121224144ce89c5118624d41718303141e072c016857a839705945078577039601940d58593025e2c3a3f2c69d007215dc3e8c0250d1a01a423940cd8d16033403480248b8b0184040459b8f5a1ecc2e38989115d052e01684c9031e052c04089630b23271447044738d8617b2233c7370676077e1bb81df12b10e960578df9026a12445d3807b09461ccc34887b106ea01042c18165022616a44b6896f1386271448189a502ba056442387570ea20cd41a081bf06161fe41be846106f7171c21f4379900a17b21bac7b1056a268c4e18933067e22e21a1c43b0e0e10fa18ac63b02da16b20e5c63b02ce19845b3414b8c762caa057cdff1bf204d427c84fd09222e9c03d84a30f6212bc05784c901d6052c19a8a030256160c2c88d8515ee139c2fd89530212181c23941c791a62404536414b892613a42488ba7026a37e403d87b1007a052c5bd80af00c203ac26484fd14f21f4476680410b06270c47580bb01720ab40df81c1032e18e41cc8314832f171c2cd414b826a02bc26484a309222e9c6fc807b0f6212b425784f909fa1f9419a8a030256160c1a985911b0a171c4c484e70bf6052a095c0eb0c76041c57d891b15d102be2518491174e04d46fc807b0f6213e427e8493015e318c4888069032e0cd45018583137e16445278989034e35545cd812b144a0e6c1d28d2505d23342095c7470255065e35d805f11a6318c3d886910e6629e43e88a3310020a3c09582fd06da1d441418e6f134504ae3a48a3e815f128c2748491174e04d46fc807b0e661ec401e84fd00ca171419a8a030082160c08b835314ba16442e3812b003e046408e8a4f00a2069c4c48b9b1aaa065c69282e7085a10ac49a8939180232bc38589c5133a02bc38a8963118624b4487800f014e3b1c1ba419786e60de40cb8343049904ae03d8df909461244249813509d22e9c39987b10b8a280c2c1835309fa0cd42c885c71b6e296c08b8041007a1a4427c802500d2293c0d38b9b08ce30040e581c7131204ac1738935127a27144a78963135a24843a8412b86f60dcc09588328b231ec438c86390ff216446da86ad8bfa197a233c1a7022e0cd40df842d02c23494482856d06e627143568a3f126a201423345c589d212445d38df900f61ccc3d8803d095a13e42c1833f0f56340c1cc87d70b8a26241b381a719860524182857919b20e0440283e096531cfc63186bb09820db41b883170d7d2af60f1811f03060bf2502c0ed038215ca486cc630e7e28120d0c1a70342076a05fc0ed017d19b6076829f838202e209ac491174e01ec35e829f0d2e081c33681151bf224340168041067e160c0b2815d121226744618a0f026928de2bb85ec921b37e414f86bd0d2e081c336811500f61cdc2488ba70946010419f858302ca05744868905129e27144bb893505c60b9c17f830306da205c08583e5124606ac3d98ed091ff205c15f435980b629f21a9c35304ba0d6240ac8170edd1d2e49a89c511da17ba336c29f1bfd158640b86ea8747205427282be861b0bfc1ee41b1834206c42f6429f8d7a12445d3807b09d237e42a387b1061a19b414f8c630d1a1d241d18b29005a018407587b109460104089858302ca16a44b6896f1386271448188eb11f2211c0ac80bb026e06fc156830b06fa118421d43a38f62151c35e88d10afa17e430186f10dd2042c390863907321fec6df429f822a0c2414f802d07460cd445c893b12f623fc732429f86121ec42a386bd11a20e8c501829f0ac21a341148a3706be0cba1d1c33f07450a7e18487b10afa1754301874b0de21a34085829f066228da336c30d00f637e43d88547095a12bc35e84f909fa12445d38493007a19b46318b7b0d1a1d1c3a48a3f01d62af4501858315ee254c48a84830dd92af601e8b7b147e03ac3d887d10b062af457b891518b92af607587d704d6099408482a3051a2a8251fc57900d217b2336c07b1bf21ec425684af09222e9c33680eb0fca280c2c18af70212096c13583548fcb03ac3d8833f0b06340c55f87d704d60422336c07b1bf21ec42a386bd09fa1244468856d0fca280c2c18a5b0d5a19b434647e58f621af419f8583147e340c34683990cdb1d2c3f2866c861b01ec6fc87b109220c3455e8b299406160c0b28b6a957b0d041d1c58302ca2d22186c07b1bf21ec427e8491174e124c01e830d16f629e450181c90b060e8c6004a7983920d042c18bcf074706040f1430d89222e9c186806101d601ec6fc84e9074519b639086e887470cec08b80410392160c05c83a302c10c3603d8df90f62151c35e8491174e2344186866d18c61a343a4857d0c061ba437886fb0e42042c41583990ff63722336c33b06ee22e449c893d133a253c49689ad098219b415a430d8a8e1af427c84fd092615b42bc830d18c6244434680690e8e) (q (ReplayFast.packedGroup 6 0x1a4434387490b1e138c24d87090e26377e3fc8715055a051a6eec9d7119e1ec44f28dd5093a24c401f8cdd09321ccc14886bb00c61a444698683144a200447c89eb0d9e131c38a85531bb715b46ecc61d0b1d23e64c889951cde091c14188f90ea5275e6ea89e5093a00fc7278cdd187e37541a589d71815337614886bb00c61a4415781c9050224bc73788f3132202dc07380eb01d203e43fc86cf0daa1c5466e4dd59baa37fa6ebc6970d7a081a6eac8cf03ea00f42b68cd91b9e27926e9c0831ba339c41404dcf8f621af44988499093a03ac024858f09c618746e48713184a032c1cc863915f5373653988de9b971d2434649718f5e25c213ac2751375372635e871313be0aea6e3c1c101d202da6ddc6910f6a36de3fc87509b63160c7254d8586da35e60318e829ad708ec05b4d55837e088269dc7090e1a20a415684169a6b070c22684149a4b091c3ad49d78d222794149880111a6235417c82ff0d76275c4958e6f048e25044c88a6d13d61b3c0c984c709921c542a9865d1a3f1ed43ad4d0781ce02da682c6bb13d63aa44eb48cd84fa0ab415788cc9a03214c35e82b90e2533c62ee85df071d339e03186bb1ce6021a672c8e913593376263855699b3151c26b848e99ab1a943a84cc58b8e247c3884cc380921272657c7b30b4d31c60d3814894f3059c53c4c5d8966154a628c10101493136400875083c3173c2c741d983c2177c0ec4c4980d61312188c311063209da35bc7cd0d6d28ee51d8758988f1af43864c4391aa0d2c4298b7f0b6605ba620c5eb03c503e632e80f8987f162424c4c3d85721c42618c82117c130ae35e8721107e1c22614c6810e25309635e87210b8e1c22611c78d18271f7c4a4482780ce037240fc8270baa207a600c91f0cae156a5a3c065016d27a625481750d02123a4f2cb89054237fc01b88cf0932127400c89e509b2123c2bc856d0d021a0c34a817513d2278c2c68c2b0f6a1fe44f38cd5104e072460981e1034205ca4f4c4990f62163c2ee84e30c3a18a424d855507321fe440e81010382304a4f2c49d0092010c24c8dff05421a4401b89e911aa15b42c6857913ca123c67184c709521ae46698cd5100225ec14789591d521b524f2c8d511a61a0434a869f02ea334c5a389df0666279449f4b479002212c41f8795104a1ed431c865f1b7d27a624e8049008612641508dff006e1ec42b6858f09c627a424784c714ea1ccc34888010ea228ee4d4899713d71aec76949e991a61a0434186950d3e1c4c4ef893f06220be44d381e493cf234c3ed836313cb0c4417c49e3907e126a4f0c7330f121d4c19a82ff05f1277e38982cb0e11277638a8719107e13aa150c8d10541276e39a83051c690a7e03080e9053d275e031828d12f60a0a4e5c2870105271641f870a93871cd41828970936b045c19f82e29023059c40849b3855a0abc5a349a58e6a3c0a4d0c7f51d1d267641f87c30de5263e089818b125a06aa4c0ce5f1ca609f24bfc05b021925ee1b6837112f30d2c51d49718ff61d4a4a7c2b7087925361238752924b262c5d048fb8e82212c37948f986da0bfc35f48d988de0f84463c36d12b20df245fc94f1299003e4bd800e911726744454481936a120245bc9b512e122564da88fa8fbf26d44d944a5938a1292352c9c51349186e4e288f888ff270c23f4029930200a22fbc98112fd17364d0898f0d49095e492825680532364014400f918e003a240c8bf001d11fe45b800e87f7127c01584a082e3278400b8685091e095401589e30a0e279428489e70bf237e400e84a10c3a197c44f89e90a16275c330821713b617dc240847f112a27ac3ef821113ba05c430d821b13be0fec1d6824d12a2272c4bc85cc96772cec56042e185c20df241bc291106d07ae07481ea957b318c55e48d7822a235a51fc06b147d237608988dc845b0cd41164b2992b62ca2055c62f0155092640082488c6b1a5c31a4b97822e283a3b8c03b0ee129de1848a76944303b4510443198c610c20b9c03902e5233635e88cc8e3704645cb43e986be0fa2017c50d0e3500a6014802e96ff23545bf4a4f823e293a17ecc6305f92f3e6318e2485ef318c17b42f998c60be25c4c03717110bee1bb82fa944b318c5124bbd872a310211cc22904711afe63186be96ff0d2c5bf4bb3851e2cf203dc72100f518d640b863497430a3c03286bb1e0901ee35e807a971f019435d8373051e0a0c79182de97170cd419c8b7f90a61ca25acc6b30e5d23fe35e88fe969b1ad43ec4493822a124a5a4c7e910452d1e429870a968b181c4114b418046249a11ec29104792cf63fe8b2b8e321b4a41bc6bb00c60ddc41b48e5933a2392122c22b04891a6631d86989307270c4c18e8a94f307040054a6d98c60be417e82ff06da0eea52dc90b0141293e6318a4e9197232c0074993938a264a527c34b070e0bf233fc447044d04d609a867e889f019c01b844e946700dc5ac432984660ca20d8c03703620282507c36f06720b7a357c6af0d1900ae0158254937f00e401249af8d3a081a4c3c1bf087d24f61648108907b20f43f9493582ca16a2499c9c3135d24b60b1813283d707040b381ea924318ec487c1670b55240e230819f06fe0f8246bc8d705c523ae1818195026123861bf8188918711842204593805a05b47064493860638d2248c0e31d1d) (ReplayFast.packedGroup 6 0x6d40504ec181063b043684ecd8d221b3a728c2ff06163942765c5850bd93b262d78ec78c3a388a762c67108fd003e007892e9ccb044c7324ec385fe0c241be83dc9d7b02ec24088ee8db30ab436c4ebb8d3a3a0a75cc69d13c53ade314858e9d6b1054209833506da0bf2759c30306de0ed2507c1130606283a4dac7371369386607380ef1c3139ce739891c946f15ac51b4e9f82ca3a7a758c8b313593abe11080cf044d3ab61478e9386e2018c7494dfd8e2a1c646fe4da79b4e0582754c5e310ad2df65be840e9d4f005c4934ea58042249a750c3771d153a7e32d82269d3b1a443fc86390f6a1b542d1804f13313a6e41587b30f0d347e34887f91a3d3a5e499896c9d2b1c844564e938d760a0a748c6c3100a1fca745c73706760b9a724ce4912dd210674388b8907320e442085ec9cb7396c48e4e898bfe19824f1c03913c53a0e26384c90072123a73fc1bf01c939ee1488dd29c571ec47154e7987020f8a73ac2ff11ad37466e880869ce72254496c113125918062a3848f0c02133c2f64e718992374a735ce6f0509374e0318dd29cd30df41bf81229cc700b472680809cb722540994e3f86960df471f432585360c9411c4e5986fa0bf272ac37d062e394639f86be9c9b04cc44a88e29c93186c0994e4780c611fc46f807e9c7f235417e4e3d869638e61be88d505ed0c3639b833f061938d62a38de09c670df4718c31705ed38ae7158ece9c5f019c48580dc9c5726e402785a688f317f4411447788ee09ac23c4e27855a037a095c117008204aa712c6bd0e421c22711c55f0b1d387e4c482209c33073c0704e179d021e32331c6210cc5383e39b8041089d232e08b80411195383607183e09c1706fc10e404d809a37fa703c96d0b5537c624e8ded803a249a6f4c8430f4d379622e8363087d377e727849c9bbb0c8c13b4dd58c0e20726e7c7351b75372603080e91ba9274e08b89d2967709243a8444f822e113a095c1c90255274e0e4833902c1138e0888e1e889f26d41ddc00f127504ae7448160809b138c39a849d12620eec0ef89d310a612642c5858d187e04ac6ee898d0d76045c0248043007e007400c857f00ca00dc22789e9111e038c59d83351b92013402889dd1716277c3e2893e9b931c6c1bf80ed0382059c21e8159055a35ae6b589089677038c4c68117006e15e466e871b14f22cec484890511161e04023830d01420a540864cdd809a17b4028883d900a20f259dc63b02ce198450949dd809a0144346430d85ce0b8c1b6830c911f1a443fc87190f6a1d444d48997111d274e09584e3077637744c68735093a24c40ef8691022e00fc00d84990afe113c19f8ddf0f6215e42b6858f0bba187431489d313ba24143c086a5136a0b9c3a882ff06da09224eeca79198d274e3d887f9073218e440e8dbe87770a84095c44f09c61cd4031812b060a0dcc146893109321274075857f022e0b9449c8f330f02262c11d89411346274c4d88ba104fa391c61286bd055a1fec59d83ba8257113c095869112621274008803f19ba37244ee86810d8a1da63b4848e9b9304ac227849d126200fc66e88cf093a010c0088499126203ac26482910af215b42c785db10aa139c24786810d3e13ac4ef82a712a62a720d9c8cf11de3a843ef8e4a8257113c24c812b119e157c6e7412b893a012400e801b0032004424c89310d7a113c61f8c2b0b1a162c3da8547091e1a3426384df099e1d043cd8791036617b46e4812b06fe06260e68188889f138c4f2844f1bbb24c45d0892b022e3cb44ed49e389b2123a265c1011bda059c0e088ef05de0562227c4cb131a2794348803709c61cd44988499093a019400c801b007e077c227833f1bbe13646ee89e29bbf1cd42bf8037067e045c2d7814905fe0b8c49d8f330b92268c0b0875703821ebc078444f89c61cd44f28931093a077c01f84cb006e30fc26c844f091d077e08b833903bd132e27189e50d221aec6f484ca907b0e0441e44cb919e2794148806309c61cd44988499093a00fc66e84cb067e278e2bf856d0b1e215430e86291be20bbc1238a791b76331a265c4e3093a045c4f28931007e337400d8019002212642bf88cf05221aec031873510a6377c2c6858b1be20bbc6f2848f13c6135426586c30bda06cc1bf8189037e07340b381589c070bbc0b04e01857203926fec5c70e2137ee31985329be7038c6f1444f89b2113c032898d0d021aec348885309d62b044f18715055a1fe46dd814713460a1c5398ded014937c635d86911256265414082ad198a1c443fc87150d9d37b60738101038202da6f4c6751256091c4d249dd8522018c35d89dd158226441568de79cde0a026f2c7f90f6a275a6f1c7c3115d377e340829100c61aec34888531582278c6ef84ea911f1b3444786ce9bbb0a1c053444f81ea113a4eec4c90da21c544ee8719091e20fc76587689bab071405b49e5807a33623d5c3390f5506ce0d181b30bd9138e2718dfe93af1a4424784c71d621b5247cce6f132227aa271c9d70e6637544f282910d76018c34888d31262127401f8cdd119e1ec427184c91bba289440088f913d5377624e801109321a0c3a4858f0b9e176c273848e89c7275c46787b113ca375424e8931007e3374008873305221aec031869111a637742718a25100223e44f58de1898e123a271c4990d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb942d285a9076a0cd439a887d1bd118960328e6d04f9158e01c807b004a1a142478541141a158c31286290c3a27f450881c10c763bda2b1c2550c76245c508439f8356296a0dcc7351c2105e6224890a80f70e7c03d8df8828305fc31681e280f70e7c24381410046007c088801b007215ec05080a3031604fc1eb82870a823bfc0b2873f00f614b448489051316186c099868d055e3a6203dc01f073e00e42bd80a10056006c06e81bf01be0ab409f8141014605942a082870316121c2b1811102f20d040058909120a1dec4c5861b137604cc74d800305021aec03d4179803e0e7c01c857b01420f5c015801b01ba037c0a080a31dfe04fc0b2854102f2121c2b181b906e206ac5d281dc837306fc162828703720cd4005815b162a1b620dcc73f0c0a0c3c0dc820d0416200c3b582f7071e1fc467148039006112c5ab8b4f16aa21c4432838f0fd21fb45bc48038e7e20943b68803071e0bda412c463115e0c6c41c82a51de1207e39c876e8e9b394c05b457b873e128c0a0801b0a8215ec07a890b0386059c31d85a512da3b7c005833906822e9408f81dd122e2c822bdc01b0a82039c0a0801f022200e402081c90a5a242411d82af168d15062bf83fa8a5b072402089d302b205945bd43d78ac6288c09f439f8072123c34082a10282008c00f801b073e2dec6a881df12610e7e1eb80390ac6123c34e82a10282007c2be81650b9e175c30285f90c06029c49880410392078c1cf8173163a0a1c2968be50a0a01e2296c2870a0e01e2253cc0517e214645f3439f82ca0e7c5908b1d164a18f4364891f1645106e44a88ee87af0504088801b07f6127449884ab0afe13a402081c9068215040b0430f878e0f5c17b41e1855e222203cc6bb055e019403c8e5e82eb1b140ba4141803e006c01c83fb0ace050434e848f1bf200ac11781e105623bcc388422f90a621542c741e1828237fc01c869d091e37e40b284ad095e00ac12a857700360fec2b3857f03c2008c00f8111045e163439c868d0d8a1b0c02585ed1dfe05fc053830f00820bc43948b8b069e0d1c0ae82771212249414d42f18f761c6439786390cbe24a2117cdff02ca1a7424784a30ace15fc088858f0c3a18a411782070e7e1aec187839f00820194178876b1d4625b476f8e6f02ba0cd417b836d1e4a39a2178c1cb05e10e7e0b2863b094d0c3e00f801b1c01072e38c872f03950bc60a589890df2065c17884408283006c1fd857f03c2007c01c81411bf212ac467848f0ade127449886810b6613a42778041073e106c187805d01fa211c484823b08630194336441b85623bcc385439f8b8e213c37d87190ff21ebc40e8dc4861f006c0a08df9093a13e427783fb007216cc2d7848f0d2a1a7c3418681126215bc2c388cf0956159c2bf81e1061e39a41cf870b0e5e3a4407185ed02fe11021cfc2b70dfe24fc22e8e7d0e321ebc1cf8d60861f1ccc0f08691003e044400d803910021cac16d875903ca012c4d186bb00ca0a3c15283890fe63b7c73780a3014e207c423828104120ab42bd414180360fec2b381e1003e00e40a0848f093a24c434086830d3e1a5427784fd09f2163c429841b0a5a14ec5bf834b0c0a17e430180a701420b3c1528e6908620c3c1e687db1dda3a3a20dc1e10d22007c088801b00722dec08c8579027e029c0508287059e0b6c66e86bb00ca1c6439787f91366051a16dc691134a092c4ed414180360fec2b381e10046007c01c84a304aa00ac25784ad090e253c5bd81190af2050409f841b0b1e17743a68801104a0dcc73382db19911d3600d83fb0ace008c08c841b0b1e18a430e87b10afe1d344b78e431242331a20dc58d13ba106c0ba474d83c2007c35d8039014e0a1c00d8b7b0e6a046434883fb0ace008c08887811c82264c3528dbb0b8e1d3412486cf0ea21c543d887090b1a1b144ee474d86da1d3417387130faa163420d494f8ace078400f80390a5a14ec0b285cf0c0a163c05380a110a623545bf8799059e1eb4751896f0d4a3b84734829b08620c3c1e6894f04ed3b86348801f00362004395875a83c3007c01c82a10ac60784050813f0c0a3bfc6fc857d1bad07861508df9054200ac0f082a100b61af42a38023003600e40ba83fb095a1a34770858d0e722354296813c9dc330942b186bd003e163c42a8713056e3ba435484651dc13ba62ee85cf014e1bc40d588210ebd3b862b1858f0c52187404a822083c30a8412a85471dc20a8402d8563003e00e408682b903c23bfc053810b06e6399c77488cf023215e40a081670c762cfc5a182db0bba1982774c01f0036048c0158ee89dff158c0bc8123027d3b8635e87231dc1078600d8039003e2dec2b182a10a8e056c6fc8ba71bae07842be452d8ac614b277ec33f0e6e1e2277dc25505413be612a8eb89def03d406e4ef5868e210c3e287289de70b4416b80a29d2b171c07189751d293bc636081749ddf0404112480f835605ca03dc6bd0e4201ec374880f0af93bb637f843c9dd7138425485ec875f0ebc6a24ee983aa0392773c6bd0e11386e0308e1a9dcb0ddc0954ee3822a1292770c2cf0dd93b7608586409db7062c10e4a4f91aa293a76cc28d1c8d3b5e18b83e09b9b01840168041031e03a46e6829e9dab15fc24c4189833e0622769c061005a01040c780e91b8e37366e680809da3) (ReplayFast.packedGroup 6 0x16fc3d684a302ce1cd42d1896d12de3ccc35283a3171a0c145cb8755131226821d1c7350d2226943a8846f134106c609e82330f2a1e643c886b50b7e00ac3d684a30c72279c39a8483090e168c4b6896f1e6629cc3528dbb0d7a384c34687131a0229645208a1114aa0ab402080650a16053405b413d846616fc30e84570b7e08cc30e86330f2a1e643c8803d092a1eb425188a70362162c09e85790cc2084410b8149090e0bfc2d183a312da1cd408b8f3305c60b9419c8760827b120c03d8579027906c6119861d0b7e00f41da801f036219541d5813d8046228c119861d0f2a1e44015842b090a1a3425e84e7027910ae00f842b0eee13ac01186c30d1910ae36284c48363047400f81670cc217542e985fb036203bc597813c876b08cc30e85bf122e229c11986330f2a1e643c885bf0f5a128c1da821d120239dc2d182f912da1cd408b8e671e660b945cb8760876b1954119861d0c661e643c885bf007a00ac3d684a3062205242af82ff0b46121c4b786a507461cd43ab869118550e8e5bd82fd19c6061c3f884c30bd90c46744820c846700ac11986330b7e1ad43d684a3076a016c1fd8ba7117a006400d80490746226c44888a31c4a1c4438482ad05921ae436186c5021a019415d86550c9a084410b842b02ca05242b6876b062217b408b82db11c110ae2d58b6d16d225b43658de68747007400d801908560e8c16b8953021a1cbc46882170a8e1af4053868d0dbe042c3ae87fb16d90e8e1d1871916d110ae0b28167042e05246ff83670fb50e8e00e85470d7a1a34384870d0f1e188406583990746197a1dac2330b7e1ad41da842b0ac614d428b849e8a6b16fc1d48a7a893f0fec00c88bd174e142c05880eb01da0ea429a849f16d223445a9872e8ac70ed421583fb003222f411985bf1122228c71287090d8a158c1d48b688ac7145c2848a7b15c605940b385fb09ce0eaa215c3b5046616fc1fd8ba7117a00642b18a7b02ca059c342820d12022a2c0a680b503922afc5588a030f2e10ac5238373158d1a1645e83fb0032006c2df8233076a2e9c2b18a7b02ca059c1d586b50292120c1b38ae30fb61f5c2648c2a8ac7142c05880eb01da120c24f4535841a069c0b28b1e893f02841068bec876b16fc5758b6107f62e9c45e801901d603b40b283ab834e165a1d4c1651bfd08ce1d4802b0b7e0ed431c863b0d6a2d8429a8d99113222946a383ab0912120c6bd852115d60b5c24f83fb174e1f140b28019003601244a98277034e029c1198148893f16fc0158d9b16c2059435a8dff0fae280c1b38cf9093e333229ac51f090635ea1d4c3b50a0e0eac1d485bf02ca120c5ad43ab80860fea1d4c6b50b7e141c28985150c720eac2418a531b0622644528d871a820ea41b383630f8a332c677849f874e1f521d4c639114a141c289863b07f62e9c0248953034e0ea21d5c48315c50ea616b88990e42254c49f82770ee237fc40083ab1b0e2e741d4809918bd0ed61da85bf02ca2d9a1dac02b095e365c5b3803d09063604284850b1b562bcc16b83b506ce0d8c67f814d17fe0fec5d3801b021a08240a443b59b2e1ad42df84831b02142c57985091b560b5c6ff8b67007a1f6c3eb889907f62e9c6d78167003201244a982771856069c053880105350eb649d82de818f0ce406343ab9aa61c8444c88011aad0d9639186bd10a6255a197c06702e228ca190c04f13550bc60b8808b0202039c033805f00f600e40898041042a0bc4150848f0d1e1a0c34e832113120cbc484823b093a127c274853b017217e46aa432f8082044c0ac815d037e0cd44c4849d093e157c29d822f0bf2180c3c5819686431aec08986390e321fe43da85a712da25cc4b78edf132e1a940ae86cf056a0cd41478e5885e300e40b8805f00ce039c08982150082022c080806900d6128c19788ef12ca0bc415683210c7216944b68edf02b200ac05a85350e2a1c6462343218946010408985c70642065c0df81d302b202e476f84e912da30a41fd8ea30e26157c343858f0e510c862e3898909460104089833502ba3b7c4b685a50b5200ac1fd87130c661eb43618221115e074c2af86030bd90bc60b880670202022c02f80e702260854251832f11de010405b81bf095a0bc40ae8edf12da0c842d242f1820205c403380e70082017c03d80ff0116044c10a832f11de02ec1fd84e9016e06fc495808d00420cd419886390b4a25bc35283650aee0eac2af833f045e1634493873905e21ca21d5ce55135e375c1478e5686cb01ec53b8d1f0a8e1af437886030a750cc64c48c250b8e1aec5a8843e865f010408982ef116e05642d281bf064318cc31c8e1e842b01040e482af1ad605620b8c07b007200943428c63091e045425185630a820ed4073890b008201940b881c9055e35ac296417180721a14631848f09460ed410a80a712160194080833102161aec190802b02e2318c50489fb141604bc28388cb12ee1692190c21501fe040402d8c6304521a2c01c8a0d14020c842af87350a760cbc44785cf0b1e3bd2190c2290456280419084ad04ed0cc66318229060628041948365140e0cc450089fb0eda0eb450b421598c618140d58095042a0c0c5068a0113fe281c29d876d0756285a1dac1150142028c0c581ab050e0c0c1b9813b11ee22cc44a8f3312ee250c50789b505be)) (q (ReplayFast.packedGroup 6 0x1eea10dc11302ca0eca061c0a90b7e059425187ad0c6616ac4b68edf0466187435a80b3066e044c24a802b04360cbc0208159037e08e410e85ff0cbe22440614239914e0da43ed81ba843716fc01c80a902ca128c3d686330b5625b47378edf0466187405983370226125401584851732224445380c31c5e019c0df81cf028a0c4406f815900160ce404f82ad0012338c1438e56818739bc76f8113008205740ac8335037e07241608e2081670cdc05481130b7e059435a8233092a00ac3d684a301ce016c061804104360ab4164810905e200e404b84c711a2023c11c86330c3a08445cc85ab12da25cc76f8e6f12ce05740ac852d0a5e0cd405983308473010408981650f5a0a7411c8319837e072470f429d8c721cbc38c8b6e8437010408981650f5a0a7431c85ab12da3b7c0ae8159066a06fc0e4821b166e02d45b1421b8c3a086c32f8e210ba208ba14ec29d0632224445187108633059418c81c911510c6608981650f5a2624110818b063200b472489348633059404b82f0853b010408981650f5a06fc11cc1591dbe25b449a40c38b7e02a402d82330d6a0cdc0b284950056128c48580f7005a030c1d1896d12de3b7c737861b053a03940df81cf0422083c0a2800b0f2a0ce419686390632399417f830b04710cb659b8b5507f22dd214ec4a30b7e08cc01580a9066e0e8c4b7861b121600b40898165019e0cb409980cf121605940c5829d0c3a115a14eceaf06d20a72196c96d022605943d6833d065a195429d83ab0f750e8e3d68934867b00b408981651c910a76757829d0c722d345908b110f321e540ca8b4b16ea102c230429d865a22945888b0d0a262c4a11cc0e5037e051400587910f321f143d1824505ee24fc00a82771b0a0a7411c431992160cf431c80f702ca1eb434e87bb0f960c641d180e50c52073c0a2858f068224243bd873d0ace262c4dd868d004a1e1c35c88291c4a0a4403182fb05050e8e319890b005a033c1d143ab855a3b7c737893305720d04005815d0f0e101c00488291c4a0a4413e433d8f5a22cc4bb8934828b06fc0e783410015030e0548337121600b411985bf01ce0594251805f0026030c0a286330c720cf434e832d075623f445988e512ee02042638ea2865b062c0ca832c8757242c01683a38746065446e43a3805a11bc110818b11b90cf608981650f5a24d44b7861b1cca04cc185818b065b11bc11041458042007c02f80a9005a0cdc08985bf02ca08cc3d684a30b5625bc30d81451cca04cc185818b065a0e64501846f116208842b28dd8865b008400f87990659051605485bf02ca128c3d685ab12e623944b3802d01ce1a74241856b0eba0514346833d09921af219ec0830a6e0a1c148871509a10cde05481130b7e08cc3d684a3124225b44b78edf0c36211c2c98165092a019c2418170863308ac30b41f1852207c2161c6c109890b0615680650661061e0c3838f0fe226ba128c02d032a03ac04041f18992339a0ddc5770cbd06c617f89b5063906762ed85e10b1d043e38c872f18aa18e403887190e5e3182054c0a91bfd03c639a81170339031613b89c9064608e2054c6b50b7e00f41198495005602a41cc87d7140615e4135827104ca0d9c1b480f10abe163c2ef86290c3a189c0f88483021e05240d881a702120a8c14681bb018a30b42838c2e818b0cfc1a08b7b018a38820ddcbaf1866053459841b18c76059c0dd8b4301161caa087c1f107ae15ec0878220827b1a4462640f19d8e1f541288cc70abe3ada054c6b50b7e00ac1198795027a06c43e280a90c76121c0788689045608a4160846f0b32016c4ef82768583318c114832b060a28c42418507145d09362648d04833b0ce441b40f1827a16fc054863b03621ad4119802b0f2a1e4434684950f320674078846f0b32016c39a86b90f8a093449c8e13198e0734314855f00a1093666381bf120211bc2cc81170e6a08ec4cb824d00c60b042178339106e3892160c0e708de01044a98109016e02e45c68e8f05920abc28985070d22244c1e2843c849b039c48580ff0ee201040328277016e0ab412240f1822e1cd435c8495060a09341b982e512721e044c589470cea03c40d38227088e262419c84c1081e019c713424d860a1cd435c837305ca24e44c5867512162e84712419d807a302446982fd16f61fc40c384c3071e15e463640a98b7e08cc3cc813d00561e443ca81b1067a22644528319049a1cd43e28e250e4a0b0c160819d0672094468780a919d20fe41f88c7302563aba160c3a31b4106763ff87f70339093619b816b16950676160882f16ea357c0b3824d0b3224044aa805b085e2e8c46d819c8583273c4e888db08b609345aa81670b32240402d842f17220676084819c849b09342298167057a0b0459b8a7d12fe0ae21d1cb731a1a370c6ae81670672186412688350c222542161c3051002335c161828f18c90c6660488d305f20c64712872510020a3c1528c64867b06c411987950f321e4401e849500561eb419e8c0911a60bf417c82ff06da389438887090d22200415686b90d860a3c5bd827f00be061c7378147071e3c7c29182b90a120104312433d836204f411987950f3200ac2df87ad09461cd41d185ab16c62dbc5a58b75142625b419e83390c3220d471289cd0d221c5c2e68982874706c409e82330f2a) (q (ReplayFast.packedGroup 6 0x10c414884c30cb213bc742853e8987018407584c90e323b02218c6bd0a8e1a3400e85af07f50cf61578414853f070433286230c3e2fea102c131028a17e42dd85af07f6126400880190c3e13bc33282a10ae2127c38c87330f5e1fe43a889a9132e04e635d86cd0d9e131c143828f0356029a098c1310f7e1ce409c8853067904e60988575027219640ec8145089a04c439c87bf038218cc0b182af040a0a7c4848edf05de262c48c89490f260644218841510521ca43f3852e88630c5c39c83350f460bdc4638b40853f211c44b857f066a1bba102c1c106720ddc5be8896826304e432c81c10c9e01040a28633026220a4429884b089a076414f80e9098608142bd843103360abc6e48f2b1a69066e19a819a8af71fd43fc84b30acf1af410d4205805a058c0c78e730409130e26385390a920abc769804c853f04e432c813110a6076442581c10c9e05140cc8431053e14e42a484dd009a20740b18b248863113423b8c30853f066442981d910960704157829f09661bf440e8bc2853f0abc0cc81d9089a070414f881d17c22f0c29682c704ba0aea14fc6bd021608062a386ec826304c426141998fea1fe43fd84b309ba0662098c1390cb218cc2d7829f026201342e084b1086104c607481c1022600b40b1818f0402246448e8edf112a225c0988335061223540b7429f8272196407481c1008218cc274829f14e6246446781630ac7063c100453f81d207040b1818f1c52211a261c5af098514d648286a50eb114be58b852d1635130e09c85bd098514b6163847a898708cc25889e3086314fc2a68708827316ec0a281390e32010431985af08b6130c264806101d614cc4b0896512c629cc4c980b90392214c21881170a5a1efc42c452d89921c6434888cf0ff200b4366867b0901131635d81468987051409c85710ff215bc2d7845b0e3201042de88cf0ad223ec089881d098a187c26186651d0608cc42986fb039235d4607851d04222c0a262c0390ade05144f48d9b16ca058c0a7864917fa17b410981cd042208340348d4f013e112c19644c3828a15bc2b885bd11f620742b488cf0ff200e424f87190c3e1994261848b1dd612ac00d84c50de623543a282db06ee01a40c444c58e02214c67183770e89130e2478d910df608ca25ec28700ca042c157837113010b0619c81b9822e06e20d2c05b037904e646781a5058216ec3248653086216bc2a388530d7a0a8461f84f90956006400d801d1bda1a342de85690e821ea42f68335027206261bf81888863214c5bf85b7148d0b061608430892b019423f4431808216ec0fa83ab03921af419c82a1138e03ac3a588b88757072463183770f56397c33c88ed1c8213020d2c041028a18cc07681c102c60694226820512323b7c4628847066a0ce42bf88d50dde170422d83aa834b010442981a5058313a46fc8c3e834b10c40b181c101da18cc4778a7305de24644238897040215fc19a818f0f52170415041458186010432b865b034a233c0a2863301da171c0b181c117ae309415682b109d202f40328a73090e24642bf820107f6062c0c7819100220064021810b0985069606185bb0cae0694020865b0b5e233c0a285c708b63a0c34185bd133a058c21888ef05de211c44b877f0ef22dda0d2c65b0cae16bc0d28a731bf2116c0208430834b37e432d88cf0cae03b446f84530c6625842d7845b0a6605142e3849501c612f424f87151346264448c86470ca200e42b882c1091e16f42b488ad100a3bac0d286bb0daa0a1c76187590e621ccc4ce42c181da171c3408683091a20f415886bb0daa0a1c1fd82c10382010c18884c3821a027a25ec715028a171c3fa85bd1159125624f8991092a27aa24fc6910ae112564008570891b1a043854487940a211a22dc4e90931114e0c7802d0b8910ae76f884687af1cac4da89108767318c025868d091a00921a2c6831bf2123c0088344845b045c4da82e30b1208b2186c117061905162dd814512610bc6361883b100a1d1c1c287f2828b18cc32d865705e205141d988ce876b01044e943b381da0eca1d5c1c501da081448c8a7307550ece0e28163008208144ae8918828b0bc42dd86570cb613a4498804d01da07140a2849d0086058c5378b1b05a60432178c5bb0cae196c17884e91262013407681c5028a30fc24e80430092058c1a08a6f163222d408643ab81da07142f743a388a214ca19ec5af0de50cc61bb8330866f1cd4198c309065f0454172432d850e01e40854311831626340b1820085e3195c32d80c3055e02fc47782ef028a0bc441f8341112e233a178c8ef05de196c0e288cf02c6225c1fb8b268583006403580691d960fea11cc589174d08ce34186f28437151c37441bd821a0b2416b8710830f151c491414583b2030e49885b5174d02ce79989b4815316fc119802b01520cdc05980c3028a086c3dd848302ca12543d684a30ad615dc3b5875d0b52163c4b685df0c523ccc112821f08de26240de8a0f02e201ec0c386be843716fc119802b01520cdc05980c3028a044c0b287ad094624d44b6896f0a763b7c30d8605043e089c0df846f02b20c2c234414582ca18e45b18a7d0a16120c5ae40c38b7e02a4059833702ca08cc3d684a30c6618742d5896d12de3b7c30d80c3005a086c22b811302ca1954453821d037e056402081450a76) (ReplayFast.packedGroup 6 0x10419a86bb00ca1f5c48489050ef6262c11d88e5132e1e044dd8ba1136a0b9c17f836d023a1fcc055825f035602444c6808b01da058c05b827914e1097e2f0833504860fec02f8349069e1f5c48488e513162e844828781136a0bfc08b873705ce0db408e80ab003e15fc35d89970ef626ec3f98edf12da08ec020825f01da118436083e1061220342b881650c7232ba12fc36d00ca1aec1a4834f0e6e0cd4130825b016e02e413c84e91bfa1fdc3978711084619243f8411d84b2097c12d84c901d6042414882a7010a2a740c583e509cd02ae02f8349069e0cd412183fb0fae24143c089b51212262c5d0877b13763b7c48c89970d7615fc3f980ab035626340768309062218ec2b840ab866a090c1fd857f00be0d241a786bb0fae24244cb89050f021dec4dd898b17421fcc08b873705ce0db44da82ff047601942f080410456098412f825b023a03b4086866d016e13a413c8dfd0fee1cbc38880ab151d1fde07183e10fea3b34406411d822e1cdc173836d136a0bfc230830d07c20a1c3fa87f10882074c0e687f71026201440685ed1172047436047f78e321b4c26387768fe320a43f885c68fe7045c39b82e706da26d417f81bf038211840d58441061a0f8441485c7050e1fd43f8c78d0e3219ac36747d7822e15fc0208161037e07043eb898b11ca2e8423087f103563b2411047f184be096c26480eb02120a4476d80848faf1cdc12f825b127226dc173836d06e6118422088290b8e1e1c3d980c30442089408481aa80bf090c1fd857f00820cd40e4805f0fae1aec15787f1121205840028113122213240758e7a8fe30abc03286bb131608ec0f080b7050e0a3c14880e701da06ac01c809e8faf090c1fd87cb8afe1f2a02fc24307f615fc02f87cb876a257c484405f8026007c02f81c90082096412d87d7055e1f2c05b80ed01d61b040e382e9054a0dc41478c148f971aec4768e410f9607823ebc34d0082090c1fd857f03920cd408981611dbe25b4484823b1316007c02f82af1cbe2ca405b84e90a22330c6fc87b112691f2e147829114e917862f084f91bf2330a3e3c2af1771178612185db8d8a17842ed83fb09f2163c3d087128f8b0ddc66f47958b162e9a3c9c1c902b11e460d582268f17059c5b74783890601ea1f2c60707c91dde01c807b00491d866e9802d1d561d763488dfe8e971e845d347458522315238ec91b01851c5e34b831710291bbe01688ea8cc308fc15d45978b2e2b3c568887315a5165e2cb887f10ee2c0a2cbcaf910ea2bf21accaff10fe2c120f4c661018504fe2ea85d70725015e292851315ae00ac570403380ae016c0b38541027e00cc48b86230c3a2c3c53d81e9163d00ce09f863b02ce016c019835901da03bc0338596827f059c02b805b006618ec09f86ef06b2284407680ef0e391bbe2a081671d121bbc30e80ed14f51bbe2a081671d12187c311861d104e03bc53d46c1806e31c235ac04309551a2e39089c48d0b20fc392870a8ccb0c145c7465d855a1aec444465b8f5a1ed432e814a8cb3013435987088caf204c457465386723544095438d927e338a1c5c38b0bd60e32328c36d1e4e0df2327c4ef04aa0132324c7f507c1191e30484e7034d06c6352878105fe06c44da86910f621ccc17a88010ea5189635d828f13d6147c3674619906e38ba30bc36d05720dcc27646059052171c1a08dee8bff160c1a08e9a8bbf171c5eb45d38a4216922a8c1c900820a840fa80eb00c2045c19c85510171173603382b90a02037a2e2cdf90541170672788268b7b393c06f45bb822a3a822dbc03f095516d637684d110421a5a2d7c549126115ee1e883bf0d7d158e17f830b061238e229fccf302a6360a098c829105630f2061c13101851296031802d02261292297c5fb09cd13b60e788c2899b1c6414884c90d221fe436b434591aa1bcc0b787c706650a7e1828e1484a31fe43488758842f133427686c5189104a60948480840b136403d41318262233a0cfc117067e05820a2c885136904c6297802d00c208143988131028a37e42fc85bd0b5e15c42b487af0af61d1c1a2830b042e3a14128843109d2187c27c8a15053e17b4096819f1435085e319853f16d6196409680eb1736085c57b42518b5e17e40988df904a205121a2c131040a1cc42978061005a15c40a287af0af616bc2de85f91bf216d41a282519d0a0944218861f0cc90d161a282050b7a16bc09881450ae21ebc398852f00c200b42bd85b5008237e408986330a7e2dac32c814d094a03ac22d88ed01710d1610285bd0b5e04c40a285710f5e1cc42978061005a15ec2da886704a233441758d0284a3010409882050a5e37e42d7865908b603ac324873100c200b42b881450f5e15ec3a385690b7a17e40898e85068a0fec27c84c70032006c2f685630902062447182508b6b297450a8a3902a60bac522457b867e0c2445c8e0f1e6619c43c1456390560abc42b8a6b1d7914be10287310262158c4d4852f028a15c424f87af1b6d158e2978039040a1a0c0a289971bf2123c2b889e3093e131c3fc8719178d14be2dd82a08987060c0f1443189de1262102c633040a018401684c311c6247429785630cb203ac04184c90861158e0e0816301d2158a2bac4c91c6914be10282910861130e102802d00c2044c0988041028a18cc24086710cf6)))) (q (q (ReplayFast.packedGroup 6 0xb341e381ed0ab2098e1578e8c80ef0b3c157825b00e60f1c16682d100ee24c40f684830ab107b638c8ad11a9614546ac407789ee13ec264871903da3512039c3c7058a0b34168825b00e601dc14a87fd024e32546b182af0e3213da093c7e308f101de16282cd05a20b3c12d8263055614041578c91155e1c6429c83da80e7096c35d83c7058a0b3416882cf050e20a41ac806503c20abc4958e41192228a46468aaf128e1c6405880ad08262ed41b8829501d208345c18b3500ee01cc64584810a92049c0264359858a0b3c1ac80670b790d661e382c5059a0b4412d83f309921c641ac8d4487b7322c3648077192a0f6c5c143f384aa24c21ecc8d305ea1afa1e3c2c505a20a1c12d844b052a1aec03183d9055e0fb41f9828312561f7c1e380c30a0224c42ff870d0d8a178412a46698ada17b22f0c4c90a5e1c643a58cf2878f112c1ec83ed089a0b3416882cf078e0f6c11343c78bc20f1c11345e18bc234a443a8d2c8bc321dc43f8d2e8bb718bc31580e087eb112c22687e307b6215c317822287b3112c22682cd059e0fd43f183db07b2178442b43d988960fd41e4866910f621fc16283d9196631fc3cb83eb18e50f66428844b07ea0f641e487e30cd221ec12d82c5018617f440e87390d520ddc35f82f70036176c02546a98eca320a1fac66910f621d443f844b089a0b14137826b196a32fc06187db0fb2212c3cb8c7507ea0fac5e18c85041a060c1c983c10dc22432334c25b08961aec143829500c60a047378991058a0b441678ab50cd20a1c3fa83db0da601dc5c2466984b60b441628cbb0ff215c46ff81651671199e14881aa87df113461d8c6907de21dc5d8820d18c117863178621044516d63f183e28a47019c04444ff889a112c0d541f998fe3204556887303f232141ea8b8089d7030c33485cf0ccd0d66061826d173e13fc388425b84b60acc39186bd0a021c321a4c3491a8a142c2808d4a869314a42918517052f34cc0158d3e84b71c8c35e829708960dc41ac825b05920b1c1628053051a0d2446885731a2e148c68c43e5805634e21a4c37108961af441e8ac50dd633c42b9826d9732030a12dc359052e112c157826f04da09ac12d83490d520b3c16680eb155d0d261ac8297055e1c8c1a483e5051a03ac54843e586e20abc2758c81155a14ac291851707ca31ec3f98c7c89d71af4468857286930d6414b837108960abc39182d3182e31e41468cf10692175c2f04359852e112c157835905a6040c16482cf051a305a1acc29708960d6416382c509d6137414681b689d71af43918371089613443768573186e0a34052860b0b6a1f8c27784ea8ae713443f4838f0bae16d21acc29706e2112c15780650e461af4137826d04d6096c1ac82d9155e31e414386a9071609f473789410ae6322c03b83b90fea1fec15f45738e463244137826b0dce1b9464a815b10e621bc6478c930fb2030a1acc29706e20abc39186bd08ee0b341ac828d152230541a485eb0bae060c0be85b5175602c460d8539043d0d6635e84dd014a08643fb42978e460a5c35683590ae61374081879109a115ce1ac86ad0d7a0a5c39182af0e1a15cc26886ed1036123431585e10f230b641ea80a48bc303fc169863f089a1e422b9c6bd0e460abc14b856106b21c342f086ad09ca15cc07380ff05a6200c31f844d192e21443c8c1e9191d15ce16c846d038a18fc0768a85156615cc38e43598bc21ab435e82970e46158415782c9102a0d6407688d11db9178635686bd0e4620a438589df05920b1c2f086eb0fe203b43c847f189ba1fc22f0c0c30c3e178433384ee8d5b1af414b87230ac20abc35682c9058e20bc07583591052277c37580c30c3e197c5cc881b09a11bae375886910d62b3a375caf910da2b421acc2c705921c8c35e826f04d620f4375859706b21c1c4278af915de27dc43e850716022b9c3e9878f1069213e137826b10f621fc4fa8afb15da1f4c3c785090d1a1b8c57246eb859209bc13580c30f6a1f6c3758b010e0e2e7c578850915d120f656a8ad10e0e2b342898509159e2b2c41dcb9f018520e63a1868c906b1b8c346482f8d7a1c8c14b8814904f12d461f481589ae0802356c6bd0e461ab4409c4ef0e191ab635e82970e461584157826f04d603ac38688030e1618ac40986ad0f1e1f6c06188151456209240ac6bd0e4618fc236881510fe28b4412c5470d192056648852500563222409c7b501862014169846d0c7e2aca402c805191e21e4648480590fa21ec65846ad956e32e41698c9310fe21d46598cbf0d5a030a401c26f04d620ac3e987af156e32e466082d30c56324c42b88750fc632fa3ffc10508da0b623fbc7f10e191fce48380c28ac31a5c2b047f1805615723ebcbdb17ee21fc5fc43598fae0b2416382cb06b22b523ebccb715760b5c1698cbd10fe325a375c26f04d61f6c3da8b0905923302324c4d1079602922f0c0c31dba2e6426e45738c5e18b438843e586e20d3c1a48069030605f404d80db055e2acc28b8529194e00ac64c434f9592145c2948d230056346a1a4c6bd071e1fa43f6848d0dd50c460208e4484bf1b0c3854245957a18b43178712833f194417e405f80be012412240a7803200440518209014d04760e482af177502ae2b9819e8123197c061405f80be0d241a78737022e090c1fd857f0bc2) (ReplayFast.packedGroup 6 0xa44159807309921c6401186bb004e03bc0818e6f13222cf4369846d024e0b442808710824f1324029887710c2319c62c80710185040e03186bb1d260a0c140846d07da101402982d11ac9009e013825b015a0a4415980730046040c0938711091a13ec0158768804f018c12d86bb052201cc26480270106237c4748e6f13360a0c26682fa824f0b5416882d700a60fe4555410380c6096c35d829100e6132438c82811ba639bc016899119d902b612d807309921c6407586bb055e0a443b040778d760abc73d407389de1cb4011825b0e220b1c162807308960a3c0db407380ee1cb40118711058a0b1c12d8073024e06da039c0230e5a01dc039844d04b61c4416381030159049e14884d8815b152435d8711055a131c26c829105da089a039c02300e61cb4388806504b61aec16282c7055a01dc263804d09b20a4401681b703c2374c226844b125624bc73782ed1d7e264404380ad0da221d436a40ad824e0db479681b70cde19c4348818507ce1fd4369886b18b6309c0568128830b0bfc1978316824f06dc1f183dd0fea1b54369869110d621ec3b38c6a820b0bfc68f831682071cb4164853d0e2101de011807304b601dc16982cf020604142268291078d03ee12d87fd08961aec157828f06e2078473789410772062c23b82cd058a31e45a48c9480ef13bc03b40f7852a029203bc72d07b501ce39682b309ee1c42011c0f70bf20614093802300ee01cc12d80fb0e3213243a282d70522313c54e851518a503ee0fc82af01f503de0c2812700460ab403b807304b60abc14881b501ee03842ed81fb0992313c54e85150122314a0fdc72d03f2084c16c41f98e5a15620dac25b024e0a4401182af030a01dc039844d069206d431f872d01f615620dacc53188a132416982d50ab106161318022824f008c156807700e6096c157806701e6038406f85db0022026c05184ff02ee18240ee81ab0432082c3fe82f31895008e03b807304b606d401181fb024e0d6407f809b03f21c6441d8413051e11b40c282d904461bd4317885708860f8c1f3818308f20e4c3fc831688f332ac55c85151969110e303881d0e720f94515844287cb18e425541f989b607e43fe828f07c90d6612d807300ee06d401181fb024e11e40fc87fd05260d64610447984b601cc03b81b5004607ec093871910760a44209cc1b183e307416b85151521049e23b81270e32132420941278e5a04142ac81f9024e1ff41498c2088ef03fc05244139832328414882d7014907ee01181b500e6096c35d821903f6131c30482ed0ffa0f9661082f38fc6208a176c18b03562404031802d1ba10866147866683f7008c0da807700e6306c60c81fb182e0b4c16a82191522142c2ac41fb84b6112c27f84c903f31cb43ff4023836a01dc039825b05920b2c15986bb00ca07e422581fb0046062c27f8901052200b4140892f1d7e01fc0438a2107c9008e0fd81f908960acc032825b0d761c0c16582c7059201dc039845505220a044978e6f11e626440c28023062228841ed41858fda16d2011c4c700461aec209818507260bcc176868d07ce1a3c7044413898e0f8c1ee87f50c0e1b5440e868f092d07ee0fc844b04b61aec15982c7059201cc0fd8959165207841b6829109fe02941f187e31ba907ee0fc81b504b607ec14884ff05920b1c03980a509b220ec11343ef9882215a0fdc1f905660b2c16382c9036a07ec4978ebf0896019403b821d031613fc480802d00fe021c07583e5898e0f6e12a855685570f2c10e41fb83f2112c16582c7036a01cc31781fb10ae1fb43f183e3041a0fbc43f887518c907ee31781bf1c82251c0fc844b0566096c38182cb058e01dc039884b03f60ddc19c8d3a83f7078c2eb818302ee0f8c1ee881d062d07e6159806504b61aec16382c900e620a40fc8bbd15320a040588e41175a251c31781e3082610540bf83770682235475a41f985960b1c16481b500ee01cc12d828f052206ac052809b03f2089c2a4849c83f320ec0f641b580ee01cc12d844d03f20b2416382cb05660aac1e3828f036a13ac0f641b5838a113403981b5069207645ee8a8703f62c6a1e3c1c503b22eb2155c29101d22a620fcc44d00e6096c0fc8c17072a1cb416c829105550e5631f84eb191d07e603b807304b60b4c0fc83950b9e175c1488a9101d20774070439583f2096c16a826f05a601dc03983490ab612d431e8291183907e612d82d504de11dc169807700e606d41a4855b096a096c16a826f05a601dc0398477036a0d2431e8c1d19621b2c3868cb50d0e0efc1ea81f908aa0ddc2bd43498cc6030a0dac4db036a029203bc07304b61bec383807706920b641ca846d04de13ba1cac0770e0e01cc12d87fd051e0dc46108c150fc6208c2eb838e869301dc38386fb00e6096c155829105a6096c60f83950e32113408242ab820603fc137c7190c7e13ac6584077855e1402039c25b059e0b4416683c700e609bc03b8295055e1ff415584f70e322b446b1834906b31f8c5a242ab83da13642ac426f80e60f1c16282cd05a20b3c12d826f04d632446478a27100a1c644398c93192a1f8c15583590ab2181c40e876486b313cc25f88570f1d0aae3b187db103a12d4303855c80ef01cc1e382cd05a20b3c12d82af00ee165c15584f70e32356429383e485570b4403982cf04b6)) (q (ReplayFast.packedGroup 6 0x1ae6b4802b1afd015606184570c42187c0584031811e008c04982af0062112c02a806b08ea097415d8ca70a12327a035cd490a12350a02ac44b055e008c6588d590576097423a4031855e008c0478093017e049c018810b0e3236746c48cb10a160aec056803900f6090404680248063008c0478093017e00c4035801f00320abc09380550e3232c424e82bb07f6009c2568df9047e36e40e587b50e721ca4428858b0fc9015604786bd040100c60188023011e024c05f8dea8063008c0478093017e06ac07680ad021a0254045803100aa028a05fc0eb015a042402ac05500b61272056caf915da1424572409381260dc405f4093815a04a40498719011e042c76e84d1014a113407683d5159d02fe056812901261c64047834f017e042c32440bf80ca0abc35e84e9011e15cc1c5828704fa24bc73788f3128202fc0a082bf1c2a0c2c17f88d30d8105061c587e9071e175c4108dd6815b024c01581410a3605fc6b98707015905fe011886b10c6217469b8d6f1ae20da423d8475041e0efc5f284071a35050609480930e3213a404784fd008207245f784bd03c6076410481811bd504a60498719011e008c075812915ca01662a38058825303ac04987190046023c28d854700b200ac56d40bd804611d41e940598212016402d848e8127008c47887071b7a0aec11f81291a11023e04787f3012602f40a0870711e1050605e8093011e1fcc6de88f1017a023c3f980930252342401186608253102c2008c051a5218b426140bd8126023c3f98023017a20ac0948707057608fc1a08d0e825302f438c8023011e1fcc0498127055e20ac65b862b10ae1fac3f184bf196a1a5c349887510de323c65983690fa5049e11582af057628aa077c22b057502f638c86bd0126023c3f984e909fa00ac0e480410756249c05e80ef0a5217bc4778f2d058207d2077c1c91ae62f9418084c31ae2346c371837719c502f638c804109d20eac493802b0e0e02f43da81f50a8e0ce45ca84be817b1c6401186b5015a14a41578ab302121712056c2af1931024e04784e9012618ac01581c9017a21cc29280ef10ae0abc05640ef839217ac3f181e317d102f631c808f012618ac0e487010e0e008c07780bd10ae17ac3f181e3181e040e3fc8570817b072435a84ab003602f402f84c3055e32041bb88d505fa1f9c1c640ef8c72023c25d80930c561c1c0778857024e130c0f185d7055e320408185c4824f072438380bc81df072431587070bd6078c05ec2af1781024e157808f012600ac292887f0a5621a431f8adf1a7a083c0e48bea815b21fc29588690e3202f2049c6390126097c65e882b10be219465d8cb90e16181c28187be812718e404787f300461c14049882b015a18b401586b5095616242618141009203bc07983390f8903ce1a887c90b8503be46a8ce3068a08dc35f40ad8126219442f886d105618e401181c917be303c60687c908ea0efc5ec84010cc22f4a049c08f0c7e008c27e802b1aee07242938c11160a130c1078d311aca0fac3308d10811f02b407780f30e321af4093884b055e1c3404780930252348c0c1879702fe33ec1ff8bf6830729644e38d4d1b3e21bc6d0860710421b8c1e8868d19c6333c3ce82dd19f505fe52c86bd138e348c3c787970d1a33ec37286e307d636846a487fb06d214b41078aed14420ddc17e41298e3220a4295887f039202f605e823b1296105419c81f48127049c07780ad105203cc38c86bd10a20abc386808f06da072402083ab0986271c5fb80af10e6338c3718bfc811f214442587190d7a20a401185130a2e143c0e4812906da130c50e8a8d17ca271c02d810909a61394049808f015e012c0398024815f0ce408b8735015d04a60e48851004604a45468ac906ee235455e834d057504a6428802300e60fec01384ab0f4204a43da89271bae051e19c8a408253072435e80231a5635bc603805b03c60764107817f1ab60ddc2258ce30d26239a093c0f3015a03bc0e48341024e04a431786270fae2f341b0835704860fea094c1c910ae17ac3f181e317fa21cc5fb41278682072438c86bd0a261c3409488570bd6078c0934129868207243178127934e2f42081c4e701f70ddc0fa40f381de03cc6ce8639015a008c15781c9195203ec5fc40f3815a03bc15780f30c7232c438180230392301431781e30bd6175c2f48183030205fc42b8d2906ee338c46a83b305fa1f9c1a6869f0d2a010c13b40fb8c5e078c2f580fa81e703bc05680f30e1a008c6fc8cc3057503ee42b80f780e612aa079c2af0e0632c42868df9193502b6011871101e602b42bf87090d0e0aec11f8cc301521ca441583411a2103ce38c8ee681df09b441d80b18c3a02b6011871107f601ce02482ba804f0fec24e857f0151008e0138023089a03fc077829509fe026c07b8073088e089c136861d07f5008e01380ef052a02b415780730046096c05882d505960b5c1ca8c97155e06ac41580f7013603cc646851507f6323c30e826c81e71fcc1f28c8e81631c640798c9105922b4407681ab01ee02c43f9822681631c645688d4b03da02c4136862317bd03ce163826f08d903be01380ad00ca0abc12d86bb00e61c6422587fd051e0dc40a381e10d2239bc2bb894113220ee459e8b870322131c07d40ad804e019c07982b30a0216f2013c25b015a) (q (ReplayFast.packedGroup 6 0x1ae3da802f1c9e18e40358ba50a8201cc01580a90117115c6cf4073805e24c2035c7b5005e0e64280805680b3115c6e040578c72367c0478da880ab1c643978d6d0056367201fc7390c7200ac3598a591b3a1abc38c86bc80630a844678061005a22e408a83ba805f00bc011803f03ce0154020805909d20eac018872f02b6015c4934031805e016401f86fb00aa008c0f3826104e61ac437b8ce306720d4401885890f5100c602a804100b213a41d5803f0fe600bc01186391a161ed437b803080b30164011805500d61a1c39888d50e26077c053406b804600bc01f81e700d6126470e86b30e5e1af2035c065055e008c0178055007e079c2bf85890b1a18e413681270d1a1af437c872f194e1acc0268c9902260594288821480b3008c01780550082072401f81e710521bd46718339055e0ddc20b80af12921ce41778e1d0afe274a02ac2af005e00fc0e4805510761bf437d806b177e2eec31c850d1bf22eda02ac34100820724157882b005e008c01f81e700b20154274802b09fa1bdc37f83ab193a32dc5e28c770d1a149c31f81e309860d4c55d85eb0bae05dc643820705d6083c1b883e1103a1b7202cc1c91056030c13680930b0618746014055855e20ac017802300aa1c4c6568cb70d7a143439786b3193901561a0882b007e00bc01182bb134e09841208d0f0e5e009c36e8d1310e2345201fc02f00aa00fc01580730dfa0164061808b10560d044d38d0f0a0e33f2045c059004603dc0394059804601cc017805500b200fc015808b014f03bc35e82bb048211ac0fa83770ca5024e311865f0bae078a045c02f007e01cc37e82ad0056015441587b3039201042ff83410b0626dc4dc80a9047617246d48e050a1602da039c023005e015402c803f0d7a00ac389808b0c7201cc04781270126215c313862f0392160c5ff40938fd62092047c6210cbe175442b40738116008c017803f00aa016435e802b0e26214422b863900461af43898127124e01cc3da88510d7a130c1578cb318fe153c3c783770489022e6fc803e80e70abc0e4811d0a0e2efa035c62f07dd00fe011802f00aa0164045803f09d201041d5808b005e0154011805900d600fc04783fb0d7a1a342b284fd0b1e01040e4857f00e6233a047c0111bc1022e0358023005e015402c808f093237c40ad857f0115023e0358023005e015402c84e9091e004401e84ab02ca1542046c5a509e20562035c023005e015402c8546807f127424c804d007e15fc0e4807280b313243978039095a1aac2474055805e008c02a80590e5e1acc35588c1091d016602a806b093a1264026803f0afe0724039805881170ce439a8ee480e7044c415834102c224143bd8781137616ec3c387af1bad01ae01780550d7a0164035808b18c6081c34687af0e8e01cc4158d951afe1bf442b8ca30c5e02d45f9408b80d6016441586bd0676022c0e4835319ee28f45e5868d0c5e1cec42b408b8f5e022a035c0590d2e1ebc035808b867601cc1a98cf480e70e642df406b8d2e1ebc01786831056015438f806b004e1f4c00d836306ce0be2035cd950dfa0abc65140598a8e008c02a86bd00b220a4389815b00d603bc346406b8672015439c806b09560fec01387b50f3e33d2035c02300aa1af402c882900e61c4a02cc1c9004600bc02a86bd00b21c4c52b82ad006201ac045815a80d7008c01780550d7a01640e48bf50e261c7c341869b00d6188c3148d8d094208cc31c804900861f2413b406b83922fd42618d2105760ddc11f8abc80b3072438f80230dfa214403586830d361a5c02c87a10942010c157833301170ddc05740598392016419c8abd0f8d01ae35e815b067201ac70e868d0f4228f2035c79d00b30abc637405580aa00bc37d805910561ebc6ca86b10fa60d8c1a08cf680b300bc37f86f70df60154274802300b2017c39782730d561ac4671833906a233d43d487b50b1101660fa80578e6a1eaa02ac4e9005e008c37d86f70dfe0154415803100820eaa02ac2af194900c639c89270d1a1aac397402f811e0154018863f0c72015c035802f00b2022c28c85271afa2b9c27e81c917e2083c0f183af1a8a17ac3df886d10ae364a045c06b011e016402b8d671d761af447f82bf02820dc468e4059811e015c02c8055006201ac6b3852715ce18e431f81c917e2083c1d78d4516be16cc43683fb0a7e364c024879706c60d5a02cc055006214640358057011e01646ba87f90acd016630180550062148402b806b0a322b74047802301160164150408b80d6015c02a808f103a17742f581e30392129a035c05700aa00c431c808f00d600ac046808b014e024c28386030b6216fc40e8da30f5e23ea049c08f00aa00c402b802b0c7218fc04940a780aa00c431c8570812735f428a8ae703922fc410785bf075d023631c8102811736942838d9080d7015c02a80310c7e023c011806b005635f4157851519422b9c0e48bf1041e022c1d7406b8056015401885070a42015c577802300b6042402b8055006218e431f808f00d6042c0e48bf9041e029c6a685b907f501ae02b8055006218fc2258d4b041e07245fc4057811e0154018851f10fe14942898297011e0154018851f0a4a14ac31f8057041e01ac0e48be280d7023c02a80310a3e21e429285130e3201ac35e802300561c34045c073004d) (ReplayFast.packedGroup 6 0x45c0078837005d01ce0df8d0680e31ce43df8b8a80d712cc47f4055822a1bba007c00f0e6a015440b86bd0042135c259821a801f00bc01083f30e6a37fc1bb867d005a0454007405586de00bc0108063051a01544a08e6f1d26233202ac02f051a0dbc14f844b1bfe0a3402a89411cde3ccc33a86791cc101a6362868c80ab0654759402f805e03bc498402f81ee01a41bb808f00420154017895912560bbc0394069804201a41b6806b03323be2034c021040a015446a806900421afc17e83350126008407b80690226023c02a802f104e0594082827b0a6101ae02a88d500d200bc010808b050e136403d809300e20104157806512b224ac4978e41048e23cc4a3810d05f20bf417f8317077a0f0c68f806b1a0e0292007c04100ca003c4ac408b80aa235403480f7005e008426c807b01260abc4ac892b1c820bbc4a3810f088e113427f80710202040c19a81130a620594045410f91aa043417c82fd02060ef41e28c4a821b0cd40e4840e82070be41e082fc812700e426c88d501ea019c4988b0b01420e4425b81ad061d01a607b808f00aa00bc010844b0ffa0dc41478103021a01a405f80f5012501a614783711cde25041db83b90316064426c807b02e63944034838e821b0a3c35d86c310961c4c156827f1cde25041db830b135d040e147837106060edc4a08f33141d03de047804d01df008412a40dd8e5205bc3d6857f0b55033e72d8202817f1aec14781e0817b1aec157806506e239ac4d140b19cde256a056c3390255029e4ac895b06da23541ec408f804213ba044c28f00f101ce08a8041104e07240b2833902ad01c6010844d09fe314202ac02100aa113408084ff0896111c0388073006e166419381c70292030c39b837709c63a042ff407380aa112c03884ff088e01cc3fa808906da0ddc76b408980aa00840178447089a112c27f8071068201cc3fa810101120c5c1f38287011e17fc4db898b12b2024e36c8522811f0404045c0c3044d0226010808a80e70154225807106821134017802100e60224045c737022a0b9c23381a909ee377c4dd85ff096902260108055089a112c27f807100e6022c080821701120e1418b882b011e192c42b8b7919b604b45d4408f80aa0084226810109fe19fa045c055089613fc010844d0202085c0388089088e00bc1e480a5044e008406185af0bfe09d4463408988960c5c39f844d088e20ac01083dd0d7e0f8400d811f0242201c40c85ed09e6192c0af822307ea18a4693407386da0ddc39f83170d7e007c407407180aa20ac01780210f5e1ccc3fc869100e61d441f589a3126601c2039c02f00421fe434887330f5e1d444d18e6f12b20fca038c7870bfe15fc27784b50931015e17f830b0d8101561a0805700aa20ac2ff89bb117e072419e406b818606fc0e28eee80b3030c2e1405780aa20ac01084b5039201042778431068201342bf833d0226380c4a4405580ce008407a882b068213dc2e08089126206fc15684b5082a304c2ff402f9df60086010802f007f2e9c2d88930804300bc01186391262008438c8b59007e13ac3c5403f804600bc498802116b200fc02a80e7005e008414884c90e3224c425186390a6e258c2c889930d76018c4b44055805e008401f82910992008c02a8719126218e402b806b00b22e9c13282350552023c038861d1b1e1ed40dd403f805e242c03380210e3200fc27489310116024c359807301ba026c0d381ab02ca0a3c5994073805e24c404986b31216019c01087190c720744039809f014a00dc1368928812700bc485806700421c6401f84e90c72008c39785c1007201cc04f408b805e242c03380210e3200fc27486390046022c225841d054a1cbc11482651c9e2e9c2e0877708ea18a4270865f1ab1022e017808a811f24a46dc85990f6a1ecc1e680bd103d022e03389310072120c1cf4073841a13fc1058d5880d70a4415380598992043a02bc4c90e3218e413486b3054e31540388c6080ab01544984021805e24c40108055815215fc5d340218c72015c02c8021011e160c6d686271d52163a010c05900aa015c37e86bd0a8e07d4017803f09d218e419c80210d1a1e6c5d34021803a00845c980e501be13ac108405980ae00bc35e86390f6a1ecc34b8927040e21440dd874b028d015e02b87b50f66249c3d987b5005e18e45d281bb0752284202bc6bd007e13a402b8713005e015431c8ba7174a01640358a6101162bec2858d8b0db607d4346833900e5022e53080cf180e151c205868d00e71e7c685406b805e2e9422b40598c72016202bc639005e20ac6e08ba70c3a197c2e8858e80ab1af401f84e90e120154310845680ab015435e803f0c7200bc6dc85091b1601cc02b8627174d015e31c8a6100ae01ac42b40739262298403988d506722e52039c4850d1901ae2ea85e30bce1f8c3f687eb1b7e34ac3fd83770afa334a02bc6bd0d2e249c42b87eb0d19015635e86390f6a1ecc34b892710a2338c1bb805510f621bc22b8a49149a29941c583be80ab18e452f8a4b027e197a01fc03f00d601540178e4f0a02009c02b403f805e00fa035c02f0f6600fe5d28457005e1404017806b0c72008c4988a59094600fa02ac06b005e18e4011882b0a0224c45d284a308ae296401fc03f00aa249a035c02f1c9e18e43da806b105614040138ba50115))))) (q (q (q (ReplayFast.packedGroup 6 0x2632066c3610665028e1a28aa906ce17e401589ef090612242b58a9d099205d4051807b00320fec30e80cd0fc90d9e06188010bf215f42ec848303d22a74264864086c30d1406183610bf215f42ec8483012204a21b0c9ef06c10cce1a280c313de0ccc1b0c697124e248c3d98aa70b0602a2199c5f9068a2aa41998721001e024427587fb0c4626f2199c48305572a945548545153905b619980c280a705b455485fd042e2aac061800f09d602442ee8623069a2084230805310d62a9435887db055637920b6c0c3042e2aac42e8aa50d6221840db83690fb6003c4f789271bfe1ff4230816d14e10d6642d87b306790d3e27580c3001e0d341cc87fb042e1184555886100a50d3619d80c2869317e40484345955215242a68a9d0a8a2a9219ec21715550cee6ff833382ca29c2198c6cf0e2a1c2c2e3871910250cbe2c1890e86531d243a38830863737dc6fa831b000e00b46ff869113050c6e02080610636044c35d875d0da90c6e76286d50cf611fa18cc165022600b409988b312ee16a42d385190a4e398a187c18b032a0df41f041ad822601040d642f381d6018402082f2860301840758165022600b418581951cca083473188b30a3225dc2d342fb81d60c42179c1c906820584484823b1c750bb60df84448427045410988f68497092c15a42d78b1223541228237001e1f0a16ac00f055a0982169c93b174e08e42bf816503090b460c2893a859f22cc4d68756859b12d466c42cb8082063c496841b053d03d616580f481e7003c3e184ab0b120124079822a80b315fc02c42cb8082132a06ec21701b903ce06180f282931a440a442c58082121a160c737089d029e05f80a6815f02bc0cc42bf8c0a085a159c1c106310aa60b18e9e854b0c2c761429f80c2371a14bc041102109fe020866c84f7263c4c642758d762eca0afc80102bd03de25980f684e7197415c426f86ee185a078c0f1033109b60758e1884d30cfc5c5426596520032063c0c70331056e25c815a84c7191406142618d7a1a2a0cdc7d50335097e1818e5084bb00e44f4425b86e625ea128c2290ee1091610b8a4682df085c0b74243842e1e9a120c2170e5108de10b86f2846b085c30742338fe614e2115c2170f51088e10b84b0843314046804217907e003c429421589d6059c5b8421388fe22cc33889ad0569084612a89e4841f36ec7588e64841b16a408d8136841323541a588d305f1081e01582a0840705940b842018226066419c88b91d0e14c20fdc0410f2507e6143810b0d221aec38c86ce83db0c241a585628223044408b8e3e83cf030c3fa87f9108637ca0d7c065035d074618287350d8d072e23089010b3208840738e2c838b045416d41b5807e003c0cc81c50b0606d41f980a9126106d618b880d036907160cc83170377003c40687bb036b1a742314199833207145d3857f001e06ec40681b50672045c3dd87390d3a37fc3b7816505fe0ddc0c283ac838b0664007800d0f9611f20ddc199001e1ce43dd800d03060dbc0da828f071637fc0b28303167e2cb41af8328836b0664007858908f906b60168061090106660068dff022a119c6ff811506761cdc00683771d1624ec2e48931005637e4727854102ca002c0df81c30c310636277849a801b003c40586971bae0ddc0068939022e0ce474582df0e721eec17f876e801b262c007880b0d2e248c6eb82870d7a003c390837713821404615870d031a0ab4006827c831b0cec39b83771d1606a44dd89c11c9e14042a087090e1a20a4156878d0ce609fa0c2c1130b9222ec234815c830720fc394418191ca05fe043851d00fd05ce352875502bf1fd43fd812882b71c9c34a86b682930c2c46440f78d7a03da0a3c08301020a1c0c583dc81d303a42294077899203ac03b414182da18ec2d3413f92ea04a2096c4df0af904ae19a878482531af4390821a824f1cfc38b402380c2008a08ecc631b9504366ff8733119e04163d8875081ef137437640ef8fda0e3a011c28d055e0dc413e400f801e03da010c0410392397c25288ec801f0084011800f1bad00860078021004607d2010c113004203bc4dc85c904aa00ba077c341105600846f784b50219023e25986bd09ae086a03cc6b905220782017c931039201041a0810502c1008e01782910d76018c047802d001e0084011811301de24c415781e10082072403c892b09d20bbc2408cc308620aec24e857f143e006c0b082a706361e8a047c08f0cfa19e4017802d0042044c08e804107e50476017829100c60084240892b03c20fca087c0e70171023e0108255005e023c087810d136e262c6c2410f811e00bc0108d851256091c6dd80b0821b008441587af06821e1c082c57f0861023e089808f020a24c41a087af1056008402081c909de3a146d38786820b0084058c4ef104d023e089802f005a003c0108dbb02ca268c4d58edf126622ec2ff8e6511aa0bfc17b83350a6213bc6ef408b8d061afa007c08b011e1fe4348800f01de041405889a3031a233a058c021020a013427b80b1011d0416047808b001e0c2412889a31e660cc2081c57f02b9024e18f8ddc811f00841f98377004212cc04584ef1dce0abc0e48829015d022e00781170672022c1bb82e712721e044c58947004212cc35e802f09de204c38482ad10521044225806304fa0a1c2b0408b8672) (ReplayFast.packedGroup 6 0x67e0ee81db0d220dd40358185040a278c3418e58830b1a443d887330b060594185814902da268c4d580031cde3ccc0c2820513c626d419a8683033d07760358eb883b70a84035c0410b060594089802d00d6003c1a082010a622424482877b1316186c35289bb03b6221c09b81dd0316063c0ca82ff0e661ec423788c7126e0f820eec02d0082044c44381370316063c0ca82ff101a23620edc3410b06003425281b78cee392a035c061005a01042c18165022601ac0db87330f621a440a9816d02a20bfc0ed833502ba221c482818b0d4a2cea0edc30905fe29dc17b801502421a0c24784d50af906de089817b02a206dc39b817c836f395400d84ef093905f6016858302ca044c19f88d702ba221c17f89090ef6062c0c7888b1376118433b8efd07c21ecc406417b8d3a00b42c18165022606541498133110e23dc47e8335067e39bc472873f0ca2021c17e84c7002a123a0b6c113059e04da0a9c02d0226065409e8eb1026505461be833f0e6e0b82035ccd9002201ac04786030a760fea035c4d719b200b4020858302ca01ac04781950eda1d7c4268886829f00e411a816f029b123c3a1814389c215f208dc5790cd1045677a827682130a341b9827c81df062c0c7842e80db01b447040e1899e0b0a06dc59302360c5206cc115060603161d286748077031401d827681af132440088f91d5903560c3812904c20a1c46882ad00c609f2066c57f066a05ba064c24b117102d613582710211028e1848885066d014e1438a34807f014c5518a71014600fc05a80d51556184c0668989153208941ad842d086a2a5c0648a90819b014c53880a3007e02d406a8aab019a2a9c1b18aa310be21a44368aa9154a2a6435884211506053c55087990fa61d9206ac43908460892066c0b5007e014c55180cd10fa219454c8423155503360298aa314e20d7405a803f0146262454c8225087210b421a8aab152e2a4430980c98fc20af422c89510c2220ca05ac03f14e2028c02989f1152a053454181cf016a032454c8227008a033406a8aa70eea171c55540d5816a29c454a814d1506054c55086290abe163c2d940cd80a62a8c436887d10ee2aac5538aa90866182c3f18a9710420e5c3b38a92819302d45388a95029a2a0c01f80a300a62a8c4c4846508c210a4118820b15562a5c540877510be21a41ce8aa715522a9454986b10fa61d9a05aca7100a62a8c54a8153016a167c2ce8aa7153602a412a40b5919e29c454a8153154205942c44045844e062c2cc81ab005a06b403088e300fd00fe0228a99007e2a541a083f7067900fe0298a7101460114112822702ee062c4f880c906a602d42cc81ab02260594016803f05d20f2c5498e47155201040a881b515421d3c2d98aa6807f2a6454b83f1155618bc0f1803e816b03240228a99016a2a5c1f6839715222a4c11f835f06ad02d6064835300a6028c022822515320ba405a8a928193011454c800f14e2028c029821715560fc454b80c9042e089c2cc83cb02ca378a064c0451532085c55583f1152e0fe4548823f07d22a4c0518053044a02d61d380cc808b003c53880a300a62a8c2378471016a2a0c10f8615029e05345508a9501922a9c2cf8045042e2aac2038a9702fa085c555800f00a62a8c1c787dd0fd220b455489cf0be217dc3214045950607241ab8045047e2a4406d8403081a05ec54b80ef1555032600788930f322aac1ab840d047e2a4205aca710146003c2378471016a032454a815306822a8410b88d50c522aac55e84091522036406a8aa90486200461540d5913a060a064c0a304162a04007846f08e202d40648a9705d22a4c1d880cd95521fa422f40c980a62a8c2f98a710146003c238846f07422aa444e88a1111a2a9c5528aab06ba167c3538613080a190c548897d047e03241ab87b8816b066419c8305152a2a4c1a882590655028e0298aa3014629c40fe81ef03ee2a645418a8101aa05dc0ee84210852033455540a380a62a8c55080a301ae2e9c05a81da81af014c5518a8303e605540e081c315322a5420f850101c1035631480a2819b18a454a80531546059c0fe81f702c62a64540823102ee2a5c0ed80d5009a16e455380cd0eea2dfa06aca97152a035c06a80cd11a62f3c0a18b7a819b0b745498373079d02d60bb8a8103ee29c2051caa100a62a8c051800f016a18bc3168aab10da2a642108425152a1dfc38740b580a62a8c051863f001e2a0c0f98a99016a070427a40b59506014c54f8631084e2a4405a80e08147028c5508aab019a05b45418053154607bc538416d8ee62a9c0298aa30c5a2a7c2c1816d0a262a944528a7103fa2a620b6c62d096a3002066caa100a62a8c0b680cd0f8505b60b681c3150607645d3416d844608ac0298aa3069605b454181f3036e038c20c8373152d05b63168435158103362ca8a70814718bc42481c31505014e02980a311362a9c44f8aa502da193c0618a710b422a6c2418a9d0a1200ac54f405382da193c06180cd154e014c1cc834c819b030c3da833a8147033405181871552030c1a78359154d033604780a382da028c02680cd0a8614e415540cd9552028c6ff87f91002013430f89ef066600f427c85fb0e3a14bc323846f0136027c1f184550ada122c3e887ef147d028e5548345019a028c2418333953a13240528dff02be)) (q (ReplayFast.packedGroup 6 0x12c07487b100d6003c3db893512da24cc15f85011c4901ae074809518c61ec4399804b0b0601ac03380db0d221edc49a896f0d4a393c09e87570ea217343bb837d05fe025c12440db809601ac03380e9012a318c72788d10eed01ae07480950f621ccc025858302ca044c03581270d76054c264837d05721edc1488e9d01b6171c276412780d600b407480950f621ccc025858302ca044c0938137126a083406d896f05fe118430d86a50266062c18782a50fea25d436f87510c7219ac7158501026104de02587b6824f018c016816502260c2c0ca828d1cca08340c088fc81d3049c074804b00ce0664096cc631c9e24c42418776824f03a4006804b036a00b40ca806b06e207c2074c04b0b06059415c80e900ce049c077833f02d9049e025806b0f6e04b409b40ef9dbe002c72785011cfd03a6025812d00d603bc0318291099200b43db82b90a0209b404188e3116e03a2077c04b01de019c0b2813a81df04b440b806b0b06018c0778127062e1eb418c818f08c20c3a077c04b02ca00b409688170d2e01ac2c1833f0e6e050c054817b02e62e9c30e81650d2e205c01680a902f61a1c251806309061bc414380ef010d05ee73a876e82e71cf42c78ba68287012c498412f8b1e0fea096c04b0b0601ac096812f051e1edc0a1816d8aee00e403382b918c6393c280802501ca05d44d78121023e075c2394143832a018c043412f80d6012c0b2812f00ce04ee4688e4f02e104be2c18165032a0a34031812f010f00b40b28113026623f445988e512ee021c2e9807e825f018c01681131c9a05fa096c58302ca0cfc18182d1136902760e78e2e80d70fcc025c58302ca044c020806b00960d040e4853112123b7c4c5823b12da02743d885a90b4e143472f409d82ca080400689af0d7202fc03282af04ca0a0418882871441012e03580410b060594089804b0946027439987b1012a16a44b6896f1dbe24cc352884702ba056419a81bf025e0df4230843b087e20a476788830cd629dc3a8819f0dfa1c0c09087f50ff204b410d412f86160c0409788d102e502762c1806b0096128c0208165022602740a1873f06fa0c5c17b83350275050e035809d0b06012c251804102ca044c19f813b82ba3b7c09bc96d01d3160c0b285a90b4a390c34c8633101a166a04ec06b01d2012c0158583094601040b28113026e02740ba8065051e04ec19a815d12123b7c4c5896d04e619444d786c30b06390c34c85c7131211040e681d3146d04ee074858300d6012c0548041013a01942518165022604ec328892b05de22dc4238159037e26bc2c185a51c8618cc2e381970df2052a09dc0e9009604dc020809d0e7e1e0c17e413780d605940898061099203ac0ca8e6281d3160c035804b015201040b281130d2e01940748817024e0cfc39b815d120a1e044da82e705fe0db4241876f02fa1a1c31a40e98082375c04ec58302ca044c19f8737049e124a025c06b0082160c0b2811300961ccc3d88095013a1a44097837d01d204dc19a815d120a3b7c352896d0eae1d440a082ff0356092209bc37d00820594089813705fe1d5c4d189ab1dbe013c42381590b4e11840df863906f504de17b8bcf0e92050c03d40e980ca1a44089802d099203ac0b68e6305fe062c12480e919ca1d42097c69102ca200409e89a91356265c02786250b4d027602580950f6201ac020858302ca044c032809d06fa0a84016812f066a0574484877b111626ec0db412f80ca02543d8873300820594089802d025e0bfc09b816d1d8a23da097c54705ee2f3c3a48015025a123a04ec301054102562c18165067e0c2416888b880971a740978c630e7e26bc03486c3012a39542bb804a812b0104089858302ca02740ae890913160254097806b0d3a1cfc0328651135e1b0c35c8c6300d2241430d89971d760a3c13a85770506171c2b5804b04be1afc09d876b0eda06441cd83a11312355c6ec88ae8097006c02584fd093904be04a806b0082044c2c18165013a05744848edf123224143c0899711ca3aec39b89b505ce0bfc181836d00ca03a40bd812f030a07040768f06830b1aec23081ab07ba0f8414387f5165620320bdc7370226160c0b2815d120a1e04173836d136a0c0c17f877b1376186c771827b0cee1e243d9880d1c1903a601680eb01d211840a3409d866a0cfc39f8e33012a0cfc04e869d0072123c254806b00ca1cfc19a8ebb0b0605ec1c383890ca228dc4958e6f10aa0bbc4c8884704ea074c27e8989032e19344d7849d0df2006c747876d05f105ee04a833f0d3a02742b5806b00ca00e4247873f066a3aec020858302ca044c17e82f700360bfc3b68f0d058a05ec47e8909027605640df81851cde264413a819f8b8e172a0c2c28f0d7609cc1418197088a0e8431c883b045e36ba0bdc28f1316265c1398275032e0fec0e9858e813b025419f873f066a0104089806102f6054471840958082160c0b28113012a0574482877b0542186c25289bb005a19dc33e87890f5a1ecc09981951d29025619f8dd680d709542c18165022601ac04a800f068214c476f896d03ba1ec42d382af09de247c319806501ea156a04ac06b0082160c0b2811303b6077439987b10d2206141ba837d033e0cd40ae89051dbe1a944b687571b761d442d382ff01c624dc124863307be025404e84ef0aa9) (q (ReplayFast.packedGroup 6 0x25b417f80b280a700d4150404b8e66051201ac02f006a1af401080eb001200ac61287af1bf212bc74286390732012c3ea805312a62bdc6ed8afa80a71af40758ee70e1a10dc49e8ac28097151c3d780090ff6012c631868d0e8e014c26f88211b7e36d430e809080a71fec07585791042086c4a98b0680970a343d7830506e626d449c8f331316268c13389c2806b00bc004804d09d21af401080eb00ca010427c84fd119e00f42a3848f09be160c02385750ada163c1fd80190036007434680350e42177c15680cb01762b644f98af511da3af42928591022e2bcc041832904c60a340c440358f62160c31c8399046636b2017c0091bfd008e26e87b10b4616a4319816702021562010c0090421004e0078417082a0dc42238580801300246fc893100ca00246fc802300961ccc0178021002607241a080410012030c01a82af00a6242411d80c10622144428a8ceb134e3262029c01303920d0400780410012030c0898531112e058401881ab08de15fc3e787cd04420aa422d83fb093218b426180fd01fe0cb402483dd04ee119c1894035893e0c2c40085350392010408981610afe116c04440318392010402c8160805f008c016802100ee004a011c0130392003c02080090186044c01784ef123e24242ad82af0476341a010c2a100260abc007811300620bcc075857f0622151c22d88ed0042390433d802300a60782018c009018613bc092401380ca00246fc805d002600c4035804b0d76020401a86910e66002403a80e301721eb42d9875108b6268c539827e817301ac01880750b8e1a443998009018639f438a86cd1322265476f842b048e225c3bc875080ff0fec786857f0589017602580310ff21fd400480c3006a038c03585c7115e3a3c00980ed02c61aec34887330b66116c1fd8499058a09fc02188ef115627b453f877d0269004e009806b0062012c01c86bb010200d4399800900ba01fc06d815b017103862308295056203fc39282d8817311840d5869100be02e404b87590ea20bfc15287ad052a0a6c13b81e506d5036e018806b0d7601d202fc2b700bd017602180fd00b902e62e380410186268c4d48a73132e1b3438a814b0b660acc11380e708b602e203ac6910e661ebc03a407f8ad211840d5803901861fd43fc807f0b8e123c45785b30932088411384fd039a026473c8eea810300d40258031002601ac2638e8300f6020434180310d221ccc00480db01c2025c1be82fd0d7e0cd417f8535112d038601886910e6601ac3d787190c7e1d444d186a51dbe275442388970efe220206dc7f901c601fa040c00900d600c42b48e830d2a1a7c34180130ade131c03d803500961a44061846101b613a42828f0d0a0e116c12e807f003235c42c3808103120de206dc03508c2004c0d5803100d63a0c34a869f0d06131c03d804b0d221ccc02080090186044c03f8081012e0df417e86bf066a0bfc3ac89a31dbe29cc06d82b302ad036e02082a90566043a04bc30907fa08b2040c46103561ccc3d78751134626a4799899703f20c34052837d05fa03f4533407f81861fd43fc85c71d1e22bc39287cf0b660fec0218049127d00d603580130062012c34887330616200451d880106161a4408984c71d0601ec341869f05b61d644d18e6f0ca203a2018c01300121712009c06b0012030c01680eb0096004c26480178d22018435d8291010623a400a899b0daa1b443fa87f90e2a171c248401591d2266c46f880105260c6a009c0091bf201040358061009603ac00480c300fe004c00a8e85184a127424c87af0032006c02185870b0a03842b785b3002e00c4528850d14c500c6030802d0082044c2528495120a237c4238083010211840c48287031628642f6401781d63734578846112a6353200ac0130082018403580eb009601fc2a38733005a13a46e68461002a237c4d1808301020a1c0c58a35054a1ebc00b86710ead005e020806100d603ac025807f09d23734230802d002a237c04182870102062c15285470d7a129416088ed18c60df405c868d028e06fc1758342802b13a4020806100d603ac025807f0e6600b408989331e6629cc24a8e1b017219dc15681bf0bbe1ebc00a836d066e0df200ac441068620a409540138082018403580eb009601fc2a386bd0012131c2ba813f002200540098017006a1ebc2b4856f07f61274786868d0afe161c2d984f9058a06242f688090e8e1ba419f803112a627e203fc733005a044c1858195051a3b6403f86710cf6237c4718e6f048e0a0415689710bbd01ae025812701b61ccc00480c3086213bc2bf81310d22025c26c806b0aa6211c48f89050ff21ebc66a40978012030c27781310d7612740088149051e091c04b413189ba3172093c0090969049625984d70aa503a635f812505f9036e0258009018610c4277857f093a004400d82cd0d760a4404b82ef0fbe091c0d688470cee036c2e3891f0b66052a06dc6910e661fe43d789d71dfa1a0c4f040978d221ccc495899504e633143fc87af012b0cc434089d680d7030c08081ab04a5012e2b88009822605942c1804b01d21ec40358341012a019c3db893512da3b7c737893301de05740058e4b1bde0ab40048673080e0a1204ac0e90f6201ac1a0804b0b06059404a87b7052224d435d806312da3b7c737800b047a100c14040958b06) (ReplayFast.packedGroup 6 0x24e4799898b1346099c08482ad03a2098200acdff002700140168013002a00a2010c0211cc900a60028029149e09142c6800518c61ce434e89af00d200be3618a368053004c2b8816500aa23dc73786bb0ce900560f68691100200541a5800511aa0b5c1208e650f5a0086758875a8027001400981ed03ea00560028063005a044c1b98735066e036449c893b0cf6222c45d8e650b6d004e0028365000a37b414684ab124e059411482a313fd002610b8005800a24c46fc80050a02393c004801500422e240cc837706821cdc08b82e71272262c0098f33128200a43278027131a24ec027835300ce00dc5d3857f1262128c3d88a4319c22484012890b00960f0422a402980ce0a3c39588010db20edc0bc80de802b00144988ba70b6201740028015005200840da8ba70afe24c4251834100121ec401e81c70386059c49084f1001500560108013001201746ff869101ad00160048015000a008453a80130e6e077a00ac009002a233a014c02101e2004a00ac01300ba13240758061000a00840e480090b0600bc00a8029038e041c0ec863b15162a24546819d0a5d00a6004803c802b1ccc2c18341076a02b4484877b047626ec18884051bdd001601081c90082004c02e800501da0194157874d017d0016004807511a60014009802f10021a44399802100ae02f43ac4005802600bc400805d0042072402083410012018414980eb099200540418005119e004c2c1816112121dec4cb89bb1bee36c2010c0090042393c15c89310a022e9c251857f00521f5402e804900ce027401785b102ce18ec3d880ef1c0d012601082b90a02004c02e8dfd00521aec00487d5174e15fc49884a3052213240318df9005e1a443d8806b0da225cc4db8991124237bc73781cf08c2034a014c0210a020ae4727801300120a3c02e8dfd005e1a44400802900ce0f5c35d807c8053004c01788010d221ccc01082b90a0201746fe828f1262132436b8995048e04146fc4021801201240108a7500a6004c0248021051e00bc40080650d760024469869100ba160c3d8802900ee0134251892112da25cc539899700d609fc28486ce80ef0174024802f00120084469802901da1ec4009828f1002019435d86910e6600dc02084e9005609fc0d788ed055a264c04a40298f62160c009828f10021aec348873300121b0402b81b10ea625bc4d4899713d61b3c312851b0b4500860048021009a37e40048021009a128c03a806500920cfc017801300ba017c02085830f6202a425784ad005229e4278892080531ec4004833f08c200a4025831f06460d5413b82951869012e3c186c08043002446784fd09d201240328013005e1a4402e85830f62008402580090d8215b400d812e8053160c004898d067e045c009828705160a241868939127606a42e489bb02ba36c40b4816b0cee1a8c35082570052222a03ac33f022e00bc33280128043070407680208093004c1488049005601742648df91d0a12bc054802f0f62120c0758ae9122a315a035c98b132e09cc6fe86d080bb002432740498092014e00488ce8093004c01786910012013427784c909f20a4401e87690d0601245128801021a268c4d48997063501260098291001201342778583005e03ac02f84e900c2010408b833f03d600840df86bb0cca06bc230815112020ab421d821d016a0d5201ac6910ff218e41d186d6804301040554013806a003c39086bd001200840098b890a020ddc384870d10520ab40578023837e070c0ff40138042014c3398035001e1c8435e800d0e660d0400482af0392017401587090e1a20a442289a700920fec011802700d6030c009894912963cb44c58e1309820dc453a406b806a072400683410f62163c5ea85e503c5008e00480350682008400787210d7a0174015870d0e1221144d3804907f615fc41484a3001a12d46f78e970045017601a81c900420abc020800900a619cc0068733001e013427487ab1cba12f44768e4109820db41b883d90d0628d2010c053006a003c39086bd00ba24c42808ba709461c2438680210afe20a415685b100c619cc01a800d0e660d0400487b11bde26dc4dc89b11316013c3c082851242384c01e8371038d017603180530ce600d400787210d7a00343998009055e01740268709004203ac18888ef0fbe0afc6fc405d855e010400784e909de1eac70d80eb11a623b40d78e41050e0a3426082f5146a0db40454053806a003c39086bd001a1ccc1a0800900a601740158709105201ac5c48ba71c2615fc70b406b806a003c39086bd00ba00ac38682ad0e122114414802100a600343998341001207244d3806b018601241fd80270afe308c0094049839200dc00c804905760a6416482c7013e26340d381a108922f22035c035001a0d042c187b10152388c681405d8542014e01a800f0e421af400687330682008402989310a022e9c384857f105221143c689b10f0237e4709858f0a8e0472029c063006a00341a08009055e03ac0d98310806b00d402986bd057200ac5d387130b62157c1174053926200d601a805300b300ac6124035805e00d4010805300120164467404b85fe012a02cc4a30f5e18e41cc8059042a002446985830f5e1ccc3608a7505fe1fec3aa83211c85016631c85830f5e045c02c829709e20cba02cc5830012234403d8e430d82)))) (q (q (ReplayFast.packedGroup 6 0x1e40fa402f80c20abc17d4027800a00c2010c0050002008400688d502ca044c71f834b149e0df412281ed0036007c09082410afe16343d68027120a3b7c30d896d1cca169c0168171040a3bac31c82f0804f00040048041052e05642308986804300340008005062e06ec00080051c7900360028021004e003434881650402010403280430092128c015802f0f5a02a415a80c90afe05544d189ab066a1c3c539804f055a03042d68515016d00be002800902ca00340138021008208043488065008601240158175095a00bc343874313be2b04384872f00a618ec07681a5128a29f2029c0010012038c0d580530caa195a029c0050002002407187430e82014c3cf805506fe073421f4053800a000407183fb0456006400d84350312088432685ec8093001439a81650226012401787ad01460ad4064836d134626ac19a8edf009e053c2bf85a70282056431c81bf033d012600280390d060532021c009000200e4089825509b2278c27784311852127476a853b055a006407a8ed0805f0014089824100920cd442040218002001400480270e6a0c2400681650402044c0208061005a399401088d7041e23dc3d6833501c63b7c799822b066e15fc1b6898702b1009e002802f0aee059410080650e7200340898ef900be009c48489051dbe08ec4cb878112da014c31d827f0086128c34c80570afe08da021c005001213a4076807f08b6010c2c681bd03d229f2029c00500023be434e803900b21ce402984a3095e12b402b8241046e0d1c2bf82770b4a18e40704057800a1eb43dd86390b59014e0028001001206ac2308ef90d761ce475d805300ae09a417f876d05be0b8c1b6866f07c60a1c36887150e3222b2013c00502ca0804006802f1df2017c34e803900b2019439c81130082012401387bd0f820ac413b8043095e01fc029405980020c92029c001035611843b5876507c2240c029405780023be475d818506fe014e1c08052804f00140178ef90e7200340b282010226010402487bb0f7a1c6431c802709d603b414e860d16dd009e002800100121ce402487bb1df200e423081ab00520dfc1c080530056009c388801916a62d62029c57700721a74247856b09523bac02a8db2805f003435d802d02ca08041488053055a0b2c01780eb1ce100be00280010d3a1ce412a84ef086212742c68019003600740c48069005e1a32029c001001a1aec016816504020a4403281130082014c07584c91cc6020c0c788df08c23b7c73789850051014e002800100121a740b2825509de10c424e8cc50e222b042c680110032006c02986c30d8a123c51b854b06fe0624220818f0c7a05dc5884053800200b40b28113088e11840c781c10c7a033a014c009087a110419a81bf02ad0036000816504020104032800d06121cd42a386bd002a008401688d10542042c2518a3501ee1bc431c87f50b5a0c843aa40218612084c732401580021eb43da8e94801b000435e800d11a218d2006c001000a249c40b808f1bda15040148b411d4a1ce40b2820100ca044c020802d07f6162c2c6800d12122764445400d800a00042fa804100920a5c05481890c010006006802100a637fc348801500022e2406b864e8043014c0108057002a019c096405780020dc40068195005a07c2010c3f3002b003400a802100020724020800d00ae37fc14782af017e019404488010d221314497851711e638ea029c00d0002031c029819880af001400680010226059410088d500ae001400080318a6203340fd4021800a0004007805d0f8612d402c88d503060cd401089090062044c467402180020084006405d8082019400081c9055e003405f892f11e602dc073892b05de0224274800f0c9e09540898ed5052e03e2006c009000a0004007800d1c4a07d427487350f56140202cc0050002003c3e18117018e0ce449d85c9006100560028571002a0b5a02bc9090043262c05f401580020ce406840138e6a025a000c0050002096c00a828f002600841a58b7f041224343d682ff10021a4435d8b8900ca015c1414021802a045c16d802080af349449540539e66268c7804021800237fa001c167060d0006002801500a607b4348880100ae2dfc14787ad00ba0084000800300b101760028057188501660028009048a15fc5bf87ad06961a440f6811302ca1d6c4d18edf1cde0564139865105d9015e00a81c500a7001439c869d0aee014c6318a4f135e091403486c300ab00142c5858d0bd9014e00a828f002600e41b980530ae2001439c800502ca0ae40338501174a393c1f985cd02e2027401380e50c76026438e8241085a30e2029c00506061ce434e811317422e3c4958e6f066a01c41348f2d116e26440b7824302ca38dc3d284c7091e128c7514049800a090411b83350205005600a80130b89005600281f50026234400a8013060a0dcc08b873505ca3ccc4d182a102be01643da8754802b37fc0028ded1d4a004c00a4029800a3a9a00ac8d10405004e0028009002600544bc8209069623544698063051a0bfc18e80290d22200432886bb049a24ac73782471282264453686cf03261c54467865b0eb500a60028015002625e41c488d5149e0d2c12282410afe16342c5803d042202a43004015802a0c1439a8029022e1aec0624029800a005439a8305022e018c146837305ca) (ReplayFast.packedGroup 5 0x131c13c80a500e610fa00dc001000a00540038011001a302c0328111006e010400d88ef05de091c27e802b0042007c0b3863b00060a5c19a857f046a15e424781e9008e284c240401f800213f4003800d0e3615e400f4021801a373c6ff401b800213a40088065001a001c010827f0c3e1c6c00d8655003f0014000800d09f215b466e401b8022187c1a44015800a001c35e8365002a2b0415b88d10012000435e800d0cb20134003810b131a00440528637034a016c00f80930d8100561038007800a001c0308011001a005415780a71ca60bea00ac001000a001c007806100220b544ba82fb11da390407d80d4800f001c00688ce800f00040028011002a009c00d80e318560a4425780071bfa0ab4139893d1ca600ba003c00500120004013801b18561aec008829109920444009869100d6242400a80eb094612bc071806100821b444c889991cde23d475f8273130a14dc04280830e2200a431981f7000e254c022401b802a128c006801101d618e400d84c905221aec38c853708a233b200dc005001200040088639004e0054251800d0d7a0d947738ac10cb20ab415b803d1bfe151c3da84af12a6024c01d845d005e23bc45b85a30b5a15040b3801b133d00be000801101d601840068041053e02dc4808e0a804f00ac00ac01101d6003402684e9002a1324148803d1bfe1a44013802f091e12ec3b4402f8012001400082910082004407586bb035e0ab42648061001a1a0434f848d0d0a1c5415386d1007e26444cc810714e623d46fd81ca804f1c6401a401580020014006804d09d20044075806100821af400a89750e4226cc70d88ed0b2200f40c38129008e15d44e5401580260054006804d09d2004407580610c7200f42a38575091e08cc0108a7312c214cc0028001001213a4119802111de091c0088639001a302c39a81110082011c240867114d221743a8402180020044006804104fe072a00ec73503bd005e72980a6802700346ff40118c9e0036002800d05ae00740008005001a12ac00c802100ca37e400b82a10ae2079c348858908b6004416b87350612004c3ac8719134626a4539899704fe04e200bc005001a0b5c00b801d9bf203ca00bc001000a00b400684ab003a006c00c80110b1215c4061802101d637e461f857508b637340c484fd002e17d42a386bd10721802010c005016200360028001001a23540b28113008200840e4802712123b7c4c5823b12da00bc157803103ea1aec0328e5f03c202dc2888515050e039c07685a50356026c2a040318012003c12a89e30d020632017c009000a044c0b2800d11aa008401389090476262c007802f031a)) (q (ReplayFast.packedGroup 4 0x1e54727802b0afe004405482b916fe039456081d50d12048c4df401180060fca003c00500060024016800712622e9c251802b0afe0fcc26480a905720a445bf80631bfa09b404188df11d239bc4b58d790a6e18ec137400d8006000408c81a303aa01b2003c0050432000e00182af0022001c076800d00ca0c42006c005002a003400b8002800f000400a8003002600340038037003a071a00ac0010006003c003810b12ea061a001c00d119e0004002800902220044006801b009a128c01081670c7603b400c84c7002a23bc53982ef116e25840018537066a1c5406e86870e1100560008009000a0034003801b009a006424282510022008401980ed0382007c00a805f00ca010405b82ad095a2b0438886870e4a045200cc0090002001400680110036013401081a50c7607040b384a30222001c4c680370082028400c854101190086000800d003e004400a801b000e013402f80e10096000425684af0125007e0028001001a006c02680151816001c010804b003e0bfc19388ef0f6a1fe439a86911299008600480110c720034026816701da06942758a7c803f00140008009002a004438c800d0036013400386bb00ca302c088898d0082118402582ff064e1ed43fc87350d221d4c4d189a91e66265c17282e30d9a1b3c0fc836d066a) (q (ReplayFast.packedGroup 3 0x393c01e800711aa0bc41ec8b7b070601bc08d4007801a00240038001000614047128ba70afe24c4008819b01e2003c49d85c90026002c0b384831465004e00380030045003e00381b9001d00460028001001a000c0b28795174a393c0088c6305e2004c033803902e2009408f8eea8027000c000800d00122e9c2bf83f30a0238943db80630522021c0c7846f000a000c0078009001a2e9c2bf893107e602a43ca857d0c0617e44574011800e003c001800506720c2416988b8801f001c0008003036900360078007800a000c11c8003000a001c00689310f2a2e9401582b900a22b02003c0050006001c0338931174e) (ReplayFast.packedGroup 0 0x8005000608e2000c005001a000c0008011174a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529665 : (runProg 6 (evenMask 217) (s529665,get4 s529665 0) p529665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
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
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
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
  intro h11 h21 h34 h35 h55 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u99 := (R Z5883 u35 35)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have good : Claims4 f s529665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3176,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z4066 u76 76),Z799,Z799⟩,⟨Z1566,Z5300,Z1566,Z1566⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z269,Z3285,Z269,Z269⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4752,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2507 113)⟩,⟨⟨Z394,Z3420,Z394,Z394⟩,⟨Z1292,Z4898,Z1292,Z1292⟩,⟨(R u119 (R u99 Z2022 99) 119),Z5639,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,(R u119 Z2827 119)⟩,⟨⟨(R u109 Z659 109),Z3763,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5090,Z1477,Z1477⟩,⟨(R u11 Z2196 11),Z5802,(R u11 Z2196 11),(R u11 Z2196 11)⟩,Z3019⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3207,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z826 u76 76),Z4270,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1585,Z5325,Z1585,Z1585⟩,(R u109 Z2411 109)⟩,⟨⟨Z295,Z3305,Z295,Z295⟩,⟨Z1122,Z4793,Z1122,Z1122⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5477,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u65 Z452 65),Z3508,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,(R Z4932 u76 76),Z1327,Z1327⟩,⟨Z2045,Z5679,Z2045,Z2045⟩,(R u119 Z2868 119)⟩,⟨⟨Z702,Z3830,Z702,Z702⟩,⟨Z1510,Z5185,Z1510,Z1510⟩,⟨Z2262,Z5830,Z2262,Z2262⟩,Z3044⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3243,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u84 Z968 84),Z4450,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1603,Z5365,Z1603,Z1603⟩,Z2457⟩,⟨⟨Z326,Z3322,Z326,Z326⟩,⟨(R u20 Z1199 20),Z4833,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u109 Z1912 109),Z5507,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u106 Z495 106),Z3598,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u11 Z1360 11),(R Z4970 u76 76),(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨Z2062,Z5719,Z2062,Z2062⟩,(R u113 Z2930 113)⟩,⟨⟨(R u11 Z729 11),Z3861,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1531,Z5218,Z1531,Z1531⟩,⟨Z2285,Z5867,Z2285,Z2285⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3268,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1011 84),Z4698,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1635,Z5408,Z1635,Z1635⟩,Z2483⟩,⟨⟨Z350,Z3373,Z350,Z350⟩,⟨(R Z1257 u17 17),Z4868,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u98 Z1968 98),Z5595,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2776⟩,⟨⟨(R u11 Z538 11),Z3689,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u84 Z1425 84),(R Z5030 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5747,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2979⟩,⟨⟨(R Z775 u75 75),Z3939,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1549,Z5266,Z1549,Z1549⟩,⟨(R u109 Z2322 109),Z5889,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3193,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z805,(R Z4086 u76 76),Z805,Z805⟩,⟨Z1571,Z5305,Z1571,Z1571⟩,(R u109 Z2364 109)⟩,⟨⟨Z273,Z3290,Z273,Z273⟩,⟨(R u21 Z1080 21),Z4775,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5454,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u113 Z2517 113)⟩,⟨⟨Z402,Z3427,Z402,Z402⟩,⟨Z1298,Z4902,Z1298,Z1298⟩,⟨Z2033,Z5643,Z2033,Z2033⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z665,Z3771,Z665,Z665⟩,⟨Z1486,Z5117,Z1486,Z1486⟩,⟨(R u99 Z2223 99),Z5807,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4327,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,Z5341,Z1589,Z1589⟩,(R u109 Z2421 109)⟩,⟨⟨Z299,Z3310,Z299,Z299⟩,⟨(R Z1126 u85 85),Z4797,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u99 (R u98 Z1845 98) 99),Z5484,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,(R u20 Z2648 20)⟩,⟨⟨Z465,Z3519,Z465,Z465⟩,⟨Z1335,(R Z4938 u76 76),Z1335,Z1335⟩,⟨Z2049,Z5698,Z2049,Z2049⟩,(R u119 Z2874 119)⟩,⟨⟨Z709,Z3847,Z709,Z709⟩,⟨Z1514,Z5192,Z1514,Z1514⟩,⟨(R Z2266 u42 42),Z5836,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3050 u115 115)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3247,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u20 Z994 20),Z4494,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1609,Z5370,Z1609,Z1609⟩,Z2468⟩,⟨⟨Z331,Z3326,Z331,Z331⟩,⟨(R u84 Z1214 84),Z4844,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1940,Z5530,Z1940,Z1940⟩,Z2748⟩,⟨⟨(R Z506 u76 76),Z3609,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1378,(R Z4985 u76 76),Z1378,Z1378⟩,⟨Z2067,Z5727,Z2067,Z2067⟩,(R u113 Z2939 113)⟩,⟨⟨(R u11 Z741 11),Z3880,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1535,Z5236,Z1535,Z1535⟩,⟨(R u45 Z2305 45),Z5872,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3272,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1015 84),Z4707,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1641,Z5413,Z1641,Z1641⟩,Z2487⟩,⟨⟨Z355,Z3380,Z355,Z355⟩,⟨Z1262,Z4873,Z1262,Z1262⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,Z2781⟩,⟨⟨(R u11 Z574 11),Z3694,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u84 Z1438 84),(R Z5043 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5758,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,(R u106 Z2986 106)⟩,⟨⟨Z779,Z3967,Z779,Z779⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,(R u109 Z2326 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3199,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R Z4102 u76 76),Z812,Z812⟩,⟨Z1575,Z5309,Z1575,Z1575⟩,(R u45 Z2384 45)⟩,⟨⟨Z281,Z3296,Z281,Z281⟩,⟨(R u21 Z1086 21),Z4784,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 Z1796 99),Z5460,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z406,Z3451,Z406,Z406⟩,⟨Z1317,(R Z4916 u76 76),Z1317,Z1317⟩,⟨Z2037,Z5649,Z2037,Z2037⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z683,Z3810,Z683,Z683⟩,⟨(R Z1498 u85 85),Z5143,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3234,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z897 20),Z4390,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1594,Z5346,Z1594,Z1594⟩,Z2433⟩,⟨⟨Z309,Z3314,Z309,Z309⟩,⟨(R u119 Z1164 119),Z4807,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R u99 Z1849 99),Z5499,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u84 Z2672 84)⟩,⟨⟨Z480,Z3525,Z480,Z480⟩,⟨Z1339,(R Z4947 u76 76),Z1339,Z1339⟩,⟨Z2053,Z5704,Z2053,Z2053⟩,Z2893⟩,⟨⟨Z715,Z3852,Z715,Z715⟩,⟨Z1519,Z5204,Z1519,Z1519⟩,⟨(R u106 Z2270 106),Z5856,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3055⟩⟩,⟨⟨⟨(R u20 Z157 20),(R u119 Z3254 119),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1003 20),Z4579,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1627,Z5384,Z1627,Z1627⟩,Z2473⟩,⟨⟨Z335,Z3330,Z335,Z335⟩,⟨(R u84 Z1221 84),Z4855,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u98 Z1957 98),Z5574,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2757⟩,⟨⟨(R u11 Z521 11),Z3614,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R Z1388 u75 75),(R Z4994 u76 76),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2075,Z5731,Z2075,Z2075⟩,(R Z2967 u42 42)⟩,⟨⟨Z759,Z3886,Z759,Z759⟩,⟨Z1539,Z5242,Z1539,Z1539⟩,⟨(R u109 Z2314 109),Z5877,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3099⟩⟩,⟨⟨⟨Z247,Z3276,Z247,Z247⟩,⟨(R u84 Z1019 84),(R Z4735 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1651,Z5437,Z1651,Z1651⟩,(R u49 Z2493 49)⟩,⟨⟨Z381,Z3386,Z381,Z381⟩,⟨Z1273,Z4880,Z1273,Z1273⟩,⟨(R u99 Z2010 99),Z5620,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2785⟩,⟨⟨(R u45 Z622 45),Z3727,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u21 Z1449 21),(R Z5048 u76 76),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5781,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,Z2999⟩,⟨⟨Z785,Z3987,Z785,Z785⟩,⟨Z1557,Z5281,Z1557,Z1557⟩,(R u45 Z2332 45),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3203,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z819,Z4170,Z819,Z819⟩,⟨Z1580,Z5318,Z1580,Z1580⟩,(R u45 Z2396 45)⟩,⟨⟨Z289,Z3301,Z289,Z289⟩,⟨Z1118,Z4788,Z1118,Z1118⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5468,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R u65 Z437 65),Z3469,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,(R Z4924 u76 76),Z1322,Z1322⟩,⟨Z2041,Z5659,Z2041,Z2041⟩,Z2854⟩,⟨⟨Z694,Z3816,Z694,Z694⟩,⟨Z1502,Z5155,Z1502,Z1502⟩,⟨Z2251,Z5824,Z2251,Z2251⟩,Z3035⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3238,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z934,Z4411,Z934,Z934⟩,⟨Z1598,Z5358,Z1598,Z1598⟩,Z2452⟩,⟨⟨Z322,Z3318,Z322,Z322⟩,⟨(R u119 Z1175 119),Z4811,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R u98 Z1858 98),Z5503,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2681⟩,⟨⟨(R Z484 u42 42),Z3559,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u11 Z1353 11),(R Z4962 u76 76),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2058,Z5713,Z2058,Z2058⟩,(R u113 Z2921 113)⟩,⟨⟨Z720,Z3856,Z720,Z720⟩,⟨Z1524,Z5213,Z1524,Z1524⟩,⟨Z2276,Z5863,Z2276,Z2276⟩,Z3077⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3264,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),Z4630,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1631,Z5389,Z1631,Z1631⟩,Z2479⟩,⟨⟨Z346,Z3336,Z346,Z346⟩,⟨Z1232,Z4862,Z1232,Z1232⟩,⟨(R u98 Z1963 98),Z5584,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2768⟩,⟨⟨(R u11 Z534 11),Z3620,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R Z1393 u75 75),(R Z5011 u76 76),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2080,Z5743,Z2080,Z2080⟩,(R Z2971 u42 42)⟩,⟨⟨(R Z771 u75 75),(R Z3899 u76 76),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1544,Z5254,Z1544,Z1544⟩,⟨(R u109 Z2318 109),Z5884,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3103⟩⟩,⟨⟨⟨Z264,Z3281,Z264,Z264⟩,⟨(R u21 Z1025 21),(R Z4742 u76 76),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1656,Z5443,Z1656,Z1656⟩,(R u49 Z2499 49)⟩,⟨⟨Z388,Z3413,Z388,Z388⟩,⟨Z1285,Z4894,Z1285,Z1285⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5626,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,(R u119 Z2817 119)⟩,⟨⟨(R u109 Z651 109),Z3733,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u21 Z1464 21),(R Z5056 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5786,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,Z3009⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,⟨Z1562,Z5288,Z1562,Z1562⟩,(R u109 (R u106 Z2356 106) 109),Z3169⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3185,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z4067 u76 76),Z800,Z800⟩,⟨Z1567,Z5302,Z1567,Z1567⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z270,Z3286,Z270,Z270⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4768,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5451,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u113 Z2508 113)⟩,⟨⟨Z395,Z3422,Z395,Z395⟩,⟨Z1294,Z4899,Z1294,Z1294⟩,⟨Z2030,Z5640,Z2030,Z2030⟩,(R u119 Z2828 119)⟩,⟨⟨(R u109 Z660 109),Z3765,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1479,Z5091,Z1479,Z1479⟩,⟨(R u11 Z2199 11),Z5803,(R u11 Z2199 11),(R u11 Z2199 11)⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z827,Z4271,Z827,Z827⟩,⟨Z1586,Z5331,Z1586,Z1586⟩,(R u109 Z2412 109)⟩,⟨⟨Z296,Z3307,Z296,Z296⟩,⟨(R Z1123 u85 85),Z4794,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,(R u49 Z2590 49)⟩,⟨⟨(R Z455 u75 75),Z3509,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1331,(R Z4933 u76 76),Z1331,Z1331⟩,⟨Z2046,Z5682,Z2046,Z2046⟩,(R u119 Z2869 119)⟩,⟨⟨Z703,Z3842,Z703,Z703⟩,⟨Z1511,Z5186,Z1511,Z1511⟩,⟨(R Z2263 u42 42),Z5832,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R Z3046 u115 115)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3244,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z970 84),Z4458,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1604,Z5367,Z1604,Z1604⟩,Z2458⟩,⟨⟨Z328,Z3323,Z328,Z328⟩,⟨(R u20 Z1200 20),Z4835,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u109 Z1917 109),Z5515,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z502,Z3601,Z502,Z502⟩,⟨Z1368,(R Z4974 u76 76),Z1368,Z1368⟩,⟨Z2064,Z5720,Z2064,Z2064⟩,(R u113 Z2933 113)⟩,⟨⟨(R u11 Z730 11),Z3866,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1532,Z5220,Z1532,Z1532⟩,⟨(R Z2293 u76 76),Z5868,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3084⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3269,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1012 84),Z4699,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1636,Z5409,Z1636,Z1636⟩,Z2484⟩,⟨⟨Z351,Z3375,Z351,Z351⟩,⟨(R Z1259 u17 17),Z4870,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u98 Z1969 98),Z5598,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2777⟩,⟨⟨(R u11 Z566 11),Z3690,(R u11 Z566 11),(R u11 Z566 11)⟩,⟨(R u84 Z1429 84),(R Z5031 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5748,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2983⟩,⟨⟨(R Z776 u75 75),Z3943,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1550,Z5268,Z1550,Z1550⟩,⟨(R u109 Z2323 109),Z5890,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3195,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,(R Z4090 u76 76),Z806,Z806⟩,⟨Z1572,Z5306,Z1572,Z1572⟩,(R u109 Z2365 109)⟩,⟨⟨Z275,Z3293,Z275,Z275⟩,⟨(R u21 Z1083 21),Z4778,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5455,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 Z2519 113)⟩,⟨⟨Z403,Z3428,Z403,Z403⟩,⟨Z1307,(R Z4908 u76 76),Z1307,Z1307⟩,⟨Z2034,Z5644,Z2034,Z2034⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z671,Z3774,Z671,Z671⟩,⟨(R Z1494 u85 85),Z5122,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u99 Z2229 99),Z5808,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3024⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3218,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,Z5342,Z1590,Z1590⟩,(R u109 Z2422 109)⟩,⟨⟨Z300,Z3311,Z300,Z300⟩,⟨(R Z1127 u85 85),Z4798,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u99 (R u98 Z1846 98) 99),Z5486,(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,(R u84 Z2667 84)⟩,⟨⟨Z470,Z3521,Z470,Z470⟩,⟨Z1336,(R Z4939 u76 76),Z1336,Z1336⟩,⟨Z2050,Z5699,Z2050,Z2050⟩,(R u119 Z2875 119)⟩,⟨⟨Z711,Z3848,Z711,Z711⟩,⟨Z1515,Z5193,Z1515,Z1515⟩,⟨Z2267,Z5853,Z2267,Z2267⟩,(R Z3051 u115 115)⟩⟩,⟨⟨⟨Z141,(R u119 Z3248 119),Z141,Z141⟩,⟨(R u20 Z998 20),Z4498,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1610,Z5371,Z1610,Z1610⟩,Z2470⟩,⟨⟨Z332,Z3327,Z332,Z332⟩,⟨(R u84 Z1215 84),Z4850,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u98 Z1951 98),Z5553,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2749⟩,⟨⟨(R u11 Z516 11),Z3610,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨Z1380,(R Z4986 u76 76),Z1380,Z1380⟩,⟨Z2070,Z5728,Z2070,Z2070⟩,Z2942⟩,⟨⟨(R u11 Z742 11),Z3881,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1536,Z5238,Z1536,Z1536⟩,⟨(R u45 Z2311 45),Z5873,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3091⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3273,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1016 84),Z4727,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1642,Z5416,Z1642,Z1642⟩,(R u49 Z2490 49)⟩,⟨⟨Z357,Z3382,Z357,Z357⟩,⟨Z1265,Z4877,Z1265,Z1265⟩,⟨(R (R Z1998 u35 35) u55 55),Z5612,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,Z2782⟩,⟨⟨(R u11 Z575 11),Z3696,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨(R Z1443 u76 76),(R Z5044 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5774,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u106 Z2988 106)⟩,⟨⟨Z780,Z3971,Z780,Z780⟩,⟨Z1554,Z5276,Z1554,Z1554⟩,(R u109 Z2327 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3200,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R Z4103 u76 76),Z813,Z813⟩,⟨Z1577,Z5310,Z1577,Z1577⟩,(R u45 Z2385 45)⟩,⟨⟨Z286,Z3297,Z286,Z286⟩,⟨Z1096,Z4785,Z1096,Z1096⟩,⟨(R u99 Z1798 99),Z5461,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3452,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1319,(R Z4917 u76 76),Z1319,Z1319⟩,⟨Z2038,Z5651,Z2038,Z2038⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z685,Z3811,Z685,Z685⟩,⟨(R Z1499 u85 85),Z5144,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3235 u55 55),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4399,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1595,Z5347,Z1595,Z1595⟩,Z2435⟩,⟨⟨Z315,Z3315,Z315,Z315⟩,⟨(R u119 Z1165 119),Z4808,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u99 Z1851 99),Z5500,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z481 u42 42),Z3553,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1340,(R Z4948 u76 76),Z1340,Z1340⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,(R u49 Z2895 49)⟩,⟨⟨Z716,Z3853,Z716,Z716⟩,⟨Z1520,Z5209,Z1520,Z1520⟩,⟨(R u106 Z2271 106),Z5858,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3058⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u119 Z3255 119),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1004 20),Z4598,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1628,Z5385,Z1628,Z1628⟩,Z2474⟩,⟨⟨Z336,Z3331,Z336,Z336⟩,⟨(R u84 Z1225 84),Z4857,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1960,Z5575,Z1960,Z1960⟩,Z2758⟩,⟨⟨(R u11 Z522 11),Z3615,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R Z1390 u75 75),(R Z5000 u76 76),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2077,Z5739,Z2077,Z2077⟩,Z2968⟩,⟨⟨Z760,Z3887,Z760,Z760⟩,⟨Z1541,Z5243,Z1541,Z1541⟩,⟨(R u109 Z2315 109),Z5879,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3100⟩⟩,⟨⟨⟨Z258,Z3278,Z258,Z258⟩,⟨(R u84 Z1020 84),(R Z4736 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1652,Z5438,Z1652,Z1652⟩,(R u49 Z2495 49)⟩,⟨⟨Z382,Z3388,Z382,Z382⟩,⟨Z1280,Z4889,Z1280,Z1280⟩,⟨(R u119 Z2011 119),Z5621,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2786⟩,⟨⟨(R u45 Z628 45),Z3729,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u21 Z1452 21),(R Z5049 u76 76),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5782,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3005⟩,⟨⟨Z787,Z4027,Z787,Z787⟩,⟨Z1558,Z5282,Z1558,Z1558⟩,(R u45 Z2333 45),Z3153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,Z4179,Z823,Z823⟩,⟨Z1581,Z5319,Z1581,Z1581⟩,(R u45 Z2397 45)⟩,⟨⟨Z291,Z3302,Z291,Z291⟩,⟨Z1119,Z4789,Z1119,Z1119⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5469,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z440 65),Z3470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R Z4926 u76 76),Z1323,Z1323⟩,⟨Z2042,Z5667,Z2042,Z2042⟩,Z2856⟩,⟨⟨Z696,Z3817,Z696,Z696⟩,⟨Z1503,Z5180,Z1503,Z1503⟩,⟨Z2252,Z5826,Z2252,Z2252⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u119 Z3239 119),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z943 20),Z4422,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1600,Z5359,Z1600,Z1600⟩,Z2453⟩,⟨⟨Z323,Z3319,Z323,Z323⟩,⟨(R Z1176 u85 85),Z4812,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R u109 Z1899 109),Z5504,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R Z485 u42 42),Z3560,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1354,(R Z4964 u76 76),Z1354,Z1354⟩,⟨Z2059,Z5715,Z2059,Z2059⟩,(R u113 Z2924 113)⟩,⟨⟨Z721,Z3857,Z721,Z721⟩,⟨Z1525,Z5214,Z1525,Z1525⟩,⟨(R u106 Z2279 106),Z5864,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3079⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3265,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z4682,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1632,Z5396,Z1632,Z1632⟩,Z2480⟩,⟨⟨Z347,Z3337,Z347,Z347⟩,⟨Z1235,Z4863,Z1235,Z1235⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,Z2772⟩,⟨⟨(R u11 Z535 11),Z3652,(R u11 Z535 11),(R u11 Z535 11)⟩,⟨(R u20 Z1411 20),(R Z5023 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2081,Z5744,Z2081,Z2081⟩,(R Z2972 u42 42)⟩,⟨⟨(R Z772 u75 75),Z3903,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1546,Z5260,Z1546,Z1546⟩,⟨(R u109 Z2319 109),Z5885,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3104⟩⟩,⟨⟨⟨Z266,Z3282,Z266,Z266⟩,⟨(R u21 Z1038 21),(R Z4745 u76 76),(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨Z1657,Z5445,Z1657,Z1657⟩,(R u49 Z2500 49)⟩,⟨⟨Z389,Z3415,Z389,Z389⟩,⟨Z1286,Z4895,Z1286,Z1286⟩,⟨(R u99 Z2016 99),Z5627,(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R u119 Z2821 119)⟩,⟨⟨(R u109 Z653 109),Z3756,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u21 Z1465 21),Z5068,(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5790,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3015⟩,⟨⟨Z795,(R Z4050 u76 76),Z795,Z795⟩,⟨Z1563,Z5289,Z1563,Z1563⟩,(R u109 Z2357 109),Z3171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3188,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,(R Z4074 u76 76),Z802,Z802⟩,⟨Z1568,Z5303,Z1568,Z1568⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z271,Z3287,Z271,Z271⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4769,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u98 Z1750 98),Z5452,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2510 113)⟩,⟨⟨Z399,Z3424,Z399,Z399⟩,⟨Z1295,Z4900,Z1295,Z1295⟩,⟨Z2031,Z5641,Z2031,Z2031⟩,(R u119 Z2829 119)⟩,⟨⟨(R u109 Z663 109),Z3767,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1480,Z5098,Z1480,Z1480⟩,⟨(R u99 Z2217 99),Z5804,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3021⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3209,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z828 u76 76),Z4294,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1587,Z5334,Z1587,Z1587⟩,(R u109 Z2419 109)⟩,⟨⟨Z297,Z3308,Z297,Z297⟩,⟨(R Z1124 u85 85),Z4795,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R Z1840 u34 34) u35 35),Z5480,(R (R Z1840 u34 34) u35 35),(R (R Z1840 u34 34) u35 35)⟩,(R (R Z2600 u35 35) u55 55)⟩,⟨⟨Z459,Z3514,Z459,Z459⟩,⟨Z1332,(R Z4935 u76 76),Z1332,Z1332⟩,⟨Z2047,Z5695,Z2047,Z2047⟩,(R u119 Z2870 119)⟩,⟨⟨Z705,Z3843,Z705,Z705⟩,⟨Z1512,Z5189,Z1512,Z1512⟩,⟨(R Z2264 u42 42),Z5833,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3047 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u119 Z3245 119),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u115 115),Z4459,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1605,Z5368,Z1605,Z1605⟩,Z2460⟩,⟨⟨Z329,Z3324,Z329,Z329⟩,⟨(R u84 Z1209 84),Z4838,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1920 u97 97),Z5516,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u106 Z504 106),Z3602,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1371,(R Z4980 u76 76),Z1371,Z1371⟩,⟨Z2065,Z5721,Z2065,Z2065⟩,(R u113 Z2934 113)⟩,⟨⟨Z732,Z3868,Z732,Z732⟩,⟨Z1533,Z5221,Z1533,Z1533⟩,⟨(R u45 Z2299 45),Z5869,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3085⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3270,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1013 84),Z4702,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1638,Z5410,Z1638,Z1638⟩,Z2485⟩,⟨⟨Z352,Z3376,Z352,Z352⟩,⟨(R Z1260 u17 17),Z4871,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1970,Z5599,Z1970,Z1970⟩,Z2779⟩,⟨⟨(R u11 Z569 11),Z3691,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u84 Z1431 84),(R Z5034 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u109 Z2121 109),Z5749,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u106 Z2984 106)⟩,⟨⟨Z777,Z3955,Z777,Z777⟩,⟨Z1551,Z5272,Z1551,Z1551⟩,(R u109 Z2324 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3197,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z807,(R Z4098 u76 76),Z807,Z807⟩,⟨Z1573,Z5307,Z1573,Z1573⟩,Z2382⟩,⟨⟨Z276,Z3294,Z276,Z276⟩,⟨(R u21 Z1084 21),Z4779,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u98 Z1757 98),Z5456,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨⟨Z404,Z3430,Z404,Z404⟩,⟨Z1314,(R Z4913 u76 76),Z1314,Z1314⟩,⟨Z2035,Z5645,Z2035,Z2035⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z674,Z3784,Z674,Z674⟩,⟨(R Z1495 u85 85),Z5136,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u99 Z2232 99),Z5810,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3025⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3232 u55 55),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4354,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5343,Z1591,Z1591⟩,(R u109 Z2423 109)⟩,⟨⟨Z307,Z3312,Z307,Z307⟩,⟨Z1129,Z4801,Z1129,Z1129⟩,⟨(R u99 (R u98 Z1847 98) 99),Z5487,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,(R u84 Z2669 84)⟩,⟨⟨Z471,Z3522,Z471,Z471⟩,⟨Z1337,(R Z4940 u76 76),Z1337,Z1337⟩,⟨Z2051,Z5700,Z2051,Z2051⟩,(R u119 Z2876 119)⟩,⟨⟨Z712,Z3849,Z712,Z712⟩,⟨Z1516,Z5197,Z1516,Z1516⟩,⟨(R Z2268 u42 42),Z5854,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3052⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3250,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1000 20),Z4534,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1616,Z5372,Z1616,Z1616⟩,Z2471⟩,⟨⟨Z333,Z3328,Z333,Z333⟩,⟨(R u84 Z1219 84),Z4851,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1954,Z5560,Z1954,Z1954⟩,Z2755⟩,⟨⟨(R u11 Z518 11),Z3612,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1382,(R Z4987 u76 76),Z1382,Z1382⟩,⟨Z2073,Z5729,Z2073,Z2073⟩,Z2946⟩,⟨⟨Z753,Z3884,Z753,Z753⟩,⟨Z1537,Z5239,Z1537,Z1537⟩,⟨(R u45 Z2312 45),Z5874,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3274,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1017 84),(R Z4733 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1646,Z5429,Z1646,Z1646⟩,(R u49 Z2491 49)⟩,⟨⟨Z362,Z3384,Z362,Z362⟩,⟨Z1267,Z4878,Z1267,Z1267⟩,⟨(R u119 Z2006 119),Z5615,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2783⟩,⟨⟨Z578,Z3725,Z578,Z578⟩,⟨Z1447,(R Z5045 u76 76),Z1447,Z1447⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5779,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z782,(R Z3975 u76 76),Z782,Z782⟩,⟨Z1555,Z5279,Z1555,Z1555⟩,(R u109 Z2328 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3201,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z817,(R Z4111 u76 76),Z817,Z817⟩,⟨Z1578,Z5315,Z1578,Z1578⟩,(R u45 Z2386 45)⟩,⟨⟨Z287,Z3298,Z287,Z287⟩,⟨Z1116,Z4786,Z1116,Z1116⟩,⟨(R u99 Z1800 99),Z5462,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u1 Z414 1),Z3454,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1320,(R Z4919 u76 76),Z1320,Z1320⟩,⟨Z2039,Z5652,Z2039,Z2039⟩,Z2840⟩,⟨⟨Z688,Z3813,Z688,Z688⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨Z2249,Z5815,Z2249,Z2249⟩,Z3031⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z3236 u55 55),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z922 84),Z4402,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1596,Z5349,Z1596,Z1596⟩,Z2440⟩,⟨⟨Z320,Z3316,Z320,Z320⟩,⟨Z1172,Z4809,Z1172,Z1172⟩,⟨(R u98 Z1855 98),Z5501,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u84 Z2674 84)⟩,⟨⟨(R Z482 u42 42),Z3555,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1341,(R Z4955 u76 76),Z1341,Z1341⟩,⟨Z2055,Z5709,Z2055,Z2055⟩,(R u49 Z2902 49)⟩,⟨⟨Z717,Z3854,Z717,Z717⟩,⟨Z1521,Z5211,Z1521,Z1521⟩,⟨Z2273,Z5860,Z2273,Z2273⟩,Z3064⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u119 Z3257 119),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u20 Z1005 20),Z4602,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1629,Z5386,Z1629,Z1629⟩,Z2477⟩,⟨⟨Z341,Z3332,Z341,Z341⟩,⟨(R u84 Z1226 84),Z4858,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 Z1961 98),Z5577,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2759⟩,⟨⟨(R u11 Z531 11),Z3618,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R Z1391 u75 75),(R Z5007 u76 76),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2078,Z5740,Z2078,Z2078⟩,(R Z2969 u42 42)⟩,⟨⟨Z764,Z3888,Z764,Z764⟩,⟨Z1542,Z5244,Z1542,Z1542⟩,⟨(R u109 Z2316 109),Z5880,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3101⟩⟩,⟨⟨⟨Z259,Z3279,Z259,Z259⟩,⟨(R u84 Z1021 84),(R Z4737 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5441,Z1654,Z1654⟩,(R u49 Z2496 49)⟩,⟨⟨Z383,Z3390,Z383,Z383⟩,⟨Z1282,Z4890,Z1282,Z1282⟩,⟨Z2012,Z5622,Z2012,Z2012⟩,(R u119 Z2815 119)⟩,⟨⟨Z639,Z3730,Z639,Z639⟩,⟨(R u21 Z1455 21),(R Z5050 u76 76),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u106 Z2178 106),Z5784,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3006⟩,⟨⟨Z788,Z4030,Z788,Z788⟩,⟨Z1559,Z5284,Z1559,Z1559⟩,(R u45 Z2338 45),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3205,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u76 76),Z4234,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1582,Z5322,Z1582,Z1582⟩,(R u109 Z2409 109)⟩,⟨⟨Z293,Z3303,Z293,Z293⟩,⟨Z1120,Z4790,Z1120,Z1120⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5472,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R u65 Z441 65),Z3471,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,(R Z4928 u76 76),Z1324,Z1324⟩,⟨Z2043,Z5668,Z2043,Z2043⟩,(R Z2862 u55 55)⟩,⟨⟨Z697,Z3823,Z697,Z697⟩,⟨Z1506,Z5181,Z1506,Z1506⟩,⟨Z2260,Z5828,Z2260,Z2260⟩,Z3038⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3241,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u20 Z945 20),Z4434,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1601,Z5363,Z1601,Z1601⟩,Z2454⟩,⟨⟨Z324,Z3320,Z324,Z324⟩,⟨(R u20 Z1187 20),Z4820,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u109 Z1905 109),Z5505,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z491,Z3561,Z491,Z491⟩,⟨(R u11 Z1355 11),(R Z4966 u76 76),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨Z2060,Z5716,Z2060,Z2060⟩,(R u113 Z2927 113)⟩,⟨⟨Z722,Z3858,Z722,Z722⟩,⟨Z1527,Z5216,Z1527,Z1527⟩,⟨(R u106 Z2280 106),Z5865,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3080⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3266,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1009 84),Z4683,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1633,Z5405,Z1633,Z1633⟩,Z2481⟩,⟨⟨Z348,Z3341,Z348,Z348⟩,⟨Z1236,Z4864,Z1236,Z1236⟩,⟨Z1966,Z5592,Z1966,Z1966⟩,Z2774⟩,⟨⟨(R u11 Z536 11),Z3654,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u20 Z1414 20),(R Z5024 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2082,Z5745,Z2082,Z2082⟩,(R u106 Z2975 106)⟩,⟨⟨(R Z773 u75 75),Z3907,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1547,Z5263,Z1547,Z1547⟩,⟨(R u109 Z2320 109),Z5886,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩⟩,⟨⟨⟨Z267,Z3283,Z267,Z267⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z4746 u76 76),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1658,Z5446,Z1658,Z1658⟩,(R u49 Z2502 49)⟩,⟨⟨Z390,Z3417,Z390,Z390⟩,⟨Z1287,Z4896,Z1287,Z1287⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5631,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,(R u119 Z2822 119)⟩,⟨⟨(R u109 Z654 109),Z3760,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1474,Z5071,Z1474,Z1474⟩,⟨(R u106 Z2185 106),Z5792,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3016⟩,⟨⟨Z796,(R Z4054 u76 76),Z796,Z796⟩,⟨Z1564,Z5290,Z1564,Z1564⟩,(R u109 Z2358 109),Z3173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3191,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,(R Z4078 u76 76),Z803,Z803⟩,⟨Z1569,Z5304,Z1569,Z1569⟩,(R u109 Z2363 109)⟩,⟨⟨Z272,Z3289,Z272,Z272⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5453,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u113 Z2515 113)⟩,⟨⟨Z401,Z3425,Z401,Z401⟩,⟨Z1297,Z4901,Z1297,Z1297⟩,⟨Z2032,Z5642,Z2032,Z2032⟩,(R u119 Z2833 119)⟩,⟨⟨(R u109 Z664 109),Z3769,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨(R u99 Z2220 99),Z5805,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3022⟩⟩,⟨⟨⟨Z35,Z3210,Z35,Z35⟩,⟨(R Z829 u76 76),Z4326,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1588,Z5339,Z1588,Z1588⟩,(R u109 Z2420 109)⟩,⟨⟨Z298,Z3309,Z298,Z298⟩,⟨(R Z1125 u85 85),Z4796,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z1843 u35 35),Z5483,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u20 Z2646 20)⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨Z1333,(R Z4936 u76 76),Z1333,Z1333⟩,⟨Z2048,Z5697,Z2048,Z2048⟩,(R u119 Z2871 119)⟩,⟨⟨Z708,Z3845,Z708,Z708⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨(R Z2265 u42 42),Z5835,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R Z3049 u115 115)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R u119 Z3246 119),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u20 Z993 20),Z4474,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,Z5369,Z1606,Z1606⟩,Z2467⟩,⟨⟨Z330,Z3325,Z330,Z330⟩,⟨(R u84 Z1213 84),Z4843,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,Z2734⟩,⟨⟨(R u106 Z505 106),Z3608,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1374,(R Z4982 u76 76),Z1374,Z1374⟩,⟨Z2066,Z5726,Z2066,Z2066⟩,(R u113 Z2937 113)⟩,⟨⟨(R u11 Z735 11),Z3875,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1534,Z5233,Z1534,Z1534⟩,⟨(R u45 Z2301 45),Z5870,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3271,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1014 84),Z4706,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1640,Z5411,Z1640,Z1640⟩,Z2486⟩,⟨⟨Z353,Z3378,Z353,Z353⟩,⟨(R Z1261 u17 17),Z4872,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,Z2780⟩,⟨⟨(R u11 Z572 11),Z3692,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨(R u84 Z1435 84),(R Z5042 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u109 Z2122 109),Z5757,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2985⟩,⟨⟨Z778,Z3959,Z778,Z778⟩,⟨Z1552,Z5273,Z1552,Z1552⟩,(R u109 Z2325 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3198,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z811,(R Z4099 u76 76),Z811,Z811⟩,⟨Z1574,Z5308,Z1574,Z1574⟩,(R u45 Z2383 45)⟩,⟨⟨Z277,Z3295,Z277,Z277⟩,⟨(R u21 Z1085 21),Z4780,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5459,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2522⟩,⟨⟨Z405,Z3443,Z405,Z405⟩,⟨Z1315,(R Z4915 u76 76),Z1315,Z1315⟩,⟨Z2036,Z5646,Z2036,Z2036⟩,(R u119 Z2837 119)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,⟨(R Z1497 u85 85),Z5140,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2238 u75 75),Z5811,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3026⟩⟩,⟨⟨⟨(R Z61 u34 34),(R Z3233 u55 55),(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R u20 Z895 20),Z4386,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1593,Z5344,Z1593,Z1593⟩,(R u109 Z2424 109)⟩,⟨⟨Z308,Z3313,Z308,Z308⟩,⟨(R u21 Z1143 21),Z4802,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u99 (R u98 Z1848 98) 99),Z5496,(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,(R u84 Z2670 84)⟩,⟨⟨Z476,Z3524,Z476,Z476⟩,⟨Z1338,(R Z4941 u76 76),Z1338,Z1338⟩,⟨Z2052,Z5703,Z2052,Z2052⟩,Z2892⟩,⟨⟨Z714,Z3850,Z714,Z714⟩,⟨Z1517,Z5203,Z1517,Z1517⟩,⟨(R u106 Z2269 106),Z5855,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3053⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u119 Z3252 119),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z1001 20),Z4578,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1622,Z5382,Z1622,Z1622⟩,Z2472⟩,⟨⟨Z334,Z3329,Z334,Z334⟩,⟨(R u84 Z1220 84),Z4854,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z1956 98),Z5561,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2756⟩,⟨⟨(R u11 Z519 11),Z3613,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1385,(R Z4991 u76 76),Z1385,Z1385⟩,⟨Z2074,Z5730,Z2074,Z2074⟩,Z2959⟩,⟨⟨Z758,Z3885,Z758,Z758⟩,⟨Z1538,Z5241,Z1538,Z1538⟩,⟨(R u109 Z2313 109),Z5875,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3097⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3275,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1018 84),(R Z4734 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1648,Z5434,Z1648,Z1648⟩,(R u49 Z2492 49)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨Z1268,Z4879,Z1268,Z1268⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5619,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z2784⟩,⟨⟨Z618,Z3726,Z618,Z618⟩,⟨Z1448,(R Z5047 u76 76),Z1448,Z1448⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5780,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,Z2994⟩,⟨⟨Z784,Z3986,Z784,Z784⟩,⟨Z1556,Z5280,Z1556,Z1556⟩,(R u45 Z2331 45),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z818,(R Z4114 u76 76),Z818,Z818⟩,⟨Z1579,Z5316,Z1579,Z1579⟩,(R u45 Z2394 45)⟩,⟨⟨Z288,Z3300,Z288,Z288⟩,⟨Z1117,Z4787,Z1117,Z1117⟩,⟨(R u99 Z1809 99),Z5463,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3456,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1321,(R Z4922 u76 76),Z1321,Z1321⟩,⟨Z2040,Z5654,Z2040,Z2040⟩,Z2852⟩,⟨⟨Z692,Z3814,Z692,Z692⟩,⟨Z1501,Z5147,Z1501,Z1501⟩,⟨Z2250,Z5823,Z2250,Z2250⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3237 u55 55),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z924 84),Z4410,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1597,Z5352,Z1597,Z1597⟩,Z2446⟩,⟨⟨Z321,Z3317,Z321,Z321⟩,⟨(R u119 Z1173 119),Z4810,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R u98 Z1856 98),Z5502,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2675 u115 115)⟩,⟨⟨(R Z483 u42 42),Z3557,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u11 Z1344 11),(R Z4961 u76 76),(R u11 Z1344 11),(R u11 Z1344 11)⟩,⟨Z2056,Z5712,Z2056,Z2056⟩,(R u49 Z2908 49)⟩,⟨⟨Z719,Z3855,Z719,Z719⟩,⟨Z1522,Z5212,Z1522,Z1522⟩,⟨Z2274,Z5861,Z2274,Z2274⟩,Z3066⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3260,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u20 Z1006 20),Z4618,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1630,Z5387,Z1630,Z1630⟩,Z2478⟩,⟨⟨Z344,Z3333,Z344,Z344⟩,⟨(R u84 Z1227 84),Z4859,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1962 98),Z5579,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2760⟩,⟨⟨(R u11 Z533 11),Z3619,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R Z1392 u75 75),(R Z5009 u76 76),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2079,Z5741,Z2079,Z2079⟩,(R Z2970 u42 42)⟩,⟨⟨Z770,Z3895,Z770,Z770⟩,⟨Z1543,Z5253,Z1543,Z1543⟩,⟨(R u109 Z2317 109),Z5881,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3102⟩⟩,⟨⟨⟨Z262,Z3280,Z262,Z262⟩,⟨(R u84 Z1022 84),(R Z4741 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1655,Z5442,Z1655,Z1655⟩,(R u49 Z2497 49)⟩,⟨⟨Z387,Z3412,Z387,Z387⟩,⟨Z1283,Z4891,Z1283,Z1283⟩,⟨(R u119 Z2013 119),Z5624,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z2816 119)⟩,⟨⟨(R u109 Z648 109),Z3732,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u21 Z1458 21),(R Z5055 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5785,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,Z3008⟩,⟨⟨Z790,Z4034,Z790,Z790⟩,⟨Z1560,Z5287,Z1560,Z1560⟩,(R u45 Z2339 45),Z3163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z825 u76 76),Z4255,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1584,Z5323,Z1584,Z1584⟩,(R u109 Z2410 109)⟩,⟨⟨Z294,Z3304,Z294,Z294⟩,⟨Z1121,Z4791,Z1121,Z1121⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5476,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u65 Z449 65),Z3472,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1326,(R Z4931 u76 76),Z1326,Z1326⟩,⟨Z2044,Z5670,Z2044,Z2044⟩,(R u119 Z2867 119)⟩,⟨⟨Z700,Z3826,Z700,Z700⟩,⟨Z1508,Z5184,Z1508,Z1508⟩,⟨Z2261,Z5829,Z2261,Z2261⟩,Z3041⟩⟩,⟨⟨⟨Z88,(R u119 Z3242 119),Z88,Z88⟩,⟨(R u84 Z967 84),Z4446,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1602,Z5364,Z1602,Z1602⟩,Z2455⟩,⟨⟨Z325,Z3321,Z325,Z325⟩,⟨(R u20 Z1193 20),Z4832,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u109 Z1906 109),Z5506,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u106 Z492 106),Z3566,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u11 Z1357 11),(R Z4967 u76 76),(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨Z2061,Z5717,Z2061,Z2061⟩,(R u113 Z2928 113)⟩,⟨⟨Z724,Z3860,Z724,Z724⟩,⟨Z1530,Z5217,Z1530,Z1530⟩,⟨(R u106 Z2282 106),Z5866,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3081⟩⟩,⟨⟨⟨Z194,Z3267,Z194,Z194⟩,⟨(R u84 Z1010 84),Z4694,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1634,Z5406,Z1634,Z1634⟩,Z2482⟩,⟨⟨Z349,Z3372,Z349,Z349⟩,⟨(R Z1256 u17 17),Z4867,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u98 Z1967 98),Z5594,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2775⟩,⟨⟨(R u11 Z537 11),Z3680,(R u11 Z537 11),(R u11 Z537 11)⟩,⟨(R u84 Z1422 84),(R Z5025 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5746,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2978 106)⟩,⟨⟨Z774,Z3931,Z774,Z774⟩,⟨Z1548,Z5264,Z1548,Z1548⟩,⟨(R u109 Z2321 109),Z5888,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z268,Z3284,Z268,Z268⟩,⟨(R u21 (R Z1045 u17 17) 21),(R Z4750 u76 76),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z393,Z3418,Z393,Z393⟩,⟨Z1288,Z4897,Z1288,Z1288⟩,⟨(R u99 Z2021 99),Z5638,(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R u119 Z2823 119)⟩,⟨⟨(R u109 Z657 109),Z3762,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1476,Z5077,Z1476,Z1476⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,Z3018⟩,⟨⟨Z798,(R Z4058 u76 76),Z798,Z798⟩,⟨Z1565,Z5298,Z1565,Z1565⟩,(R u109 Z2359 109),Z3175⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529665 ok529665)
