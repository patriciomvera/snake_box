import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s477589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658419804) (lf 57349) (lf 57349)) (node (lf 10625756967207516209168) (lf 1080966176089964602) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7084410014100092207262) (lf 7527172407557188288576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2072797)) (node (node (lf 81000834017453136398098436) (lf 141304359002337) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 385063) (lf 9372026932528314974224) (lf 385063) (lf 385063)) (node (lf 119311039013063) (lf 9372063005305799114848) (lf 119311039013063) (lf 119311039013063)) (lf 893029)) (node (node (lf 114909770817679) (lf 3260715) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424759972) (lf 9150512888952648220702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 44535523123217) (lf 1648386740367179822)) (node (node (lf 10671595675) (lf 3195245) (lf 10671595675) (lf 10671595675)) (node (lf 95507501207548606221221916) (lf 9371873826633658515502) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 65426915254343) (lf 69826975260759))) (node (node (node (lf 1335435) (lf 139104127525053) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1144046257687216240) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744825) (lf 9371954901322555981888) (lf 141300197744825) (lf 141300197744825)) (lf 17114587295)) (node (node (lf 7527046286980976582794) (lf 9482770506747171700928) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702673) (lf 7600869292068403839004) (lf 11879702673) (lf 11879702673)) (node (lf 13893197963) (lf 1998964) (lf 13893197963) (lf 13893197963)) (lf 1108013067185733798)) (node (node (lf 10403094675) (lf 3211583) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 7600923344060025405484) (lf 135802505322663) (lf 135802505322663)) (lf 101553901283135817486237712) (lf 141303419117745)) (node (node (lf 103914386186381) (lf 3277173) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 9150422829054728552500) (lf 106115557138589) (lf 106115557138589)) (lf 66526963769417) (lf 136905775308983))) (node (node (node (lf 4764852231) (lf 141304358756543) (lf 4764852231) (lf 4764852231)) (node (lf 1351817) (lf 9371729694952907980816) (lf 1351817) (lf 1351817)) (node (lf 6778626121) (lf 9150512912042392404040) (lf 6778626121) (lf 6778626121)) (lf 141302345474209)) (node (node (lf 96216999387275) (lf 3350935) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289920813158069854226) (lf 8855355975473992138780) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1062970472298815690) (lf 68727060930637)) (node (node (lf 10537312403) (lf 3211591) (lf 10537312403) (lf 10537312403)) (node (lf 4228358203) (lf 9298276000423524368428) (lf 4228358203) (lf 4228358203)) (lf 114912724066449) (lf 16846348531)) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 7600959378354602573878) (lf 69823350956091) (lf 69823350956091)) (lf 2040025) (lf 70926621122649))) (node (node (node (lf 106507) (lf 70927023611969) (lf 106507) (lf 106507)) (node (lf 7315365933) (lf 7896107262643771342864) (lf 7315365933) (lf 7315365933)) (node (lf 12027736550504854511622) (lf 9150666036628746534988) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1925349)) (node (node (lf 7600842271574581174406) (lf 3195157) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447603) (lf 8264925058224903012382) (lf 103916265447603) (lf 103916265447603)) (lf 114912858267791) (lf 132507057823917)) (node (node (lf 14429905055) (lf 3277145) (lf 14429905055) (lf 14429905055)) (node (lf 1126003273486450842) (lf 8265006131814288850990) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1990867) (lf 16980582645)) (node (node (lf 14966579343) (lf 878307491996762156) (lf 14966579343) (lf 14966579343)) (node (lf 106115691405487) (lf 9298167919530025418806) (lf 106115691405487) (lf 106115691405487)) (lf 1826971) (lf 9187586568371679461560)))) (node (node (node (node (lf 155655) (lf 141304224768189) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 927851487487967304) (lf 12953329823) (lf 12953329823)) (node (lf 9371806279240076607646) (lf 8855337980866691924032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16980353181)) (node (node (lf 95117487743109) (lf 141304358969537) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243471) (lf 6715389547731715719196) (lf 4228243471) (lf 4228243471)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (lf 16443613413)) (node (node (lf 114909770817677) (lf 3195187) (lf 114909770817677) (lf 114909770817677)) (node (lf 65425170161715) (lf 7084333445201925619756) (lf 65425170161715) (lf 65425170161715)) (lf 53331750395977) (lf 1648386739695894574)) (node (node (lf 12550660251) (lf 3342701) (lf 12550660251) (lf 12550660251)) (node (lf 95509714816837451367415836) (lf 9371954891426951331886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16577667287) (lf 113039213253971786519593046))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 6420178585559972954128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 9372062987713613070400) (lf 106115557105825) (lf 106115557105825)) (lf 70925010280529)) (node (node (lf 17043571204103) (lf 9482761497348356702400) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174686381) (lf 7379562406379015110684) (lf 16174686381) (lf 16174686381)) (lf 7315529805) (lf 15638257865)) (node (node (lf 1466515) (lf 3350935) (lf 1466515) (lf 1466515)) (node (lf 4362543157) (lf 9150449846254446313516) (lf 4362543157) (lf 4362543157)) (lf 114912858317001) (lf 1153054011597390000)) (node (node (lf 121506840682637) (lf 3211639) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 7600959377255090946100) (lf 139100905971869) (lf 139100905971869)) (lf 1549304248486510664) (lf 140204310192311))) (node (node (node (lf 13355835527) (lf 1153061709118619838) (lf 13355835527) (lf 13355835527)) (node (lf 1515657) (lf 8264961079325340647440) (lf 1515657) (lf 1515657)) (node (lf 178127595175940) (lf 8855401035659521736776) (lf 178127595175940) (lf 178127595175940)) (lf 141302345375905)) (node (node (lf 113810124972175) (lf 3244301) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619585683) (lf 8265069172313467502620) (lf 102816619585683) (lf 102816619585683)) (lf 1062970472097464460) (lf 68726792233005)) (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 8254873651) (lf 7896026214343152943150) (lf 8254873651) (lf 8254873651)) (lf 132506252353737) (lf 16309182643)) (node (node (lf 10551960982613844549646) (lf 3211649) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 69823350956079) (lf 8265060179407863906358) (lf 69823350956079) (lf 69823350956079)) (lf 778267) (lf 136905775554793))) (node (node (node (lf 13624254603) (lf 70926889525345) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 8855355968876922372112) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023060679) (lf 9372062994310682837068) (lf 127008023060679) (lf 127008023060679)) (lf 1925351)) (node (node (lf 44531361898509) (lf 3326229) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460787) (lf 9371729702649489375262) (lf 134702859460787) (lf 134702859460787)) (lf 999913480378728646) (lf 9298240007368016167116)) (node (node (lf 1515669) (lf 3318163) (lf 1515669) (lf 1515669)) (node (lf 35738222026797) (lf 9371810776238875213870) (lf 35738222026797) (lf 35738222026797)) (lf 14564352149) (lf 16980549861)) (node (node (lf 18144022470673) (lf 878307492130979886) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115691307167) (lf 9372026953419035902006) (lf 106115691307167) (lf 106115691307167)) (lf 2056395) (lf 17114833147)))) (node (node (node (node (lf 1138821) (lf 141304224719085) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 1008916280780783688) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583841) (lf 9371864829330008408128) (lf 70922862583841) (lf 70922862583841)) (lf 15101321431)) (node (node (lf 112711552868493) (lf 141304224751841) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465417232550) (lf 8855211860285916020764) (lf 104465417232550) (lf 104465417232550)) (node (lf 972891882211819656) (lf 1310752) (lf 972891882211819656) (lf 972891882211819656)) (lf 974951)) (node (node (lf 6493974569610265067656) (lf 3326259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802505339063) (lf 9371729710346070769708) (lf 135802505339063) (lf 135802505339063)) (lf 53331750395921) (lf 8657969233)) (node (node (lf 18143888187405) (lf 3260783) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 9372080992216517935150) (lf 106115557187741) (lf 106115557187741)) (lf 14967038151) (lf 113039213253971785714155574))) (node (node (node (lf 172037) (lf 8658083935) (lf 172037) (lf 172037)) (node (lf 466993) (lf 8264916043329066860560) (lf 466993) (lf 466993)) (node (lf 9445602264933595545776) (lf 8265060189303468556360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 106390194929471084095537232)) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 8855301943827497320592) (lf 9298023790048298139676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315496973) (lf 16712081641)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (lf 123709085573321) (lf 7986913395)) (node (node (lf 121508719730837) (lf 3309943) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 8855401024664405458996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14564384969) (lf 9372063017957968232630))) (node (node (node (lf 9731907717) (lf 1148555360443547838) (lf 9731907717) (lf 9731907717)) (node (lf 1342104577880981514) (lf 8264979093723850162192) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 43435608825863) (lf 9371954905720602493000) (lf 43435608825863) (lf 43435608825863)) (lf 9445746397716005126304)) (node (node (lf 113811198697611) (lf 3162383) (lf 113811198697611) (lf 113811198697611)) (node (lf 8929043885775664726162) (lf 9371909845535072895004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 44535523106831) (lf 13429788193594314162220)) (node (node (lf 1302675) (lf 3211601) (lf 1302675) (lf 1302675)) (node (lf 103916399648923) (lf 9297978763947629002798) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609906966728) (lf 68727597867061)) (node (node (lf 12819112095) (lf 1008895936393117712) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 8855364996966898057270) (lf 69823216672799) (lf 69823216672799)) (lf 1827037) (lf 141303956299961))) (node (node (node (lf 24740957921293) (lf 70926621089857) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 8855364976076177129488) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 9150666037728258162766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1990891)) (node (node (lf 82209907429036952849072140) (lf 3522847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (lf 999912930287337614) (lf 9298226494919463764140)) (node (node (lf 1777825) (lf 3473761) (lf 1777825) (lf 1777825)) (node (lf 68723570860077) (lf 9371846805035894243374) (lf 68723570860077) (lf 68723570860077)) (lf 16443482261) (lf 2023543)) (node (node (lf 53328528793617) (lf 963870386754863158) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200551866551) (lf 8265006138411358617658) (lf 140200551866551) (lf 140200551866551)) (lf 6510321741) (lf 17114816699)))) (node (node (node (node (lf 1138823) (lf 141304224653501) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773776) (lf 1080987066810892384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 9150512907644345892928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14967038159)) (node (node (lf 112711552966797) (lf 141303956250817) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465350049934) (lf 8855220867485170778140) (lf 104465350049934) (lf 104465350049934)) (node (lf 1044953874766045320) (lf 1622086) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15638257863)) (node (node (lf 7674638256168252850312) (lf 3277117) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322675) (lf 7896026213243641315372) (lf 135802505322675) (lf 135802505322675)) (lf 62127843385361) (lf 141303419347153)) (node (node (lf 85837127663781805736230924) (lf 3482023) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 7084387492795500675124) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 140204444672215))) (node (node (node (lf 11074117765) (lf 141304358985975) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 7600842263873569800208) (lf 1368201) (lf 1368201)) (node (lf 9445602263833815416992) (lf 9371864833728054919240) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 141302345490641)) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32439150206995) (lf 8265042150715703230492) (lf 32439150206995) (lf 32439150206995)) (lf 130306960662733) (lf 16846266603)) (node (node (lf 1243022086335799314) (lf 3260741) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 16711688377) (lf 9371864818334892130348) (lf 16711688377) (lf 16711688377)) (lf 123709085573265) (lf 16577896691)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (lf 16711950553) (lf 2039929))) (node (node (node (lf 13490069641) (lf 70927023808625) (lf 13490069641) (lf 13490069641)) (node (lf 163831125213194) (lf 9298023783451228373008) (lf 163831125213194) (lf 163831125213194)) (node (lf 12027736550504854519879) (lf 8855401037858544992332) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 942181)) (node (node (lf 6420178585566483398790) (lf 3293455) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834773) (lf 9372062967922403770396) (lf 33538661834773) (lf 33538661834773)) (lf 100948774286038799349235726) (lf 139104127639725)) (node (node (lf 1499295) (lf 3342675) (lf 1499295) (lf 1499295)) (node (lf 855787295844221082) (lf 8855274920576303972398) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855446076609906933904) (lf 13724918087124272316468)) (node (node (lf 10671579279) (lf 1008895937198424092) (lf 10671579279) (lf 10671579279)) (node (lf 96114251527134608856891422) (lf 9298122883533751631926) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1810587) (lf 141303956185305))) (node (node (node (lf 81000833945388945089052676) (lf 116061638510497148659695680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 9150593946049359642640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973286983) (lf 8855446079352376918102) (lf 5973286983) (lf 5973286983)) (lf 1990819)) (node (node (lf 97316511015053) (lf 3326241) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 7896107270340352737310) (lf 134702859460773) (lf 134702859460773)) (lf 62127843434573) (lf 7583948847)) (node (node (lf 14563942549) (lf 3260771) (lf 14563942549) (lf 14563942549)) (node (lf 68723839311901) (lf 8265069182209072152622) (lf 68723839311901) (lf 68723839311901)) (lf 134154915823764) (lf 69827109511271)) (node (node (lf 53330676293661) (lf 864793393975787578) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015642808479) (lf 7600959380553625829434) (lf 105015642808479) (lf 105015642808479)) (lf 15101305037) (lf 70926889558077))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672121417788) (lf 90117) (lf 90117)) (node (lf 10805829789) (lf 900827140743299136) (lf 10805829789) (lf 10805829789)) (node (lf 9371810785588751548574) (lf 7600959383852160712768) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1810589)) (node (node (lf 95117487743115) (lf 141304359002305) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228243471) (lf 9372062961325334003728) (lf 4228243471) (lf 4228243471)) (node (lf 128107132035271) (lf 9372081019704308629600) (lf 128107132035271) (lf 128107132035271)) (lf 958565)) (node (node (lf 114910844559503) (lf 3309867) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002839869819446395028) (lf 9372026940224896368670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62128917192783) (lf 1648379043114500142)) (node (node (lf 10537361555) (lf 3244397) (lf 10537361555) (lf 10537361555)) (node (lf 95509714830349899919687724) (lf 9371909855430677545006) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 122610110881991) (lf 69826975260727))) (node (node (node (lf 1597579) (lf 9445872513900345131228) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 1144046259834699888) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 9298239982621621616704) (lf 141300197744817) (lf 141300197744817)) (lf 1843297)) (node (node (lf 7527046286980775231620) (lf 9482770506747171569856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 7896026204447548293148) (lf 16174686383) (lf 16174686383)) (node (lf 8634004080183119200394) (lf 2015350) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121098345)) (node (node (lf 12013707411) (lf 3244351) (lf 12013707411) (lf 12013707411)) (node (lf 16577454263) (lf 7896071249239915102252) (lf 16577454263) (lf 16577454263)) (lf 101553901350691461298487312) (lf 1153054011597586640)) (node (node (lf 88521223348365) (lf 3309941) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472885) (lf 9297996781644673400884) (lf 139101174472885) (lf 139101174472885)) (lf 12691900407449987498056) (lf 140204310421719))) (node (node (node (lf 9666409167489381498887) (lf 140204578889919) (lf 9666409167489381498887) (lf 9666409167489381498887)) (node (lf 1515697) (lf 7379508356586416799760) (lf 1515697) (lf 1515697)) (node (lf 178127595208776) (lf 9298086864632337252424) (lf 178127595208776) (lf 178127595208776)) (lf 141302345441489)) (node (node (lf 113809185431691) (lf 3424519) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357093109778) (lf 9298077833243826683932) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 990906280989769868) (lf 68727060930605)) (node (node (lf 1220755) (lf 3227975) (lf 1220755) (lf 1220755)) (node (lf 4094124083) (lf 9372062976718496792620) (lf 4094124083) (lf 4094124083)) (lf 132506252353741) (lf 16577880275)) (node (node (lf 34636831121423) (lf 3383707) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356211743) (lf 7896107283534492270646) (lf 35738356211743) (lf 35738356211743)) (lf 136904298930377) (lf 113643749955258445145505848))) (node (node (node (lf 122891) (lf 70926889590897) (lf 122891) (lf 122891)) (node (lf 7315234829) (lf 8265042144118633463824) (lf 7315234829) (lf 7315234829)) (node (lf 118211393167559) (lf 9298239989218691383372) (lf 118211393167559) (lf 118211393167559)) (lf 1990885)) (node (node (lf 7600842271574514024582) (lf 3227925) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025331) (lf 8855220868584682405918) (lf 134702591025331) (lf 134702591025331)) (lf 122609573945487) (lf 139104396091597)) (node (node (lf 963870386419810438) (lf 3293529) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1126004372998078618) (lf 8855301942174068244526) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1728659) (lf 139104933028021)) (node (node (lf 122608365592719) (lf 1080958479508570156) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691405471) (lf 9371954895824997842998) (lf 106115691405471) (lf 106115691405471)) (lf 1728715) (lf 9445854497302006923448)))) (node (node (node (node (lf 155659) (lf 139105067245805) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 963880282359513160) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 9298059838636526469184) (lf 1581121) (lf 1581121)) (lf 6510338135)) (node (node (lf 112709673787525) (lf 141304358904033) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015240155279) (lf 7084324429206577840156) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668971721) (lf 1146892) (lf 128107668971721) (lf 128107668971721)) (lf 16443547813)) (node (node (lf 114910844559501) (lf 3227955) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015777091763) (lf 7527055302971760164908) (lf 105015777091763) (lf 105015777091763)) (lf 62127843418185) (lf 1974385)) (node (node (lf 12550627467) (lf 3162479) (lf 12550627467) (lf 12550627467)) (node (lf 95509714830349899516968988) (lf 9298239972726016966702) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 14430134471) (lf 113039213253971786519593014))) (node (node (node (lf 1089541) (lf 2089087) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 6420241635954756255760) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728433) (lf 9372081002112122585152) (lf 141300197728433) (lf 141300197728433)) (lf 53332287299617)) (node (node (lf 43431850270727) (lf 3162371) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953460881) (lf 7600923335263932383260) (lf 12953460881) (lf 12953460881)) (lf 5436448781) (lf 16175145189)) (node (node (lf 1728659) (lf 3375425) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 9298023798844391161900) (lf 12416639157) (lf 12416639157)) (lf 123709085573325) (lf 1153054011328954544)) (node (node (lf 121508719763613) (lf 3228023) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905906333) (lf 7896107282434980642868) (lf 139100905906333) (lf 139100905906333)) (lf 12691900407449987498056) (lf 135805189939383))) (node (node (node (lf 1630343) (lf 9445881521099733975230) (lf 1630343) (lf 1630343)) (node (lf 1908921) (lf 8855256889685120040976) (lf 1908921) (lf 1908921)) (node (lf 178127595208708) (lf 8855446071655795523656) (lf 178127595208708) (lf 178127595208708)) (lf 9445746397716005191888)) (node (node (lf 113811198713999) (lf 3260685) (lf 113811198713999) (lf 113811198713999)) (node (lf 133603213631667) (lf 8855364982673246896156) (lf 133603213631667) (lf 133603213631667)) (lf 1062970472298815628) (lf 13429788193594314358860)) (node (node (lf 1482901) (lf 3424585) (lf 1482901) (lf 1482901)) (node (lf 105016045559987) (lf 8264961095818015064110) (lf 105016045559987) (lf 105016045559987)) (lf 123709085524113) (lf 2007157)) (node (node (lf 10551960982613777399822) (lf 3244417) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 8855355989767643299894) (lf 69823350956063) (lf 69823350956063)) (lf 1007691) (lf 136905775554777))) (node (node (node (lf 10403045515) (lf 70926889525313) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 9371864802941729341456) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489772093634) (lf 9372081008709192351820) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1990887)) (node (node (lf 44532435656719) (lf 3391773) (lf 44532435656719) (lf 44532435656719)) (node (lf 99517816152213) (lf 7896026205547059920926) (lf 99517816152213) (lf 99517816152213)) (lf 936862535504150670) (lf 9298240007368016167084)) (node (node (lf 1777813) (lf 3375457) (lf 1777813) (lf 1777813)) (node (lf 33539064504365) (lf 7527172397661583638574) (lf 33539064504365) (lf 33539064504365)) (lf 16443400341) (lf 16980549813)) (node (node (lf 35736342749213) (lf 918829992434565166) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117039) (lf 9298276005921082507318) (lf 140200686117039) (lf 140200686117039)) (lf 1663131) (lf 16980598971)))) (node (node (node (node (lf 1204357) (lf 141304224719069) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 1135017070347386952) (lf 12953329809) (lf 12953329809)) (node (lf 70922862567457) (lf 7896134310629814681664) (lf 70922862567457) (lf 70922862567457)) (lf 15101321423)) (node (node (lf 95118293049477) (lf 141304224751809) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768768655502) (lf 9297933718055750565916) (lf 96768768655502) (lf 96768768655502)) (node (lf 1044949476249747592) (lf 1458226) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 843847)) (node (node (lf 7674566190327676371080) (lf 3178813) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16577405111) (lf 6715425585324827770924) (lf 16577405111) (lf 16577405111)) (lf 62127843418129) (lf 70926084186193)) (node (node (lf 33537319477269) (lf 3285391) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472891) (lf 7896026217641687826484) (lf 139101174472891) (lf 139101174472891)) (lf 16577716439) (lf 113039213249465437307715638))) (node (node (node (lf 9463472261) (lf 8658083903) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 6862972500923845558288) (lf 1368229) (lf 1368229)) (node (lf 9445602264933595545760) (lf 8855355999663247949896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 106390194929471084095471648)) (node (node (lf 43433863667727) (lf 3227907) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 9371810766343270563868) (lf 1466419) (lf 1466419)) (lf 130306155323595) (lf 16175145161)) (node (node (lf 29139004465171) (lf 3178821) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515701) (lf 8855337969871575646252) (lf 1515701) (lf 1515701)) (lf 132505178595529) (lf 7852679219)) (node (node (lf 121508719730829) (lf 3342711) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 9150548929844295155764) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16711885015) (lf 9150697582724241866934))) (node (node (node (lf 1122437) (lf 2105473) (lf 1122437) (lf 1122437)) (node (lf 163831125229612) (lf 7600923328666862616592) (lf 163831125229612) (lf 163831125229612)) (node (lf 47833655336967) (lf 9298239987019668127816) (lf 47833655336967) (lf 47833655336967)) (lf 9445746397715736690848)) (node (node (lf 96217938911367) (lf 3211535) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929061900174174208146) (lf 8855446047466539712540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 6376005711) (lf 13429788191944442740780)) (node (node (lf 1499283) (lf 3244369) (lf 1499283) (lf 1499283)) (node (lf 138001394393267) (lf 9371765740242601426990) (lf 138001394393267) (lf 138001394393267)) (lf 8265082710607389065360) (lf 13724936103172250681444)) (node (node (lf 14966595743) (lf 1008913528579162128) (lf 14966595743) (lf 14966595743)) (node (lf 69823216607263) (lf 8265105215404137693238) (lf 69823216607263) (lf 69823216607263)) (lf 1810643) (lf 141303956283625))) (node (node (node (lf 42333143965709) (lf 70926620958785) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 9150512881256066826256) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925315)) (node (node (lf 82209907429036952849072136) (lf 3211553) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859493557) (lf 8855301933377975222302) (lf 134702859493557) (lf 134702859493557)) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 1777801) (lf 3162467) (lf 1777801) (lf 1777801)) (node (lf 68723570860061) (lf 8855355985369596788782) (lf 68723570860061) (lf 68723570860061)) (lf 134155184308434) (lf 69827109511283)) (node (node (lf 53330676293663) (lf 1008906383028650038) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911243935) (lf 8855301948771138011194) (lf 105015911243935) (lf 105015911243935)) (lf 8389402717) (lf 9372081034555501134010)))) (node (node (node (node (lf 1204359) (lf 141304224522429) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 1117015863829921888) (lf 1351843) (lf 1351843)) (node (lf 106115691421881) (lf 9298086860234290741312) (lf 106115691421881) (lf 106115691421881)) (lf 17114587351)) (node (node (lf 6346382602072256233604) (lf 141303956119745) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703057) (lf 9297942725255005323292) (lf 7583703057) (lf 7583703057)) (node (lf 13893214411) (lf 1704016) (lf 13893214411) (lf 13893214411)) (lf 16577781959)) (node (node (lf 7674638256168252833928) (lf 3309885) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388647) (lf 7084387488397454164012) (lf 12282388647) (lf 12282388647)) (lf 62128917192721) (lf 141303419347121)) (node (node (lf 103914654638235) (lf 3178869) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 7527109350565335220276) (lf 103916399599773) (lf 103916399599773)) (lf 53332287348809) (lf 140204444672183))) (node (node (node (lf 11074183301) (lf 141304358985919) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 8264925050528321617936) (lf 1908903) (lf 1908903)) (node (lf 1630403) (lf 7896134315027861192776) (lf 1630403) (lf 1630403)) (lf 123710025113761)) (node (node (lf 81605370723245044590043146) (lf 3293443) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 63225878454323) (lf 8855337961075482624028) (lf 63225878454323) (lf 63225878454323)) (lf 121510062301325) (lf 15906726091)) (node (node (lf 1243022085866012676) (lf 3293509) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2039993) (lf 8855364991469339918380) (lf 2039993) (lf 2039993)) (lf 132505178595473) (lf 16846332147)) (node (node (lf 8117414157133615939724) (lf 3219847) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356244535) (lf 8265006136212335362102) (lf 35738356244535) (lf 35738356244535)) (lf 1843417) (lf 70926621139061))) (node (node (node (lf 1646729) (lf 70927023808609) (lf 1646729) (lf 1646729)) (node (lf 163831125229578) (lf 9371810759746200797200) (lf 163831125229578) (lf 163831125229578)) (node (lf 12027664488512367419398) (lf 8855446073854818779212) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 942183)) (node (node (lf 7600770206283894702214) (lf 3326223) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299827) (lf 6715389548831227346974) (lf 64325524299827) (lf 64325524299827)) (lf 114912858300615) (lf 130307900154029)) (node (node (lf 1761439) (lf 3178841) (lf 1761439) (lf 1761439)) (node (lf 1126004373065261234) (lf 9297996778346138517550) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8855446076609772716176) (lf 13724936101522781798452)) (node (node (lf 12819095707) (lf 1008895937332641822) (lf 12819095707) (lf 12819095707)) (node (lf 96114251527134608856825886) (lf 9371909859828724056118) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1827027) (lf 9445854497302812360920))) (node (node (node (lf 81000834017446539126980612) (lf 116061638510497148122693696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877965025420) (lf 9298167898639304491024) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48933703852103) (lf 9150666047623862812768) (lf 48933703852103) (lf 48933703852103)) (lf 8929278100447367282850)) (node (node (lf 114908697059469) (lf 3162411) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460757) (lf 8265042151815214858270) (lf 134702859460757) (lf 134702859460757)) (lf 44535523155985) (lf 8523669583)) (node (node (lf 972878685320413320) (lf 3309923) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33538661785629) (lf 8855364992568851546158) (lf 33538661785629) (lf 33538661785629)) (lf 134155184259220) (lf 69827109511255)) (node (node (lf 53330676293649) (lf 900822190994817082) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833775) (lf 8855355991966666555450) (lf 140200551833775) (lf 140200551833775)) (lf 16980386013) (lf 70926889492541))))) (node (node (node (node (node (lf 155653) (lf 141304224768245) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 1008911880586788928) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751483038) (lf 7896107289032050409536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16980353229)) (node (node (lf 112709673787531) (lf 141304358969585) (lf 112709673787531) (lf 112709673787531)) (node (lf 516143) (lf 6420178592157042720796) (lf 516143) (lf 516143)) (node (lf 114912455614601) (lf 9298276037806919712880) (lf 114912455614601) (lf 114912455614601)) (lf 15906709733)) (node (node (lf 114908697043081) (lf 3326251) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 6715398563727063498796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53331750412305) (lf 1648386740366983214)) (node (node (lf 12550643867) (lf 3260781) (lf 12550643867) (lf 12550643867)) (node (lf 95509714830349899919687708) (lf 8855446057362144362542) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 135804250415303) (lf 65428660084791))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 7379400270195359711248) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 9372026958916594040896) (lf 141300197744801) (lf 141300197744801)) (lf 53332690018385)) (node (node (lf 7527046286980976582788) (lf 9482770506746634698944) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953460909) (lf 8264961085922410414108) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 2097280) (lf 1679437) (lf 1679437)) (lf 8121032777)) (node (node (lf 14161191059) (lf 3277119) (lf 14161191059) (lf 14161191059)) (node (lf 16577388711) (lf 8265006130714777223212) (lf 16577388711) (lf 16577388711)) (lf 101553901350691461298454544) (lf 1153054011597586608)) (node (node (lf 103914654638229) (lf 3342709) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 7379562419573154644020) (lf 139101174472861) (lf 139101174472861)) (lf 1549291054346977352) (lf 140204310323415))) (node (node (node (lf 1122439) (lf 140204310257855) (lf 1122439) (lf 1122439)) (node (lf 1450121) (lf 8264952072126085890064) (lf 1450121) (lf 1450121)) (node (lf 178125984563204) (lf 9371873840927309676616) (lf 178125984563204) (lf 178125984563204)) (lf 123709622460577)) (node (node (lf 113809185431687) (lf 3178765) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357227327506) (lf 9371864809538799108124) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 1062963875027697804) (lf 62129722466349)) (node (node (lf 10537312389) (lf 3260743) (lf 10537312389) (lf 10537312389)) (node (lf 4228341811) (lf 9371756733043346669614) (lf 4228341811) (lf 4228341811)) (lf 123709085556881) (lf 16577880243)) (node (node (lf 10551816850933027127310) (lf 3408255) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823350956087) (lf 8265042165009354391606) (lf 69823350956087) (lf 69823350956087)) (lf 16711950553) (lf 113643749955257345633878072))) (node (node (node (lf 9597722763) (lf 70926889590881) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 8855337954478412857360) (lf 59927477723149) (lf 59927477723149)) (node (lf 127007486189767) (lf 9372026965513663807564) (lf 127007486189767) (lf 127007486189767)) (lf 1876163)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 9150368773764572102686) (lf 103915996995749) (lf 103915996995749)) (lf 113813078204559) (lf 132507057627309)) (node (node (lf 1319061) (lf 3342681) (lf 1319061) (lf 1319061)) (node (lf 1548349) (lf 9150449847353957941294) (lf 1548349) (lf 1548349)) (lf 14430134419) (lf 16712114405)) (node (node (lf 8191210140627843104910) (lf 819750800632234030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117051) (lf 9150666024534118629430) (lf 140200686117051) (lf 140200686117051)) (lf 2056403) (lf 9445854496202495295672)))) (node (node (node (node (lf 1161938600137375748) (lf 139105067245757) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10805813393) (lf 963880284506996808) (lf 10805813393) (lf 10805813393)) (node (lf 35738356260897) (lf 9371846814931498893376) (lf 35738356260897) (lf 35738356260897)) (lf 6510338127)) (node (node (lf 95118293082253) (lf 141304358904001) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 7379472334386467536924) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013001) (lf 1163278) (lf 119311039013001) (lf 119311039013001)) (lf 1099008067021611172)) (node (node (lf 114909770817673) (lf 3277107) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416639155) (lf 7600842279266732589100) (lf 12416639155) (lf 12416639155)) (lf 44535388905489) (lf 8657969261)) (node (node (lf 6862900449933387776138) (lf 3211631) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187765) (lf 9372026949020989390894) (lf 106115557187765) (lf 106115557187765)) (lf 16577650899) (lf 113039213253971786519461942))) (node (node (node (lf 1409392645) (lf 8658083959) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 7084324422609508073488) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 7600977402648716738632) (lf 141300197728417) (lf 141300197728417)) (lf 70925010280481)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174817457) (lf 8265006121918684200988) (lf 16174817457) (lf 16174817457)) (lf 59928820162573) (lf 16712016101)) (node (node (lf 12013756563) (lf 3408193) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 9371810775139363586092) (lf 12953526455) (lf 12953526455)) (lf 132505178595533) (lf 9445818463007429755056)) (node (node (lf 103914386137229) (lf 3252619) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 8855355988668131672116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1549304248956297288) (lf 9372063017957968363734))) (node (node (node (lf 4899086345) (lf 1153061709118423230) (lf 4899086345) (lf 4899086345)) (node (lf 1908873) (lf 7084387473004291375120) (lf 1908873) (lf 1908873)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (lf 8302034753247350751392)) (node (node (lf 96217938911371) (lf 3293453) (lf 96217938911371) (lf 96217938911371)) (node (lf 6863008549520194945170) (lf 9150512887853136592924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1695823) (lf 13429788193594314358828)) (node (node (lf 12147990677) (lf 3359055) (lf 12147990677) (lf 12147990677)) (node (lf 105016045559963) (lf 8855256906177794457646) (lf 105016045559963) (lf 105016045559963)) (lf 132505178546321) (lf 68727597867123)) (node (node (lf 10805829787) (lf 3277185) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705567) (lf 9150503894947532996662) (lf 69823216705567) (lf 69823216705567)) (lf 1007643) (lf 136905775554745))) (node (node (node (lf 13624270987) (lf 70926889394241) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 7896134284241535614992) (lf 103915460010125) (lf 103915460010125)) (node (lf 7896134315035445444742) (lf 8855446074954330406990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892547)) (node (node (lf 44531361882121) (lf 3359007) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 7084387480700872769566) (lf 134702322573477) (lf 134702322573477)) (lf 999913480378728590) (lf 8855504637150434525356)) (node (node (lf 1319049) (lf 3408225) (lf 1319049) (lf 1319049)) (node (lf 68723570860085) (lf 7600959373956556062766) (lf 68723570860085) (lf 68723570860085)) (lf 16443482329) (lf 16443547829)) (node (node (lf 53328528793629) (lf 1008901984982138926) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200686117023) (lf 9372080996614564446262) (lf 140200686117023) (lf 140200686117023)) (lf 2056347) (lf 17114816755)))) (node (node (node (node (lf 1335429) (lf 141304224719037) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1008918477656555596) (lf 15100813457) (lf 15100813457)) (node (lf 96716463925156082222497824) (lf 8265069192104676802624) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 17114603743)) (node (node (lf 112710479093893) (lf 141304224686305) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465417232526) (lf 6862972507520915324956) (lf 104465417232526) (lf 104465417232526)) (node (lf 1044953874296258696) (lf 1540156) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7986798663)) (node (node (lf 7674638247921714299016) (lf 3195197) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 7084360466799689891884) (lf 105015642841255) (lf 105015642841255)) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 33537319477261) (lf 3309935) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 8264961099116549947444) (lf 103916399665325) (lf 103916399665325)) (lf 16577650887) (lf 140204444672243))) (node (node (node (lf 10000343173) (lf 8523800639) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 7084333429808762830864) (lf 1450151) (lf 1450151)) (node (lf 9445602264933595480224) (lf 9150503904843137646664) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 106390194929471083827036192)) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 32439284441139) (lf 7527172387765978988572) (lf 32439284441139) (lf 32439284441139)) (lf 114912724082829) (lf 16712016073)) (node (node (lf 10182836931262867980292) (lf 3195205) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 8855355984270085161004) (lf 16711622837) (lf 16711622837)) (lf 114912858284177) (lf 7986896947)) (node (node (lf 6936696433977169445004) (lf 3424633) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298010295745849426076) (lf 7896044233139708969014) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1777879) (lf 9372063017957162926262))) (node (node (node (lf 13490004101) (lf 70927023841401) (lf 13490004101) (lf 13490004101)) (node (lf 163830319906826) (lf 8265006115321614434320) (lf 163830319906826) (lf 163830319906826)) (node (lf 56630687948871) (lf 9372026963314640552008) (lf 56630687948871) (lf 56630687948871)) (lf 9445746396616225063072)) (node (node (lf 113811198697607) (lf 3244303) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 9298167905236374257692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 5436465167) (lf 132507057873101)) (node (node (lf 1761427) (lf 3260753) (lf 1761427) (lf 1761427)) (node (lf 105015911276699) (lf 7084387489496965791790) (lf 105015911276699) (lf 105015911276699)) (lf 8855378520966094717072) (lf 112434676557187077582389300)) (node (node (lf 105014166282383) (lf 864780749122306076) (lf 105014166282383) (lf 105014166282383)) (node (lf 96111964126363120197550110) (lf 8855401025763917086774) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810635) (lf 141303956283609))) (node (node (node (lf 42334217707533) (lf 70926084087873) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580074636) (lf 8265105194513416765456) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646665) (lf 9372026966613175435342) (lf 1646665) (lf 1646665)) (lf 1925283)) (node (node (lf 79724190736521) (lf 3277089) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 7527172388865490616350) (lf 134702591025301) (lf 134702591025301)) (lf 44535523156041) (lf 8523751527)) (node (node (lf 1777849) (lf 3195235) (lf 1777849) (lf 1777849)) (node (lf 35738221977645) (lf 9298077843139431333934) (lf 35738221977645) (lf 35738221977645)) (lf 120960776290452) (lf 66528440377431)) (node (node (lf 35736342732817) (lf 1080963977066709046) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866543) (lf 9298023806540972556346) (lf 140200551866543) (lf 140200551866543)) (lf 6510321693) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 139104664527069) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 9371909865326282195008) (lf 106115691421857) (lf 106115691421857)) (lf 17114587343)) (node (node (lf 7526974222789667537028) (lf 141303419248833) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 9371729701549977747484) (lf 11879702701) (lf 11879702701)) (node (lf 13758980235) (lf 1769560) (lf 13758980235) (lf 13758980235)) (lf 16577781927)) (node (node (lf 1204243) (lf 3326269) (lf 1204243) (lf 1204243)) (node (lf 16577388723) (lf 7379562415175108132908) (lf 16577388723) (lf 16577388723)) (lf 101553901350691461298487368) (lf 132507057660081)) (node (node (lf 86322065875085) (lf 3195253) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 8264979113515059462196) (lf 139100906021021) (lf 139100906021021)) (lf 66526963769431) (lf 136905775440087))) (node (node (node (lf 738671712145571973) (lf 141304358953183) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1450149) (lf 8855220860888101011472) (lf 1450149) (lf 1450149)) (node (lf 1663171) (lf 8265069196502723313736) (lf 1663171) (lf 1663171)) (lf 141302345474257)) (node (node (lf 81605370723245044590043142) (lf 3318163) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11289668611578937106450) (lf 9298059818845317169180) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 130306155323533) (lf 137454793089226)) (node (node (lf 10182836931262867980292) (lf 3342661) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 16443662547)) (node (node (lf 8117414155484147122316) (lf 3391869) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244527) (lf 8855301946572114755638) (lf 35738356244527) (lf 35738356244527)) (lf 16711885001) (lf 66528440393817))) (node (node (node (lf 1138699) (lf 70927023808577) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 12027736546106405347334) (lf 9298167931624653324364) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 194621209362532)) (node (node (lf 7600842263877932630150) (lf 3457297) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 7084324430306089467934) (lf 64324987412501) (lf 64324987412501)) (lf 114912858300559) (lf 139104396091621)) (node (node (lf 1761463) (lf 3211609) (lf 1761463) (lf 1761463)) (node (lf 9224227824150620029082) (lf 9371783754641110941742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1522279351986053138) (lf 13724936103172250566708)) (node (node (lf 105014032031887) (lf 878297596391964716) (lf 105014032031887) (lf 105014032031887)) (node (lf 96114251527134608588390430) (lf 8855446061760190873654) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1827019) (lf 9445854497302812360888))) (node (node (node (lf 81000834017453136398098442) (lf 141304359002361) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 9371954874934276915216) (lf 1433647) (lf 1433647)) (node (lf 5973352521) (lf 9298240000213807661152) (lf 5973352521) (lf 5973352521)) (lf 1876069)) (node (node (lf 114908697059465) (lf 3195179) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 8855355976573503766558) (lf 134702322458773) (lf 134702322458773)) (lf 53331750412361) (lf 8523472943)) (node (node (lf 2080612379) (lf 3342691) (lf 2080612379) (lf 2080612379)) (node (lf 68723570810925) (lf 9150512897748741242926) (lf 68723570810925) (lf 68723570810925)) (lf 134155184308372) (lf 69827109511223)) (node (node (lf 10625612834976808796176) (lf 900827140340645946) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551833759) (lf 9371864826031473524794) (lf 140200551833759) (lf 140200551833759)) (lf 15101304989) (lf 68727329366109))))) (node (node (node (node (node (lf 90119) (lf 141304224768237) (lf 90119) (lf 90119)) (node (lf 10805829777) (lf 927851485340483656) (lf 10805829777) (lf 10805829777)) (node (lf 9371810785588483047582) (lf 8265042170506912530496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14832738461)) (node (node (lf 86321394720901) (lf 141304358969569) (lf 86321394720901) (lf 86321394720901)) (node (lf 385039) (lf 7379409283991684235292) (lf 385039) (lf 385039)) (node (lf 128107668906183) (lf 9372063014101892137072) (lf 128107668906183) (lf 128107668906183)) (lf 16443580645)) (node (node (lf 97317584773261) (lf 3162419) (lf 97317584773261) (lf 97317584773261)) (node (lf 1499191) (lf 6862972516317008347180) (lf 1499191) (lf 1499191)) (lf 62127843434513) (lf 13503584177087937364014)) (node (node (lf 10671579275) (lf 3309933) (lf 10671579275) (lf 10671579275)) (node (lf 95509714830349899919622172) (lf 9150593962542034059310) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14564384967) (lf 69826975031351))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 7600761199080276983824) (lf 12148056197) (lf 12148056197)) (node (lf 141300197728441) (lf 9298276011418640646208) (lf 141300197728441) (lf 141300197728441)) (lf 53332555800657)) (node (node (lf 1171471) (lf 9482770504547611443392) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 8855256896282189807644) (lf 11879686289) (lf 11879686289)) (lf 5167996941) (lf 16175145191)) (node (node (lf 1269907) (lf 3326271) (lf 1269907) (lf 1269907)) (node (lf 8120639543) (lf 8855301941074556616748) (lf 8120639543) (lf 8120639543)) (lf 101553901350691461164236816) (lf 1085497268139327664)) (node (node (lf 103914654638221) (lf 3162487) (lf 103914654638221) (lf 103914654638221)) (node (lf 103915996946589) (lf 7527172400960118521908) (lf 103915996946589) (lf 103915996946589)) (lf 1549304248956297302) (lf 140204310323383))) (node (node (node (lf 1171591) (lf 1153061709118619870) (lf 1171591) (lf 1171591)) (node (lf 1908913) (lf 7896026197850478526480) (lf 1908913) (lf 1908913)) (node (lf 1459221259950292996) (lf 8265105225299742343240) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 141302345441441)) (node (node (lf 96217938927759) (lf 3195149) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816619602099) (lf 7896134290838605381660) (lf 102816619602099) (lf 102816619602099)) (lf 8707854109071898132620) (lf 68726792429645)) (node (node (lf 1286293) (lf 3293511) (lf 1286293) (lf 1286293)) (node (lf 3959840795) (lf 7600878309163263246382) (lf 3959840795) (lf 3959840795)) (lf 132505178579089) (lf 16846315699)) (node (node (lf 86441664369572614550798350) (lf 3178881) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738356146207) (lf 7896125297933001785398) (lf 35738356146207) (lf 35738356146207)) (lf 778333) (lf 141303956300021))) (node (node (node (lf 10403029131) (lf 70926889590849) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 8265060158517142978576) (lf 103915728511117) (lf 103915728511117)) (node (lf 113812943986823) (lf 9298276018015710412876) (lf 113812943986823) (lf 113812943986823)) (lf 1876131)) (node (node (lf 18143082831885) (lf 3293461) (lf 18143082831885) (lf 18143082831885)) (node (lf 103915996995733) (lf 9297942726354516951070) (lf 103915996995733) (lf 103915996995733)) (lf 122609439662223) (lf 139104127590573)) (node (node (lf 1220745) (lf 3539291) (lf 1220745) (lf 1220745)) (node (lf 35738222026805) (lf 9298023799943902789678) (lf 35738222026805) (lf 35738222026805)) (lf 16443449555) (lf 16712114357)) (node (node (lf 1318945) (lf 837765199141748782) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 9298239977124063477814) (lf 106115691372719) (lf 106115691372719)) (lf 1728667) (lf 8523849851)))) (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 1008916278633300040) (lf 15100813469) (lf 15100813469)) (node (lf 70922862583869) (lf 8855355995265201438784) (lf 70922862583869) (lf 70922862583869)) (lf 8523604047)) (node (node (lf 112710479126669) (lf 141304224751857) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780697969049742) (lf 7600833263271384809500) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1044953874766045382) (lf 1212436) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1892455)) (node (node (lf 114910844690577) (lf 3309875) (lf 114910844690577) (lf 114910844690577)) (node (lf 12819308727) (lf 8264925065921484406828) (lf 12819308727) (lf 12819308727)) (lf 62128917192781) (lf 7584194641)) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 9372062977818008420398) (lf 106115557187757) (lf 106115557187757)) (lf 135804653068487) (lf 113038991888536552793096246))) (node (node (node (lf 106501) (lf 70927023792191) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 7527046280379342618640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7121298999747529801888) (lf 7896125307828606435400) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70925010214945)) (node (node (lf 43432789811215) (lf 3195139) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 8855301932278463594524) (lf 16174686353) (lf 16174686353)) (lf 6241755149) (lf 15638241481)) (node (node (lf 14161436819) (lf 3440961) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 7896107278036934131756) (lf 16711622839) (lf 16711622839)) (lf 114912858316945) (lf 1990771)) (node (node (lf 121506572181645) (lf 3277175) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697964) (lf 8265105214304626065460) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15101272279) (lf 9372063017957968363702))) (node (node (node (lf 13490004103) (lf 1153061708849987774) (lf 13490004103) (lf 13490004103)) (node (lf 8560118009300832780424) (lf 7600896307069098344464) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 47834058006599) (lf 9298167929425630068808) (lf 47834058006599) (lf 47834058006599)) (lf 9445746397716005191840)) (node (node (lf 113810124955787) (lf 3326221) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 9298086840443081441308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 5436465223) (lf 13429734148748914294828)) (node (node (lf 12147925125) (lf 3178833) (lf 12147925125) (lf 12147925125)) (node (lf 138001528627387) (lf 9150404811357684154414) (lf 138001528627387) (lf 138001528627387)) (lf 132506252353681) (lf 66528306159669)) (node (node (lf 10805829775) (lf 819744752043212816) (lf 10805829775) (lf 10805829775)) (node (lf 34638307647519) (lf 9371864823832450269238) (lf 34638307647519) (lf 34638307647519)) (lf 104576584825608356753915930) (lf 141303956299993))) (node (node (node (lf 1155085) (lf 70926621089889) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 8265069165716397735952) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486430125394151096454) (lf 9150593980134220103758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892515)) (node (node (lf 44532435656717) (lf 3440927) (lf 44532435656717) (lf 44532435656717)) (node (lf 134702322573461) (lf 7379562407478526738462) (lf 134702322573461) (lf 134702322573461)) (lf 999913480378695822) (lf 9298240007368015970476)) (node (node (lf 1515681) (lf 3440993) (lf 1515681) (lf 1515681)) (node (lf 33539064438813) (lf 8265042160611307880494) (lf 33539064438813) (lf 33539064438813)) (lf 16443449493) (lf 9298276040563618513076)) (node (node (lf 35736342749201) (lf 1144009973803499566) (lf 35736342749201) (lf 35736342749201)) (node (lf 105015911309487) (lf 7379562422871689527354) (lf 105015911309487) (lf 105015911309487)) (lf 9224371956932425629850) (lf 17114816747)))) (node (node (node (node (lf 1597573) (lf 141304224653533) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 1008919577168183374) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241696) (lf 8855365002464456196160) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15101321375)) (node (node (lf 112711552835717) (lf 141303956250849) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780697969049742) (lf 8264925057125391384604) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8560262142083443769480) (lf 1556542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577798375)) (node (node (lf 7674638256168252850316) (lf 3244349) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292339) (lf 7084369473998944649260) (lf 12819292339) (lf 12819292339)) (lf 53331750363153) (lf 132507057856721)) (node (node (lf 33537050976269) (lf 3342703) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 8855256909476329340980) (lf 103916399665309) (lf 103916399665309)) (lf 9076798002144061571270) (lf 140204444672231))) (node (node (node (lf 10000375941) (lf 115457138711704186634616894) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 7379481334988652527632) (lf 1515687) (lf 1515687)) (node (lf 9445602264933327044768) (lf 9298077857433082495048) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 106390194929469984315408416)) (node (node (lf 81605370651179753903570950) (lf 3260675) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 63225610018867) (lf 7600959364060951412764) (lf 63225610018867) (lf 63225610018867)) (lf 130305886871693) (lf 9150666052579048063176)) (node (node (lf 1243008891726479364) (lf 3227973) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 9150503889449974857772) (lf 1581241) (lf 1581241)) (lf 132506252353743) (lf 7718199347)) (node (node (lf 8117288054694580748428) (lf 3449251) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9298023808193998979228) (lf 8264979114614571089974) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101272265) (lf 9372058511608756486326))) (node (node (node (lf 1187977) (lf 70927023841377) (lf 1187977) (lf 1187977)) (node (lf 1342104577880981514) (lf 8855301925681393827856) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 47834057990151) (lf 8855365009061525962828) (lf 47834057990151) (lf 47834057990151)) (lf 843877)) (node (node (lf 113811198828687) (lf 3260687) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 9298239962830412316700) (lf 1482805) (lf 1482805)) (lf 5302181903) (lf 132507057873069)) (node (node (lf 1302663) (lf 3293521) (lf 1302663) (lf 1302663)) (node (lf 138001528610995) (lf 8264979110216524578862) (lf 138001528610995) (lf 138001528610995)) (lf 8855446076609906966672) (lf 13724936103172250681396)) (node (node (lf 122606352326799) (lf 900827138327379996) (lf 122606352326799) (lf 122606352326799)) (node (lf 96114251527134608856891438) (lf 9150548930943806783542) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 2056413) (lf 141303956283577))) (node (node (node (lf 80999653353768227677749252) (lf 116061638510497148659695712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877965025444) (lf 8855446040869469945872) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436416071) (lf 9372062995410194464846) (lf 5436416071) (lf 5436416071)) (lf 1990851)) (node (node (lf 88520417992845) (lf 3293473) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 7600959365160463040542) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412365) (lf 8523751503)) (node (node (lf 12416458901) (lf 3228003) (lf 12416458901) (lf 12416458901)) (node (lf 35738221977629) (lf 9371864819434403758126) (lf 35738221977629) (lf 35738221977629)) (lf 1098999269854691476) (lf 66528440377399)) (node (node (lf 53328528777233) (lf 1116992774085738550) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866527) (lf 9371810782835944980538) (lf 140200551866527) (lf 140200551866527)) (lf 1843421) (lf 70926889558125)))) (node (node (node (node (lf 1204363) (lf 139104664527037) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1117024659922944112) (lf 1466531) (lf 1466531)) (node (lf 141300197744829) (lf 8855446067257749012544) (lf 141300197744829) (lf 141300197744829)) (lf 14966972575)) (node (node (lf 7527046280383705464964) (lf 9482770506747171700960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 6862999529118679597084) (lf 12953460911) (lf 12953460911)) (node (lf 15772278987) (lf 1933420) (lf 15772278987) (lf 15772278987)) (lf 15503777959)) (node (node (lf 3422724115) (lf 3162431) (lf 3422724115) (lf 3422724115)) (node (lf 12819292327) (lf 7527136367765052981292) (lf 12819292327) (lf 12819292327)) (lf 101553310987325458780586000) (lf 141303419314385)) (node (node (lf 103914386186389) (lf 3228021) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138605) (lf 8855274923874838855732) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882121) (lf 136905775440055))) (node (node (node (lf 1105927) (lf 141304358953151) (lf 1105927) (lf 1105927)) (node (lf 1515685) (lf 9150368766067990708240) (lf 1515685) (lf 1515685)) (node (lf 1728707) (lf 8855365006862502707272) (lf 1728707) (lf 1728707)) (lf 123709890896033)) (node (node (lf 81605370723245044522893318) (lf 3326211) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11289920815357227335731) (lf 7600977378459460927516) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 130306960629901) (lf 1941613)) (node (node (lf 1243022086335799300) (lf 3162439) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 34638710399027) (lf 9372026947921477763116) (lf 34638710399027) (lf 34638710399027)) (lf 132505178579145) (lf 16443662515)) (node (node (lf 8117414157133615890572) (lf 3416479) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356244511) (lf 9298023804341949300790) (lf 35738356244511) (lf 35738356244511)) (lf 1777865) (lf 70926621139033))) (node (node (node (lf 1006739467) (lf 70927023743073) (lf 1006739467) (lf 1006739467)) (node (lf 4094009357) (lf 7600959357463881646096) (lf 4094009357) (lf 4094009357)) (node (lf 12027736550504451858438) (lf 9371954907919625748556) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1892581)) (node (node (lf 7600842271574581174410) (lf 3178773) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299797) (lf 7084333437505344225310) (lf 64325524299797) (lf 64325524299797)) (lf 122609573945543) (lf 132507057823949)) (node (node (lf 12282224787) (lf 3227993) (lf 12282224787) (lf 12282224787)) (node (lf 1126004373065261210) (lf 7600923345159537033262) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1761491) (lf 16980549875)) (node (node (lf 12819095695) (lf 864785697394393132) (lf 12819095695) (lf 12819095695)) (node (lf 96114251522628260181950494) (lf 9150593966940080570422) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2056415) (lf 9445854497302812229816))) (node (node (node (lf 81000834017453136196747268) (lf 141304359002353) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 401455) (lf 9298239956233342550032) (lf 401455) (lf 401455)) (node (lf 99135754527527676485877768) (lf 9372026976508780085344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7852630117)) (node (node (lf 97317584773263) (lf 3244331) (lf 97317584773263) (lf 97317584773263)) (node (lf 6936804533563976614036) (lf 8855364983772758523934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 62127843434569) (lf 1648386740367179854)) (node (node (lf 3959676955) (lf 3178861) (lf 3959676955) (lf 3959676955)) (node (lf 68723570810909) (lf 9298086850338686091310) (lf 68723570810909) (lf 68723570810909)) (lf 1761367) (lf 66528440148023)) (node (node (lf 10625756967207516225564) (lf 1008908582051905594) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140200551768223) (lf 9372026955618059157562) (lf 140200551768223) (lf 140200551768223)) (lf 1810637) (lf 68727329366077))))))
set_option maxRecDepth 524288 in
private def p477589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc3b7486186320b3a10fc21f025a061416943f199260fc4168485d90ba321c4308c7a90bb21cc42e8c7e947b070406f8c8d1c7628f40598a709c7702bc0568b7a9c7316dc298864a947f070406f8c8d1c7229cc0598a3e9c7302b40578b7c9c6f270c4764e358146322a719c9071372244a05bc1c103be07446468c9100be039c05b46a1845a1a82718c06104b138be184878a9c5b0a9421c4cf799ee3232097c12d025e17ba715c33d1bb538a610f873f0cf5338e67188fa9c4f269c456895b0b45389605c88d3116223f412a4e2391822442710c57f0f7216aa671c8ad19c5387e20f8c969c3b1edc4994e1b9306267e4d6899e9c33230446d4e179aaa1d6270acc8b191a019404d4d5f9abe241a709c8b5133e1d4a708c8c11209383e344881f05f61dba705ce0b17b9383623e8db89c171e6c63d4e098c2a37021f8c3f105a5381e15487269c0b23f4701c9bb131938063e3873905f620543b74dff843e324a6e3cdc7192537f647e8dfb937624826a3c82d18fd06760ce8c8a8fbf325c6a38c928fb71f6c12587de9bc30d3c4078de09bf322c44ae85ac9bef087c6674df581b632326aac93913262682091c12319251ca610f873f1aa91c8e39482470e451ede45689068e8b1d143db4df392221d5446089a49be320d43c94def926a22c44ae85a89bdb269c4dc89329bd726b44854de9835a322a46bc8d71bcf264c4924de58006098412c498591722612480c8b91201378e48589ad11fd163e2c781dd0bdd37863a086b90fe5377e2c78c8c9bbb098c12a458f80921a6c21d858f09ce11ca6edc2851ad506960d28c9099d3087c6744dd9868609626ebc2630d9d3756002873305b60b026e9c26304b1374664983191a8d373e142825a85cf087c091874505ce0b426e6c7390f8e1eba6e5c7ff05b61d6a6e4c123043e0b9c169835106a617ba6e3c43b00ca01246764dc5850602fa6e1c0f7191937062fc864a9b7f20ac41f8c97099e33026dec7fb1b7709843694db98d06110a6dbc7310f7a1e226dac7311a4635344d44d238e62348a6d9c70f0dfd0386001825481bf037c00c80e0919b25a44664d29867e34a26d8c25f04a936be47d89b912fd36b63148dab8e2614726d4c6930e1e1c0a6d2cda5193d369e45e89629b4b1ae433d4da383be325a6d0c285192d22964528ca49b3f229c6524d5b9ab6250a6cec06501ee068c04e4d9b99fe25d26ccc9b9127d25564c98954824b0ab41274121824a04842f74ced843e33b23e5c7cb1939365e3de87310b52256c4ae88ad1162269c4ce87890cae1d626cac5a9127e26e44ad4d93928e197445e897a9b2319744b988ad13361d4a6c7c62b0b49363664a82e71925362e349845c82d705ac64e4d898b2a32626c3c8c112c935c66b8825a9b0b14ec08c4d838d6614cc24b4d8191aa35fe4d689429afb1e246ae87089af702e46bcc7051aef23644b489949aeb1d146494d738d9e1b2c12e87f5076d35c61a18c949adf1fd43a94d6d868634a26a2c21f024635126b5c00304b535a619e825a8f6f0c643db4d678c5616b26b2c7b7194534a60028d289ac7256c2d44d6193361d6a6afc9b9133535764d58d5b935a263a694c7331a51051e0a38c8e9ab31cc43ad4d579926355609182e706960b4a6a9c53b193535463fd88789a9f1cc46a6c67f1a9722c44ba865c9a9326ec4844d478246087c173834b059905360a68c8e9a8b1d1416a4d4384b235064628d3f937223ea69ec287161134e669c89029a770d0c6854d39817234de45e88d89a6b0a1c3814d3385b204ea698c25d04b134be1418063017d34b619f82be9a57196432b85810f2534a616d82c29a4f0a9c08a4d259376234a691c7bd0f1d348623d84d108b9012e0258c989a3f26ec47e4d178cb20edc1d982d7067a0d2c68b4d1d8cb204fe1a182c2827304fc00281389a37109464844ef8f9e328a275c4eb0bba13ba68cc0471919345e1618c929a2b0b7409d48bf918222fa689c6150ca1343e687893e9a230abc08a4d0f9372253a638cc711a1e31bc4388c149a1f21bc43a8c1898e331c46368873182d34361668c929a17097c12c4d09935e341e4c98944880f101c64b4d05850e3232681cd030a32146c61e4d0394de145452f417982f2323a680c8fd19ff26ec4a04b0585c60bb41274adb960a2c4c56d83c7071a2c5a67ec25d04e609640308c8a99f7103c3fc838299f30d141624cf788ea13342bf844f193210ec024846c99eb00bc66984b119e724f403f88cf9182233a678c6890e3220443754cef832204da676c123005133ae38c8c9e99d31d1433d4ce788ea1a6c21d802f19a6327c6728ca10d0632ea672c7390d1219ea671c93308853386015844899bf195c2244cdd8062112266dc2d902691e363c6865b0f21336664f88191929335e34a84d119ab010422e4cd3805e12c4340844699a319643694ccf85de048c1684ccd862e04a40b14ccb8d0633262558442998f0a141a0825f04a533163878ca6998703ec2ab4cc1850a1c2265fc7330cb932f623a8442997711d42244cb98092138406e4cb7881a070c1ed4cb5808e0404659c1cf01b532c619e833f19260c7409482d4995f0984656c2850682094a040c265032e01f603e8003010132ae07280fb021232346488289017b070c05dc0bb000e02f2654c0fb1915329e34084a90d95) (ReplayFast.packedGroup 6 0x141c45a8d0593061b3a681c0970112005c32f800f08de32643708555193611dc2678c2d14be144c61f45d3884a327c34486e10af215542d78c9b08ee2dd42e98a630a0e312a5bacd03187d174e28184f7186510962af85d30b5e154c64d84770849174e64e857508f217dc2a98c9b084b12a46188c2d0a0a29721c7c67d0cbe00dc019802b002e003c23a86af089224cc456898b1caa174c0448097071e16c47278e4d092a126434487691cce10942ab44738f7e16a2212c089006e00cc008800f084a09f406e8d04884b0aa4392870b084a228c41587010d221654651442585521c94385859519461a443808835192e1094210817a871f174c04b8089006e395433e802b08ea112449988ad131624fc35786630cbe00e401980170022003c1c78e6716ea155c239870b0dc20aa464c868d0e4a33543498769191a037406d827d0e0220ac3d688a319460fa441a8c96871f174c12e80371caa19f40158475089224dc45a8983126622b44c588fb0d5e198c01c8033002a004c7288c9f0d1a1da43b68e731cee399472d8ca511520e3c20f82d3192e324c142834504a5396e2668e550cfa198c32f870d0d9e12a464d8e5b0902326434986ff105620b473cc7ad1945396e26686af092a396c270882b191a0a1c3824e65993e097433e8c951cca39d46524e778b6e14c424c4e658072399273ac70d0ff61b32739c5331c0d399645482a504ed395e3d98ca28ba700dc357865f0066005c00785d30bfe39942948e571ce3157c2d885749cdf0b4c6494e658d5e00cc2df84989cb31a4432e45d3806e3954357865f0066005c0078e590ba62dd272ac5bd0eca15e25bac493093216c423945d3806e2dd42e94cd58d2633526b8c47319312dd672a800f002e00cc01b865f0d5e39647338b7504fa19f40158475089224cc45688fb0cc600446b8833d0fe20fd412d8063191a330c07d82a31cca036c148862104561ecc4284d718eda1da4415800f002e00cc01b865f0d5e39647338b7504fa19f40158475089224cc456898b11f622ac3318c8f002a004c1698c93023e35c42398c991cd23234661870b0d261c02734c04100c600326b8c0370abe16c473285751986180c64683b500c635c272ac00f002e00cc01b865f0d5e3964733867d005611d422489351162257449988ad12e600540098e551cd215fc2d88e4f1cca327424c87690aae227c0848ca5192218b42d24e698cfa198c32f84730f5a326465186951cd21db41698e6d992639ae39a865c9cd319f465087310cb9399e2fb85b70aea12542af84729cab39645ba86af0cc6197c0198e5519461eb43d785b11cca08ac1f784990aae330c15082969cab395472c86af006e00cc00b800f1cce393c7328769113e20b46524e678d5e197c72b4e65806e00cc008855f0b6215d424c86030a9a028272acb750d5e198c32f80370066004472a8ca30f5a1ebc2af85b104560fbc2ba84990c06028415080fb052d395672c8b7504fa19f40158475089224cc456898b0d5e197c01b803300221a4472a855f0b62393c2ba84990d121da43018c9f01421534380889f0e1a32921f9c3f3192d335626b8cd49cc720b43844e6188160f5a1f0c3e1192d396601986af1c9a13345ba827d0cfa00ac23a8449126622b44c589730cc6197c01b8e591946398441587090d2632642df857909321d9427087b307f608ac14c4e618d5e3934331865f1cb616f43d64e59899a19f434887090e061974415882d0e161cc472d8ca5194216f42db8769113d2dd601980370cfa00ac23a8449126622b44c58b751cb216fc72d4e5f861a0c6c1274e5d8d221c3c69a4e5b8d5e393426686630cbe12542bc84990ed21d9427085330a621eb4646889f19460a1c652882d0d221c2272ccb7500221abc01b80331cb2157c2d88e4f0aea327424c86890ed21d9430185f7193e02842a680fb0212227c6468c91194a0a1c386862d17093966357865f1cab00cc00b800f1cad2dd6357865f0066005c0078b751caa395e23985bf0929395635780391ca21a343b687690022327c33e802b08ea112449988ad11f600dc019855f0b6215d424c8603014203ec6468063050e096c12a833d04c2394e1da8c9496eb1abc0198b751c9b118c2d8849496eb133435780391ca21a343b287690022327c415867d005611d42248933115a262c49f88fb115600dc6478033001e39342df849909c2323414380630e0a095436186c516e9393635784751932124c29a8e4c9087328c4218c969ca300dc34485d38b7e15e22bec18f026d15e62be85d30af1393e2af85b10af139362668e4b191a03643498cc11b45392e331865f0082018c22e800d0d2a047c724cca319260c743d941ad8ac604842bd40a3805600c405181ad191d03864b98977115a22d449988ff01c21122383c6930e161c6472287069c8f16142af85729af735ec2e985d50af212042764d7b8afa15ec24085e309d91bce03182871af506fe64a82731915045e08b8245022506d60df85d903691bbe37986610ddd1066009801f0135105e20b82310831034e06980cd0051011e023806500510b3618b82cc8f6b19a433887ac8f631ec433587b49c8b133c64d44c98c9215642a9871909911a6e34d8ca29baf1a042588dd69c87133434984589c83126c30e85ee9c7f05940b4842e9c7b175c2e8884c9c77)) (q (ReplayFast.packedGroup 6 0x11bc64c828f193611dc04584cf08491c1e2ed857a8c8f17dc6894425994a326c61684a9193e1a142128711187d1096157872a81ef19f4015838f002e197c007846f19320a3c64d8477089224e445c88e5126a22c44a88933115a24fc0998037191e00e421280e5010e022c3838ab7185a12a464f8689194215e4323870b0dba1494621869319aa1174646800901ee32440fc8c03027622643a88c408c8f30b461f86ef0a1e206461e8c950c8e064c6484707871e005c32f800f08de32641478e44884b0e3c00b865f001e11bc64c828f193611dc2128707099e29b2383c707194600440998315006e15e43b28a8c8e0f10941c780170cbe003c2378c99051e326c23b80370e0e15e43e78a6d8b762dd23e7c00f002e1ebe23784cf19311c1e0078011071e005c32f846f193219f4015828f193611dc2248933115a24fc66b8c8d01ba09f44c58689193e11562678da8884b19f4015838f002e197c007846f19320a3c64d8477089224cc456898b127e004435584251946335c64680dd01b609f415184550d121c9a22ac6ab00721a3438388351b45109601b84250eca1f3c2bc44258cfa00ac1c780170cbe003c2378c99051e326c23b8449126622b44c58663084a29b43d74425802204cc18a8a8d00721b74355867d00560e3c00b865f001e11bc64c828f193611dc2248933115a262c33184250dbe29b43d685af11460ab439344258cfa00ac1c780170cbe003c2378c99051e326c23b8449126622b44c58663006e2afc3448c9f095210946168c2f0f5a11546df4abf8d5600e4019868d0e360c4c192824e951b19f4015838f002e197c007846f19320a3c64d8477089224cc456898b0cc600dc2ba855f0f5a29b63498dbe862b180c2ff80a0851f00ac33e838f002e197c007846f19320a3c5468abd126a22c44ae85d30cc600dc01983150aaa15642ff86230c86192464e857508f2157c2d2858119461ecc189817a862b00ac33e838f002e197c007846f19320a3c5468abd126622b44c580110e161a4c18a80dd191a135c69a43158cfa0e3c00b865f001e11bc64c8a8d0d2600ac1478abd126622b44b9865d0e421c2c536898b062a174c008827d0e061c0426b882b191a036c55f854311460fa464b8291106a08ac561cdcd19452afe415802b0cfa0e3c00b865f001e11bc64c828f151a2af449a88b112ba29b43448c9f0ba6198c01b8553084a188c32187ad1caa327465184790ee616aa55ec44b0892129423c85530c863272546ca6d0d12327c3b68687062a0a3c099838f0cfa00ac6528a8d0ab2154c2528095089624dc45a89830e4a0ab455dc3b7152736f464a4a8f876e3252546c38f002e197c007846f193219f401b80110bee16ec64e857508f233842ed89330c9e22b449f8cb519aa3232536c28f071e29b401c85590aa61aac25e868c94db00dc2134719863e0c3c12746c98e1a1b2a18ac28f071e00dc01c86010ed21b742bc857b0aaa156432185e5097a208a147c133071e005c32f800f08de326401b80390066021c045810b01f6042418a854f051e1da4213c5bb0af10f8e399811f05ba1d6c6af82c2851f32446468c8f0dde0a3c1f18c950d92190c213817a8d931bbc64f8c8d194a135c3868c5716761b2463943e38dde327c0c983e3194a1fec56b8a930d8a2b0a1f1c643193a11e426b8ab6851f327c647828f076e32540c983e3194a190c64e8479151a2af43618aba87c71fec2098ab0851f327c646876d194215e434686430476092c652830506061fdc1d9834b051e325c141841116cd0c561c780170cbe003c2378c9901f6323402081091922022c04380e50ba604cc01b8c8f0072154438586dd14da064c64a8a8f0d121c6465284d7062a0edc1d983e3192e104460a8c1b10ca30621f1c6630cbe0d2c18186f3065620ac41683b58f5e328a18ac38f0116154454780370d121c640848c91191e005401c80170cbe003c2378c990266174c04380fb191a29b40c98c950dba1aac08586630066004c1f183b50662093c21b8303062a0b521f1c109021600dc01c80330026003c1f14a8f8212324401b8c8f00720e3c00b865f001e11bc64c81330ba6021c04580fb191a29b40c98c950aa21b74355810b0066004c346876d076a0edc54783e3866e0f8c0bd4a8f8e1603ec646841f192e1a4c26b8289195635dc38143e38b6a093c21b831f07c6058a536c5510dba135c53643e587ca325a536cacd15922afc5478acf0d92219464f871919491b7635587690dba1a322e9c0370eca17042bc4133871e005c32f800f08de326433e80390056097404480971a06327c7268c9b0aaa1aac3468765071e340c01c8089012e003c015867d002e197c2378c9904ba327c7268c9b0aaa1aac34687690aa600dc2e980930266394472d889d0c9239546098c91158e07d45364e5b8112025c2a98037194a17dc2dd8c9d0aea11e42ed8c410c9e219c10b8c029ca339446214e558cc6197c44586430f5a32742c08ca282670e3c68180390112025c007802b0cfa005c32f846f1932097464f8e4d19361554355868d0eda1da41548553012609dc0998e5188f2290e2dd8c9c826700dc647802b089224cc45688ab11f639546468e691ca2290c0998a249cab004400780dd04fa1c94129889d067a0ec2728c06301620952726c477095211246168a5d126e) (q (ReplayFast.packedGroup 6 0x112449988ad120e1614649893f0d0a036c01c803300220c6c186831d049e328c1358cd7191a03e418a857b0bb6178c2744585823e1ccc16e82c08a7716146514097806e03dc34485790b6a025a168c8c111d1025e29d8013002a00dc647866301ee1a2465088b901b613341c7867d0cbe00ac00b800f08e2326445884771936174c3d98ca3012e1a5439888b905a2324c08f816303be323409d804111be239c4dc88bd120e24fc4d182c108c21dfc3ac453b8026005401b8c8f0cc603dc3448ca1117215e406d84cd071e19f432f802b002e003c64b876d08e23264458847719362afc04bcac705aa03dc25e80370d1215e406d838f007200442dd8333060a09cc1cb8399014214ec04b4ac7806e00e41998302957f004c00a88b900560b44649811f0e6617043d98ca306122aee16088d9920e22b446f813a91730b5c16e83b69163112449c88b9134223944538a8d0cb61a543ac8ca30f721eca453c00902751db607b8689006e16d42bc4097812e1bba2cac44914da390a213c31d1925025e04480970ab510861fe884b0bda079220fc93308950c4e2bf816281ef00e435680f7193e036c266867d0cc600dc00a80130626109421388a709c216542c38c8d194615e434887690eda0b446498e6b12ea22c44c684210a760a1c20f44218cfa0c4c453859519461a4421380150cc6004c01b85870af21db41688c931cd625d4458898d01ee157c2ba84bb0ed21a1c21280390d5a036c266838f0cbe00cc008800f062a156c154870b0e4a1bfc381882b106a09f44518c97045e108412748a7862615fc06d84cd0cfa00ac64c8693113e11e4099489f88921eb65368458884f0574189441f8e061c24386882b07cf227c652431380721ab407b838f0cfa198c32f8037191e00cc0158017002a004c008800f08e23264349841f07ce262c4c688ad1162237c49988fd12ea112c22484a508f232742138c93023e32fc7358ca119461a1c3d98313064a093c2dd81370ab6063c15480a0884f109c186831b0cc605642dd855b0d561a34127876d05460b4c06c833d191a191e143806304b5109e33182d10b761db42ad86ab0d190f9e20f865f001e0e3c00b847119321a4c64f80390d5a036c2668663006e00cc00980110c8e323446c87030e121c2c386882b194a1eb46518835192e077c06c816305161c641f38687084e229a46cc00f002209f406c81df1b41191e143865f001e0e3c00b8471193200ac33e80db099a1a4c0208a8d08f2327405388b5083e327c01c86ad01ee00dc38187090e161c34549882b194a12d4295889f09e21da4383441f8cbe003c1c7801708e232643498c9f00721ab407b80db099a19f433180370a5e14ec07d8539191a22d41438abb0f5a328c32387030e121c3441a8ca5192e227c4538769083e15ec2f288288c8f022407d8c8d010e003c4c68995116222f44ba88d91956191c64b81c1199a39b255dc08901f6323414380db0cbe003c1c7801708e222d408580870a5e326434984cd006e00e401980131056187438484f1132a178c45e857b11b21a1c6558647192e070438c81628d5b1d94356868c95271c2c386855b0c863292546c44908ba29b66cc8932916b17442ea84f08f9f1edc46f47af84ba1de6143806304a9191e00880a1050e039405d435799260d5c64b43b785a2324a07bcc9b01ee197c007838f002e11dc64c847108fa04ce2da8c9c81ef036c147802b0cfa327c64d84a9089624cc456898b071e197c01b8017001e03dc64c84710abe109461881330c8e1de464e85790aea18ac31486870ed21db43018c91194a30dc5d38ab506fe325421688a91c0e0eda3bcc82b099a161465186dd8d2236ca323c4a9026630d4212855f0cfa112c49988ad12e630e4323858519461de43b9865c8c8f30c461c8c3510b6329464e85790aea18ac3b4876d0c06324461b88a3174e2ad4216837f192904ce3b285b30af103de06d802b0cfa327c64d84a9089624d44588951099a04cc07b85b98e1e1472212c5f70abe16bc2ba413381b600ac33e8c9f193612a422589351162254426680e50e1e148207bc0db051e327c64d84a9071e03dc52e851b186503de31180db005619f464f8c9b0952112c49988ad1316133401c86ab0dba1a343b280f702661c9a147c5ff09361302099c2ad114620ac3498db281ef1aac015867d193e326c254844b126e22d44c18039194a1cb431782ad055232443e781a71525036e1c7865f0072005c007846f19320a3c64d847701ee329421280db0c4616e43238b7502661b743968c43055a21b460146479936005c32f800f0f5d16e62dc850309ee141452e86df14c916e63118a5f16ea144436f8c2c81b7109407b8ca50cfa00ac1c780170cbe003c2378c99051e326c23b8449126a22c44a88933115a24fc4558037191e191c06d8c8d09a2010422d857f1032327c34485790b72392a40cc4a91b5504ce3558685187e1c4c64f40db871e005c32f800f08de32641478c9b08ee19f40158449126622b449f80f7084a004409983150c8e32cc06d47cf8cfa327c34687690eda2aea328c6df0e59191e64d80170cbe003c2378c99002230f453184d10a0e13ec6468c4b1862037435586df05461cb206dcc9b0cc6197c008800f0ca2191c32a86110c2e16e43d680db1946335c646442581ee0e3c00b865f001e) (ReplayFast.packedGroup 6 0x44a08ac0a709e601bc08a4abf814e01bc2798d108a7314e464d410d9936043464845358a6a326a048c0911915153e2a78c9a8107020c645454d8a9a326a084cc91193604246454ab1991a32a464d41059916041464d4085810a322a061c0c3191903f664d80fd1919100e2018c968813102464b41bb80de0d940f381ba86bf0d941dc835e86c70ee4159836286b30acc1dc836506b106f6098806f06ca06f20dcc3650262079c0dc435d87720d94159835c8d7b1afc35e446588ca326206bc0d7191913c622680a709e113b605384f309d913a622684f309d103260648c8c818b031464640cf819e3232065c0cb1919035606a8c8c88c7118c64c446788ce326226ecc8d09ba326a26dcc9909b6326a270cc991936138464644df9932137c64d44e79932139c64644e39936138c64640dd81ba323216ac2d519250b3e1678c92880b101464b40df81be3232549cc9b1956322a2dec5bd19391d863b08ca08aeb166409885748293052464741438286323a3afc75f19411da63b48ca08ecb1d94650456d994215b464e4571991e15c4650414f829e323a2bcc5990e9604c42bc456b991e15ac6504569991e15a464e457b82621d2c2bd45738e9616642b9456f991e32842b78c9c8acf32842b38c9c8ed71dac65047b18f62328a238c47119311ea63d48ca28f571eac651479b8f36328a3d3c7a719451e7e3cf8ca287fb0ff464b42c7858e324a165c2cb19250c2e64b830b19250c466518311192d0c3e1878c96862f325c18b8c928643328c1908c9687f30fe464b43ef87de325a1fdc3fb192d22864508ca481eb323407a8c8a83ab325c64881d51919139664c84e5191901266468049193111b62368c9885ff0acc1b2813105fd0c0e098874b05660c0a0bdc1e70b3204c40bd427580de0d9413a403d826201bc01e4423994a108c64b4721994a1c8464d471b994a1c6c64f4429992a10a464840ff992203fc646471d993e1c7464d41079922041c645410f9922043c64d41039936040c64640f9991603e4646442b994a10ac64a410b9916042c64d428b992e0a2c64648a3914632923b7c76f19410ece1d98c9487630ec464a43af875e3252375c6eb193d1bc63788c9e91d3325468b8c968db31b6464f46d78dae327a372c6e5193d230605384f300de349a046c08d1915099e64a8267191509be64a826f193d09a664f8269192909ae64f826b191509b664a826d191509c66458271193d06fe0df8c9e84ef1afc1b2827685cb324c1728c9485d7324c1758c8e85df324c64782ef19410ba664a8ca105d2324a45ecca1160a324a180c2b30e960d94180414b8296323a3b3c76719410e661cc8c9487530ea464a43a187423252182c36502621d2c1824397872e325217dcca1192a0bec64743a7874e3252178cc8f05e2325217bcc9505ee323a1cfc39f19290e561ca8c9482ef323c0bb8c908407080c648420f841e32420d1cc91191e068c6454165991e059464848b19922370c645420d841a32420d3cc951916069c64841a5992a06946474179992205e464e463f993618fc6484649994a32443248c9a8c8b324464d8645193904066488c8d0202326a456cc91191a32d464d47e18b321d2c3b887e0892f1664279844d092d124e22684f309251a363a586bf0d1912562cc844d0929123e2cc84f3089a123a24cc59909e61262235c46b193115662ac8c9a8d2f1a5c651469d8d3a328a34dc69b19311a6634c8c988e73328439c8ca2884f109c651484f9aea328a2c4cca30b1232723e7cd8919450c8e64b832319451f2e65087cb194514ee64c853b19390d4664a835119250b8664a82e119250c361868c928633328c64b831919250d2e64a8c930696325a3d9cd8d191d048e0918c8e85930b24649476d992e333464946e98dd2327a377c6ef193d1bb63768c9e8aaf155c64d4707991a322c6618c9a8aab155464d46d58daa327a36dc6db193d14b62968c9a8a5714ac64d452f8a5e326a294c529193515162a28c9a8a87150c64d45478a8e326a36fc6df193d12fe64584bf193d12e664f84b9193512ce64d84b3193d026604c8c8a8a83150464d44c780de1afc27984c6899701bc35f84f30995022e0458c8a896f327c25b8c8a896b322c25a8c9a89831afc27984c0897b327c64584bd193514fe29f8c9a8a7b14f464d427b80de1afc1b2827a8dcf214c3b883b9109d13ae05384f3089a13aa248c599089a13cc24846e19962328a169c73f002a004c19e834105a60ba464a45d38d2216ee41a8cc0871f138418a8c98863b1ffc6ac431588f216042ca40fb84560a4207bc70b0c862a4c2a884cd1955036634888350e01025e13e809381b2323200bc037191e00ac0088663071e03dc3448685194215e404b8307063a12f400b80fb012602840c7832d1926174c18a871d0af6179c2dd45d3805600dc6478307031e0cb464980390066397a2ddc4bd0b761bba196c11f05ba1614139c7cf0279036e4dc88de812712f43448ca1006e323c049827304d61b843738c950ab6190c3228ca519221fe4209819315620cb421c4017806e03dc34485b50cbe003c1c780170eda11c406d84f1116a178c2bd45bb806e005400980110ab6028432281b907520e7416945b58ba21c1a18ec037191e03dc3448ca1012e0c1c33e802b0cbe003c1c780170eda11c464c8c9b08ee)))) (q (q (ReplayFast.packedGroup 6 0x33b46494c739922323c6458d9d191930de6b98c94983732546478d57192d1f7e64a87df191d19562cc81e710a613cc32a420b84163242102c2051921074664881d1192d077e64b81df1919073e64881cf1919192e2cc885309e6192a327c85303ce1664327465383ce166442984f30ca5212e42987710772212a326c59903ce13cc326463d993618f46524641994a1904648488b91163292440c8811949212642983b90ee22122428c3b90ee22142426c85307722132423c8530ee2211a1fbc3f7192d07660ec8c8c83b7076c64b41dd992e077464641cd839a324241dcca51076325a41ccca310723292033c067191501b60368c8c80d701ac646406980d2322a1a9cc9506a6324a1aacc9706aa324a1a6cc97069a32521a7cc97069e32521ffc3ff192d0fd61fa8c96819b033464640d181a23232060c0c1191916362c68ca28f4b1e9465147a38f46328a3ccc799194516be2d78c9c8b17162c64c45978b3211343b885968fcb16643a588530fc91f7642987710e961f723f1c8530ee216643f14887910e3292448c8911949225e44b8ca48f3b1e7465147a18f42328a3cbc79719451f6e2cc874b0ee2214c3ed47958f2a328a2e1c5c3193916ce2d98c9c9833324c6478ccf19411cee39d8ca08e7b1cf465047638ec632823e8cca30fa2329217acc8f05ea3282179cc9505e63282171cca105c6324a3ebcca10fae32923e6cca30f9a328217ccca105f2325217ecca105fa323a176cc9305da328201dc03b191d00e601c8c8a85230ee4148472b90a613cc3954297814e0ee414b4293814e0a4a14ac3b9014e0a520cec19d191d067e647819f192906be64781af1915066e64a819b19210e6e1cd8c94835732540d58c90835332440d48c8a836732540d98c8a8363323c0d88c94834332540d08c8a828b0514647487d90fa329244ac895194921fe43f8ca4901332544048ca4900f32944038c9e904b214c3a583651049203664a880d1941201665288051941202e650880b193d207664f881d19410e761ce8c94902b325465288151941208664a8821193d0eae1d58c94903f325464f881f1941203e64a880f193d02960528c8a81430284645409b8136322a04fc09f1915304e6508ca5193e33c464d412d825a324a094c12919250eb61d68c9483cb079c05383b903c906de098806f03ce06da0dac13100de0d940f381b48b8b171464e416f82de32420b4c169191d05d60ba8c9c82e332440b88c9c82d705ac64745c18b8232720a0c141191d0c6e18d8c92863f0c7c64b4325864a328a3e9cca50fa632823e4cca10f92328a0b6c16d192100ce0198c8a82e705cc64e416782ce323a01ac035191d120e64c8483193516fe2df8c9c8a6314c464d45b78b6e32722d8c5b11939152e2a58c9a891b32742468c9a890f32642438c9c891732742458c9a8a93152464d4ba7993e32846728ca28e871d0c65147418e82328a3a3c74719251d263a48c928e7f328439f8c928dc71b8c64f472590a61afc392472390a61afc27987228e5b214c27986bf0e5914ce2998c9a8a6f14dc64d4717993e1c5c64d46878d0e3282345c68b19411a266508689193d1a163428c9e813b0274645469f991e37a464a408f811e322a25dcc9b0976322a043c0871915025604a8c8a806f323c01b8c8a811302246454065991a0194645446988d232622c3c69f1931122664c85871939121664e84891931120664d8485193111be2378c988877326464e848119350d8621d8c9885330ee4053829885670acc1b2836086b70acc1b283b906b50a3664b828d19192dd664c8c8d1972326a393c6bf09e61c9a13cc06f0d7e09e2411c8530d7e1d2c41146bb8d76327a35cc6b9193d2c1664a8cfd193d2b6e6518ce7193110e6429836503ce10e221bc85303ce0ee421b48999132329244dc89b19490e8e1d18c94871b0e3464a43ed87da325a218c85307720d9421842098412324220dcc950836325a444c88919490e4e1c98c94885f079c1dc8365085d10ce42981e707720d94219443590a60ee41b281e708690e961d28c94842f085c64842118422324220ecc951922107464b439187223252446c88d19490fa61f48c969107220c652489d913a3292449c89319490fae1f58c9684330864648455b8ab6326a2a8c5511935154e2a98c9a915322a4652481b994a206c64a4817993e205c6524885910a3292447c88f194910b66528c91085a325238fcca50e3e326a38acca50e2a327a3e3cca519461f1c6504811994a327c4088ca08fab329464e87d51941204e652881319411f6665287d9193920fe64b8ca5107e328a277cca509de327256bcca51a36325a567cca51c3e3252566ccd919492b266528ceb1935190e6528c9d0c86326a200c401192d2b1e56d8c9481c7038c646483d994a20f465145918b2232620e9c1d3192107860f08c8c8b27164c6514845992e211465141e3992e078c6464841992e2104652463b992218ec64d41d79922075c64645839932160c64e4639994a18e464d44c580de13cc35f84c4904f214c35f8365104d15de2cc81310e9615da414c6bf06ca1d2c41444c380de13cc26140c7818e3232103c2071921084e1098c90842b08546484111814e01bc0f381108233079c27980a70231046e03784f303ce046a08bc1e700de13cc05381168227029c279806f03ce) (ReplayFast.packedGroup 6 0x54456e45c5892205c2281cb2109fa3512248c4911646171459285030b3a2ca22e2c56109222c8c28080570bf208543268615165a050c0a9817b162e0cec3c387b08ac31244591850100ae27842b08b290b8a16742cf8b25163a17e410a864d091e1264309804b0d5235c22e2c50101ca12944ef89e10b8a2c9410a85b7163a05ac3968085011600a423b804a8e5b064403e8201118e26ec47945c58b7e140402b89df13c22c7428a84fd164e2c84157849b0b8a031408c8170818b031406180288b8b17fc261808a8ac314042b086050b8a2c9428185bd163a145459382af0d62223c39686e28a071244591859b0a062c722e2c2150b8a195444845619aea15843d54d758a02015c07284a5031e0834047807d0236231c15789bb164e23cc100862b0a2a16f458e45618b820cec2488b230a02015c2818b1d0b362c9410a817b0295140e35a874a8923140402b84911642158459284fd0a062c7459386b3093216c23d5cb2b0f562a2a2b0c5af0bf2184432682148a0328b42b08491164214142808507164a2c745938cb10b5d15865168561164a145c28d8b1d164e1acc2df874b80b612622b0ca2d0bf2290c2b080ef01d2082c3a58d738936130a3a5cb23145a278459080df0a02141c58e8b2700b61acc1518497009635c434d872b0e9515865218a2d0ac22c842808507163a32c45934561948617e4309849b0c9a083c2b08037013613b40324561945a17e4521849b0c26330c2b08b270a322c74326820f0832123c233805b0416058c6b980110982126412386b50af2204445084ed012603ec1fd4d738bf2290c24d861313c2277c326820f083213b4023473d8e7a344a2b0c613164615843a584e90d35357e00780190135144e58f8cb1164e143c2898b25145a142c10a4cb380ae1262658c05b19611eae3d58b1499631acc24c45619646192c3a58895112e222c5958b291cf2158439c85770ea2052c58a4491996211f458e8463091f123c1268490996332c42d78b24996332c451685170b622c72658c619196232cc3158b251ab317dc3264cb39962015c2d885af163a2c942848515163e2c9c1578cb3023603240478d5795ba07b45454cb1826632c423e8b1c9963016423182150b6232c45928b270a3628b428a8b1d00b2355c24c84910d6a118c594859d1645355e5938b250a2a35162df8b1c9a4f25a44c34d1b90222282279c6ab09e51afe58e8b2113c21afc5914d178e1618c4564896f0d9e26dc4bf894b137211fc4b986930cb9344e39d85ee9a2318042bb87609a07157c2cb4ca590ae2caa2fdc143006e011a285cb27163e325c27c850b0bf62c8458e86130c9a16da651c8af0019327664e800c99431f0c4b789b71369327667f88ae992f2c9c58f8b2b0d821bba64ac20b042a2b740578a2c8f570dfc547479f9646166c58e422d992a1a6c26b8b2109d60104116827d0d1e19a432f829705462c9c3cf882b0c3a13c42f4849b109a2c7c37686c116561c24440898f0ab626b423a894308b91e7e34d84d7164211342758b2d1066325c27885eb0bc61e7c3d5879d162e367c1e8864903ca2b723cfcc97164632743cf8b291b3e190c298859f163932765968b170f620f4427787c715ba079464dc57702c9325e59686130c3e367c56e879f07a22c5a64ac69b09ae2c84275822d05420a5c334865f0d36135c59085351aa614e42978b1d164e2c94376870d107e367c3ce84ef0b362c8a649c2a10525323609d899311c902c62c3869b13c2133426a8c93016228b42a6854f164a3234595887f0fd2211c30d8c8a992713542c3869b165a20b437e872105262c22646c7f5099a161c35386690cbe27840588a2d0a8e0abc2a686f10e4a2c744428b290b4204cc645c04b08d902c605880af16122b74151829707fd22d60c2839d0c1206e2429c62b0b7d1dc632686550c2618445908b2309f22c9c3a5c88b112e2cb43bd8b288d7f113c23545b592f6111c210c96912750ee615482a511510b4e65082d319250e3e646838f193503ee1dc80fa81ef329464e8c9b01ee322a00bc0171915079e72f8c9282631d2c09885b4814f214c0f38771014e1082356c6bf0d59113622680a71169087e10f8c92859b325c1668c9287e30fc464b48619946325c4308c928f6b1ed46514c8f90a60ee471e40b7816e325a1b2c85303ce0d9471640a3992a028c645471986ca0ee471f8c8e8ca31c6464b44f390a613cc32841ad8e9606b2069c0d31919011e646804719151a8622687710d4133f66508e3b192533c64298e3899331d2c09880a71af63262676cc990e96391c65144198832322a55ecca5157a326a147c6bf09e60a3a212c131084932460988e7089931d2c0988e4e80df32440378ca50992326a675ce0b194533a66498e291941339e6498ce9194504860908c8e958732845618ca499cb323c64a8dc9192533666498c8f1bee328266bcc95191e325c6e88ca285cf323c6498ca305ce3252394cc8f192a324c6508729192d163e64c8ca3191a163c64b4ccf991a323c6458dc7193133366518ddf1931327e64b8c9f192a3784651459990a616642798e08825f04bc6494cc38b32214c2798dc08e8b328c64b8745192532e66478c951942383c64f4cb5992a32846518c8f1c023292659c1e7014e3612658c44d0b32360a655cc8f192635146514ca9991e)) (q (ReplayFast.packedGroup 6 0x55c5908b2d0c1e044c37b8b270a7e153458f8a2d014a17c42d780cd106a0504319820312d62b744e180af11da07220a2ce1104a9050659680cd106a044c0ab8b210dee2c9c2a68a2d0dfa2c240c18b2503e22b741fc8b170f0e056c59140cd83062c94089815716422cb437b8b270a9a28b44f080cd028207c456e81df09ae02c4025815b1ae1050606685af03062c94089815716422cb437b8b270a7e2c7c2f8854d014a28b43078633040625ac56e89c3015e23b44e081c70b9a20da066c05b0226055c5908b2d0dee2c9c2d78ac90a7e15340528a2d0dfa2c241518183164a033444784ef0fa21f1c59587ff0282080c56e83d101f62c5a0a0c9df13c207c40bd8add028a050434f80e701a50336089815716422cb437b8b270b5e14fc2a680a50dfa2c241518183114618241e681810406142c3b482950199142e0c185af11462ca4089815716422cb437b8b27159214fc2a680a50df620541d4850b0cfe2c544bf874f0f3f26e44b9865c8ed306ec0dc8145013d0f361e68adc8b8f157c2bb45af82ae2c8459686f7164e1acc0c18b2510ae216c5958b290a1a16f21e6c3cd16361fac1ce8185830a0d7a0c1c15716422cb408981830a92167e37b8b268307044c0c18643165a055c5908b1d0dee2c9c44b88951652153e2cf8b23084a32820c1cb2d0226060c59385490a9e20b42d784908a9f044c0c18b270a86153c05285fd0a922cb441684910c22193c1074491963a055c5908b230d7e113c34d40a5945a029458f43cf86761f92116c69f0141060e0ab8b210dee2cb20abc22d030608b40ab8491164e21bc2e08b28845b055c2488b27045a2ca41e78b2510d2217c19d8b2b165a1d843ed87e50f321ad43cf43cf82ae044c29585390c2617dc3278b1f145a083c052ca8b00e602860508011014908b60ab8491164e044c4ef89e110c608b442c886f0f7e1f045958b23165a2c9439c86010ed218642af87a50fd214ac29c864f0cf62c7c516820f093e2a2c2f7807300ce02820abc157079e2c742e38b290b3e35ec2d08d831645171e1e78b1d02ae171c4488b250b362c8c2af8d111a7b051c0ad8d5702c9171e1e78b1d02ae12440898c97194214ac2ff8b250b362c8c2af8574879f12440898529192e0f3c0ab85c716520cec35a87e10ec1171e0898531164a0f3c0ab84910f7216746cf8b230c3a340c23143cf8922133408985c70afe34f46c284750a62118c6cf815d1c8620ac41f8b171286056c34989ad15ba263c1e787089b0b34f45948d7b0b8e055c58e85a11b0710945924d7b82ae044c0a381491516360c58e85a1164a14ac29c8d7a9b072a2c08985290a6a35ee58f8a2d00e6029269ec5c70f8e1e6469e4d7582b605940f88adc9a7b055c24881131a7a14ac45286050abe15ca69ec1570922325c2af897d8c0215ca2e3c1570922044c591822d165225f458e859b0b8d25f60ab8b23045a2ca43e3833b022614c429a805b164a28b431a857902c91f0e0e781628c6b07dc0bd8147151508b6089859f0b3a18d20abc491164e044c3218b2502ae14a429a85b10b7a2c7c5168b23165217c430586a30c6225bc4db89b503da2c5c430817083db0c9c3bf87c282af044c321849113c205c42e08d9f0c3a07b441f85891a7a070c1448add1612055c0f2822d12fa11c269ecb251aea2b740f88a2d019634f26bac0d71a7b0a1458441ed83da32960998b2292fb17ac27841ed8226190c24885c11b3e22a43f4861d165205c4592860b0efe2c5c4308a2d0a5e2c7c2f8863112d6270c476816b02b22b740f68a8b116a21440ac8add163605fc1fd8d3d039521860f8815915b918de4be865c8c6b2c942988b1c8b8f2c942958891192d171631b85c70c69124624885c5111e044c29b85331aa617044308ca1828e052c3d54861945a2c9458e859b16461b1c2af815b04321dc630185748e5b0b641db46c783e2056c56e45c5822614cc29b8491163a2c9435885c10ac3166c591833b0fc61f943cc8761194a2cb2286c33b0a071f943b04491822614cc58e8b290d4a14dc59285a10a5a2c7c2f88d53145a277c24885031646182c0b8816b03ee07c45458add0c0606040ac815103722c5c193877f0a1a219459588b507523434289c2dd1629143665086308a07124459481130a6e2c942998b1d0b4216240ae87bb0a061df458b450b96522c943858113165a216c56488a30cfe13d63fa86cc8923044c2998b1d165214dc59285a10922186427a85890a061df428045038d22044c564852d163e1c2c2668b2d0dfe21fc4c78b2b135a1b1c4bb865d0eee14060ae8b1689eb216c4328b2d16561fa442385888923044c29b8b250a662c7459485a10a5a2c7c2f88d53145a277c591856f092207dc0f88a8b15ba187c27a885b10ca2cb459587e90ed61d7c45a8847109a2c5458d886107fa0ad458b44f58c161a942d081130c6225bc4db89b50f8a0c9c0ac8b16892316840b841138226124458e85130b7d12462488113163e14242868b25042a28b2248c113163e1404592850b092217443098b2109ea13ec58e8a2d00b616dc35982af0ee2125c08c8ccc8a03044c58f862b0a123512248cd591485044e24881130307290c59241138922158428085c50226060c54581ed15ba032428141838c0e023c0c181b70281044e2b0850100ae044c0478a8b03da) (q (ReplayFast.packedGroup 6 0x2234445887f17722f4c5ec87511726023424d85ff098613b40d6857b00ca053c014408d97b22f1c28884ab0952291c378808d037e0de455140f3996218745ea820717a6220407985f90ae5081e31582030a362ee41098a468223044421d414188c6050430e883f110e21f4444888517a62f645dc8bd5040614a42708bc705121b045a486ef053a0a52101c50f0a362f1c523849b09da032c0648b49078e2baa0a0c7d10f8e13bc23284631aca2f6c33886630e82213c3a1811101e20504309889b1122225c5dc80f307820f2c24d85f9176a2bac0c485ee82832f6c5e9862b0282080c44c8bb907920f2c5a48aeb05460a5406b420397b2229421682db0ffe2e4c375822106010506449888f17722f541e083cb0a1e2ed45758bc70c3e062424d86050bdd044623185290a6625f4079cbd517b2198c3388203178d03c60a0846301e203cc0c0871102222f541518183850e2d22079c4630282060c078846501e6081c5e986270c4a18a441f8ad70e8a35943a0822b09da178430f8407080608c45ea851b041908c641f8bdb111e0a8c5ec87270fce20dc4e289bf137a0acc401422b81e2126c5e38511041b32cc523420781e6184c27685d5093e126c3258bc7107e224444b8d6517b22f5433182038d821ba20c1c1830c562f4c309864d0baa13b20a0c46508ce118c2738141030603cc3158bd303be058c32981430fa207b602d817a8307060431781578b6e2f4a0a0c46301e21394232846708ea055c0c0871102222f5414580ff055205045238b1900ca01d45e380710986181c551418189de20fc3d8415783aa03cc3dc8157051604440b2876d0f8e16144888d870b51055e0ea814100d6030c0328a4702ae20fc314871102222f4c5ea859905522f1c03a8b1882af1d146b2840708121d04159841c8283075404980ff022220fc089cad7080d0446388872b17a903ce72b87b117ae1ce43e0883e81e31ad435987b117aa1c4441f40b3850a0d1412d40a58d72213202bc1571642278402b8b23014a16fc58e844f1915029602b8b23014a2c94026806f02ae2c84089859d0b3618b45948b1d02de1ad43f187e50f361d9c3b087ab041a080c5168add015e346445680b1803e058a052c04d00de055c59081130c2a17dc521864f042a083c64a80a519ee14f458e4057809a01bc30d81330162015c0b2864f0c5a2c92058c04d00de17dc3018601164a2cac3d5886516521e643ed876680af157c2ba8132809b01bc4ef804d110221f45928b2900ae167459186010abe05740aa80b10aee20543af876b0e5a2c52058c06f009a2204592887d1652015c2ce8d3d1645015e0ab811300de013443f88811a8a11d42ac8b2716421be458482a100ae25bc4db89b501622c5c11583fb052e33dc0ae8b2280af055c089806f009a21fc4408d4508ea156402b855116422c9430685c50c6217d4545808f0266044467b8b22816301bc026887d165221fc59386a303da3292026c0f11a8a044c0788643164a055c590860d165617cc3188971133223744b789b7136a252c05988a915922ca423a86a50d0202c45168553009a129423f8d1709ae1d343e28231064e03cc4308b168163044c2a38b1f08ea055c590811309622ac409984d701621afa078c0b3165201bc08980f1164a222c64b853d0a9e2c72078c0b31652044c31185a10b3a22a458e8b230a7e153465080a50c063242059c06f02ae2c8408989e1110a221c5938c97164a02cc58e86b50a8228b402d833b0b7a050402580f11ae21a6c3f086f90bfe328431a8767161215d43d585db0bca158c101885107f6058a078c0b3163a044c0378887110a325c2de833b00b615045168b2501e205ec6ba40f181662c74089806f110e221464b85bd0d6a0cec3cc87e1165605040258b270a8228b414d8b250be6055c590860d0c6625ac4b68971138626fc4cc894d137a2374078815b043103c60898a2d02ae2c840c7820315ba02bc6fa84d901e201742e58cf5100105062de80cd80b61ad424a40b380de055c59080b3089e2c8c30d87991a0616ca059c157022601bc442888708ea15645938b210df22c2423a81570226278419d85c100ae3284025817b08de04042c38c9280df060c5928b2d00de217c0598b2680df033458e8183164a01bc59485a1028204cc2484141965a060c03780cd163a2c9459485a10ef63292037cb2d02ae2c842cf80cd163a055c590888f00de2c8c35f844f016233da037c33b00de060c59285b30d8e3284516805702f501be0668183165a055c590811313c201bc1038559030220d40ea84d70281060603780cd02b61242059c0cd163a060c5928b2d10b60fe459483cd092101be0668b1d03062c94596806f092202cc0c0885f10b62c9c59483cd8d620f32059cadd02ae2c840898b0901660ea608080de83032cb40ab8b210b3e09f4280806f019a060c0ab81130e162b240c08553043212941d48403067a094c482892913121b3c368867f0fea1f1c45143a9819a124458e8183164a1e8418c83ef1652228c58d85a1068605e440a83a90a251406066806f09222b7459683d10a0101be066815716422b741fc8181145a02bc0c181130aa6086430388ad093a01bc03241818226060408043f9905a2cb21e6c5610b6506060668b2d02ae2c844f086f709ae2c9c0a0c0b1009611ba066c183164a) (ReplayFast.packedGroup 6 0x1cbc33186710f2a20fc3e081830e1a1fdc4be8c84811b118c232836108ce02340ed85290a6a138426f843b0a16170c286802109b6120c1738d651cae20fc17883e50d3e028413681bf0d5a0a6a2e1c74110863592286c46308ce11940ed84e109be10ec28584830b86359472b883f0a1a0bc617d82f10fc91436231846708ca02340ed85290a6a138426f843b0a16170c6b2883f1cae0b9c0a483e507db1a7c04e43e58876120c27085350a620f941f681a5083a14341d843ed81ce18b452882b514890f9621d84e10a6a14c41f283f707ea0a1c1f680e70c5a28ea2e1c1490b85172e19e85c5850e096a2e1c67906c216be0a180288a17050c0b1816503ca17b42ec85e70a1615cc39c450b9aca395c42685730f8d076e232846708c60d840ed8dff109e30640918cab1aca395c1db87f10d6a0cd42d787e5107e142c0a78ca88b5f076c2318465109e05022cfcd3f126515de1b08037199e32a425084ec8ac31ee43e5873305b61fe43418df30585153e156872a8a1f0cec28943ed8a6214d40a3821883b7076c232846708c6050c0b1816502d205ac30f862d0826143c28983f707da153c1a18bf08a9f194c29845138f62359435a87e50e71143e209862d0c3e0cfc219850f03ca1384329883317e230843f8835c8a1f18b42ec81890c9e2fc20edc1db02d50d9e13e833d0603097412941db8a26118c23281770812119c0a18163060220fc6b286710cc619e43a1834303b6187c0b2814305660b6c23383610a1e153c0a58149028e00a454f84a103f217bc2fb83668a1f224c44c889b06ce18ac29486e90ffe052c5d1430188c6119c0a1816502c6144c3e8846502ee0b6c204833f0a1e10342a788891126226444d87191aca0d9c11e82a50ce2198c31583010dd614a45cf8ba30d822e6a2a7c14b1731144e231846502ee0b6c20484671cae1ec43a1861d107e0cfc0a1816302ca143c28984e103ca17642b945138c5635641b3450f83120d721b3c14b17390236232846306ce02340bb450b83160d7a23fc49b1ae6048401b802882ef1ce43e38e56811b0d9c232846308ea02340bb84ef079a213c72b41778af20232078c96911cd0236046817701e211fc42981790b3a17542e8805b09da142c2ff8149179a12ac639450b81e2136635a849888ff11fc427874309b215cc0b54501916e003226cc4750799124627680ce82ef05dc23a847f079a213a23fc05b01e211942318e570d6a12642de440990721d046b243f9959a1ba21f7c4a109ce01ac2f7436989da01aa0bbc05b02ee03c4232846708c60d842df81430292126401486b50942395c3d887430c3a15cc27685f70bfe0da4032436786ce16fa1e7c2af0e550f3634180310b0a3874224436989562f221b3c36701e2119423183691cae1ad4314871117ba1cac1e3c24509310f061a685ee86d303c431483670e721f045ef86b5079d0d9e30980f101e616da193c993127108c60d380a0844b08ac39182250de108ae37484a90e261fdc631422585521caa106c1bf0de1081e15782a3012505de078846508c619e46b28e570c3a05dc10389f301e6170a103c6290b7905de10e86670cea20fc443888510fa0a144f989f513ca1c3c28d82910dd60a9c4e740f1811a1194233846306c2133429885290a6a14cc27084df09b610ec0788177040e19e410e82871aca279414c883e840f10ec103884f0af2048c0a583b6840f10ec0bb820708ea08342bc822505b6052c5ca422594922f2434182250d3e028412e8267050e03845a58cbf052a1bd441f8be2844b01cc07381a51549083621d848309020d8423a859d04560b5c16e820d05b620fc1448225159a1bbc134826f052a08bc5a787d1049d089641c82311cae21f4444822505371af433d42258d1a08940a38a8e84631d0c3ca8bcd0d8215cc40d8bea841b1ccc341843b08ea359433886630e86060c10682310dea32fc4bd897312d226e449d899b197a1b043a94231979e15cc360881b17d908ae39986830eb2266c4d089b91326241c49c82c1000a1122106c7330d060b6c3ff8757133626844dc8993120e24e46ea8448840f2f2c5ee8a4b0c1617c42bc814b028e2e5c55381f700e618cc050828712da2d344df829d11d60a540cc883f05b61d120bbc43b090605dc1e787b083071a0c23a86e90dda1fd43a9899b134226e44c9890712722b6c2248d6d037d05de0bb87c103060f3c5ef41838f8221a41e78e5717d61d0c4be41778f8233ac5f2862d0af205dc3f240f18e72359472b87c701e221343f487ef04061c340c142038d121ba20c1c9f502af1d9433d40f18f8e1ee4078870d19d618b43b08be710da1fec20e8bbc81e31f1c0ab8ba713e6018c14380f082af1f1c3dc8063050e03c45a58ceb07d60fd45dd8bb710d62f8440f87630db20da41b38b1281e320ac3b086ef04ba095447e89bb131a1c1443a8869177e0fac5a8408d88c6023407885310a66138426f8bd317aa217c43a886917b62ee45ec87e9109a0fac0c140f1811a118c078862917a6044630980f38bee192a078c0f1011a118c232811101e605062de8e56822316f43d840f38e821874426408d88ca119c23183610282395c3d88bd70ce2198c3a087390e8620fc08880f3011a055c5ea870f0c3a080c287851b17722f1c523888309361bac04881ad8bfe130a046c61d13e2))))) (q (q (q (ReplayFast.packedGroup 6 0x119423184cd08ea087431a87a08fcf1c144c687d1937623f43ca46358e1e0a2439c84cd09521a0431a87c71cf220ac3828157131d18d6314863510321f164ca87ab92d2255a3d0c7390d12018c1a280b311fa23fc4dd89ad131a242c31a87c7102239e43b7882b05ae330432d82be8f2b0d1428645eb8f8e39e210ec0050e7211942318361099a11d43e58e791056187414484ed0bd217ac24f849b0942213410e84a90d021c3c382898f132a262c4d68969137224dc4ab897f088e1484367802b01ca097404f421d85121a244088ba7068a0d8c378821d0f2a279a2fac5f50dd9054640f86ee800b023426681510a5214d42708005084d1e5614e8296800b1a0c1838475079a00143ca802f089224cc4dc890711a20c8c14487690d1a06923cac307079a1a7c0d1832305121da419f840d038624246fd83d4800b1a0c23a8005005e017c2248933137223ec05983228ed31ccc16d8d2c8d1b070c07380ba800b1ccc23a8307079a1a0c2418481006e028404e825d00ba0084143825511fe26b44858937197600146ea82c5037e09b41a2868d06420c4430546fb80ba3712305c60b0df51d960308d3a8ec726ec3a8c8d301711d3647f8deb05891d0601281210e8236923a2c843193d1d0e07280eb0e5b019404f46fb84ce093a37cc26904de093a37ac5f90c991af603080b282a305440468307099a11d435e8247049a08ec35986af02a60c8c2138159079a059411583450b721bd425284ab0df20464075829703860a0c51446f986c2011c032828501f619d44f385f30dd21fac1ad46f58e6636e449989b911f6241c36cc2c5001602ca2dcc62b095236e449a89bb12a216e2363c937135a260c36946bf8b3a2e7235ec74b02a11ab630e8ce70fde2132352c5f719e117ce01b85f28ac313bc1a185608d471fdc36446318d0618c231ac2890e2220cc3824633806e32a2318ccc919ba15da313c5ff1ae5189608e8123006200320a0c0cf01ae00a433c8345050a39e44f381890281183e0a089e68c1b0c1c1e6816a8c170bdc13682288c0b0c8c04645f584d609c412745f38d3e06fc71a45f18e2218bc29245cd8e82210c73c433592a6055e4d68937088505460b5808d060e11d41e68426811b0234232846302ae395c42781510e72047c00980150b1e11d4112415782a202342328463066a1ce40bb81571ac9170e0ef816282af0054009861d08ca119c231836102c608240e8884d0fde055a19ac5cd0b860544009801505aa02341db8227066a0c141a5833d08c6163c0158467099a0a140b182090382073c031850d11fa23fc4dd89ad11a6238c45380be8b9b02340a88013002a163c3dc84750e6610222e1c08d02a2004c00a858f0f7211d439784088b1f0b7442788b882df1ccc16e875882a30234232846308ea05bc09481510f6235943dc872f0e72144e16e84088a1b018c141825a881300c43418e1708910f8e4d6893682a31874415816f025604a408e808d08ca118c266847500b60544204817107c6395c35a83cf0f8e126401885310a6a1384286813b026e0b640c78219083a2134287c5d70ae9143646f88e51372264c4c589390892195c26cc2870e110f8e0b78129023a023423a83e2892324a44cb440982de04a408e808d08ca118c23a82091cae0f8e39c83cf85ba0896018868303b704ec2248183864e23920b7c08d08ca119c231836102c6076c014816f079e082472b87b1109e0da429485330305082602d85bd030f0cec0bd416f88ce118c0b18187019e128402e81db0c3e07040468465099a05c40e8820b02de08241128d650a261cbc3a08739109e1d0c16e811f0bde0da4144853307c62294161833f10350f8e484890f137625a446988e7017e000409d4225830e128430f808d044a1d0439c884f0e861e542f7861f06d2213429988a90d061fd440d833f07c5089641580cf0c3e02342328463044a0b543f8884d193205da112c08d019e0a0c02e84cd08ea02cc47e88ff006226ec4d6898d126e337c38441db88c6119c02d8163011a11946ff8679043a359472b85bd067605ec0e781d1039a0a0c1a281410532279a0a0c7f106c50236232846708c60d84266847503b60b9c04681410286058c0b581650c560894204817704560f3c0148679068a359472b888713fe06241b143cf8c3e033c0c381e4845718ac01b84ab01de332c28f822b12690da630f84a10921089623184670282050c0b5808d02c6187c02d816908ca144c26c8e5703171d044264141811a1194231818b1cae1ad43a5846308ca05040c5c46308ca170c04681db08ce0d8426684750ce2198c33c87390e86062c3ca883f0e22089424381790d0618bc28683690fee12a43648819045626021b4c3cf097e0da2286ccc909560fbe2868934845726ec4a84225907e1c4430e87c10c5208943258c7b0d661cac1518b87050e0fba112c5ff044a1acc300822a844b180411243ef89ca0fbc090850e879f1a7c0df86ed079e02821b4c61d093639041b4847e8317118c3d8818b0b79143e2c785ef069a067c0c6450d9376254428e450b935a257c2d643e58c261932178c0550931062e23187b10d6a1d2c046c1db05ce119423384630a6214a429984e109be136c21d850b0b861434010808d0e86060c1788acf114a206c2f781870316100a178c50f0f61060e21d87390e86) (ReplayFast.packedGroup 6 0x1a44388896d905a1bfa4b5c7f110a1255e20e84049297007c0494145828a265a482c11f005a33ba46dc2d9027d230656788a48923241424885ba911f19440b146db850e0952352c3430b9b23fc6f582c2883326e44c58e5c841f2afc46086ec811b023400284750b9a047c01888db0b6a16fc448820f0e9600c423a84ab088a24e44c988e5126a26ec4a88689000a133435a86b312ae188c28e8711102219046b982030ce21dbc10bc2d70275083e2338005011a173446d894b09ca139c23a80310b6a16fc44881df00ca22c4049805b000a1194233846306c2126435a86b312ae085c107841902c60fec3528d1a88331a240098419013a12fc36d888e92af255c56b88111151255e38887bf0c5231ea4a6c6b90bdd16d634884a90d0216d4735494b91b617342df874b1122001435a86b31296184c30e894d15ae367a4a6c7110c52351a4a5c4ed0baa178c2ba48db800a236c2e64911931e242e4d6897691b7047c266887d86121cd42e9898f135a242c67c460d91b624a44cb8cc08b9b02340028361099a11d40b581650c561834273805b09321ad435986af10fa12ac01780ef0b9a147a43ec62b028600dc023887d0f7e24442b8864c922319e450c870f1022241e0a5876e90fb19d43158a1b143e1934387887c8c1b118c0b2862b000a03ac02d8499048e1ad435981190c1a184c30e8a7514f21dec53e460d81d618ac27685d5093e126c3268a770e1e1c444088202811b001439a869108ea1a0c0468307079a18343de865d02ca25d43158df88c1b11d4306808c8c1f0a1c32e80bb1a4a25d20a0c285068a183c4f7408d800a1cd423a808d0f7a144c23a84cd08c6119c002808d0f7a0d840a1805b02ca058c24c822b0c3e0da435a81410052077c18489f6831304a439f8dff05aa0edc0b1818905c60ba40bd835f03a123b6131807a918f26ec463420981d618ac0bd82090486046453c48e784ba26e447d825491bb1a042548dff0e7e3064091831719c622da40cc681088516e633f84a90b7236e440c81a3126624d449c89b91376264c47d8951134236b43a987590fea1ffc16b842d151e0ec412e833d00c6096245bc73f1bfe143419e834105d239ba0f2c18903c9226e6ff873f183102f60b880eb017922660008446912b0cf416a489384ba0542448c05b0932092c0bd488f804a049c0958d130cf52226344881d097e1bc2443c81f0edd220e39e867a9103207c375487f92a2147a43ec81d097e080a39dc73b0fe506760ce81af0bdd21860c7807890b737fc16b82df0696343241bcdff06ae1d1c16a48198d0612ac01780e900be332449a8937127226ec4d6899312a223244d0851f00f201ec3ac87530c5218ac0c7825d05ae0dfc3fa842d151d1f9e0c881708f43069c54745eb832201e20a0c05b02ca126431580eb048e1ad408c8d5914f102360b5811f079d00162328463099a023400281410a6214d429984e1084e11d43f383070bd61e8419088189037205421688a890330a240318345016623f447f89bb135a2634490890b126e33041eb83df19a6196c20581c103860b1410c811f03451f9e2f583230e1a0a2419087e68bd7109c1438063060e0c8c1908345016617ac47e87c7102226ec45489211cc117ae1908345016623f447f89bb135a2634490890b0e120f5c1ef865b0816103c20881c1058a086408f81a4865724dc4d689831bad05060468141084d081e103872a8283050401784ab08c61194002832b0f421c4426684750b7e18a428e85cd92a616de4d6893708890cae0a0800508ca118c266847506420caa19ace050e090cae03080b311fa23fc4dd89ad131a24dc660865719910c8639c882b106617aa188c705053724cc10ec9b913150506002808d08ca119c23184cd043a13940a0832b0f4211d4254868105360cd46d6429b86220c84032873906c2121424387cb1cf217341fe83fb012603e4127821b0d160a6a195c32b08c600143e385b7043a050438784e5099a11d42548681078e20646308c590b3a0fbe1f78442878f1acc1e38726865716dc10e814109ce1394314872310661c3c254832b18ca330c63f45b7843a050427285b7103317fc260480184ba026a2dbc46308ce0234002821d09ca139c0328141090e1f2c39c84651cf20cac41c880109521c3c2db8623050a0d145b98bfb01f60a7c1ad8815115116de2db8c5a90031c9c15182af02b2024a23fc56d0ace17ba195c4a90e1e1c8c42685d70fe213041a28bfa828302340a0832282bf380c4844141811a00143448475099a0c1c10e836108ca1ce4142834508c6139c40088030f8e20443b7832b05ae39e441c806509ca119c6588819094a12fc0a0824701f6057c33a847f0062047c2228e1d0579057e1a28689174e1bac4f3835b037d050610e8065011a1194233846306c21264122805500b203ec049815f0281206634482030dde19d413881bf05fe00dc2b887410051200e41987110c521c144ca898d132225a44dd899312ae23f4492851d0a4a094c1ef83d7094a03940f7825d081e08c2400c3610e720d143448475090e1f2c73c882b100220443b7856f05ae00c408f82bd121224344dd8993131a24e466f8cc090031c44052884d174e1fc450089e70c0b0a8c395421d843a18123f7c28716e51e8639c87c7107e39e231ac2a305250876002808d060e)) (q (ReplayFast.packedGroup 6 0x14a42988005099a11d44e283a701631c3405883648343068404e40db81b624fa058c70d0d2600c43408449113e2a34499857f007e26e44c586ff0e0620cc13e81df064602c40494365800a11d453a83650d7e1fec1d584b118b618b40b243ab80ca00dc1f643658fea1d0403280370e5a02741b283aa8e831a0466984b11276349c3654365806e1cb463983650c5a104c60f46bf98c631f4258862d0ac700dc63943a78b7e119429985310e820e9c405881f103a1d843b582d90aea32442f3856306860acc35f8ba08ac72ec45d7886f17650e9e3a0868908ea133400285bf138a1ce423285330a6a14a429886ef0ac603360028a75074e03343b74a8b80b612523b8c0cf00510e9e1cf83a700b605ec52245638d121ba433a86730dde1ce45238a7505fe1dbc35a84950482013c02a827500ca00a404e85630ee10bfe11082fe94eb092412584948e8311d426680050b7e271423284dd09c614cc29a85290a6215ac2b88a470e82202c40f85ef00d6292c0b48165028e18b4209819508722ab2528c941137623f43b24a4b806e067404e4741948e15c42b586890e721ba437786690ce619d435c87410bde29260358a490d6a12540278055005129263448cb90ede053417e814f04ea0272523c245048e1252522c1cf043128b618383231066103c19f83d6943f053404e49c58d261cd43df882d0b021e24684845892ef20ac384497385fe0884113872c926f064c66d49118faa1a2440886e90dde22a42b786710ede088419882ff073d23ee19187b091bb20b4340870d1cd6224e48886fe9123077c049488f8c2613a43c1c5d50c9518c610e897e8b7313a42f4884c8aef09f42004491848a124a233c02d138911962df8463891e0012117cd1903be223a0b7c8110faa0f9a070c81107cd02360df8150800b133423a8005011a14a429a853309c210ec11787bd02de0ce409486830e620a1c72c89ff01c20c5c13087df10b610220b7c68308761ef43488475067232fc4bd897312ee25a44dc89ad1276266c47f8cd302de08b219cc43b0f7a11d43418731050e39644b980e1137209744cd8d6f0ddd08be04680050876137c241848109c214cc29a85290a621194233846306c2133423a822f09221a0419c8031089224cc4dc898b11f625cc3488063050e39642dd82550e121c0c18b87810f061b145e344918d221a2467482870d720ce40188189060e0c5c18d88350b76214414c898f17062e244d6859d135624dc3c5865908910ce6094873f1bfe1a441778c191cde0c5c19e85bb1c0a1432117c691045e1a04735897b12ee25a44d6893b11fe334c66e822d80c60a1c12d825506860974116422f883208bc018811f0d22018c143833911fa23fc4dd89ad131a238c384882b105a20444528d33159d10663488063092202ca117c14302ca08bc073805f0e6a1a4414383e911fa26ec4c688d30e1202e405d882b105a00240e0881102c6229456783070e990fa612a8765112508be0a1869100c60a1c1178709131a26ec47e833984b609541a18892845f20ac416881104061bbc45283e704d609c419c8651049e058c33a83e9045d08263408e6a811b15dc20c8209000a133423a808d0e621ef42bc85b8811b11d426682090aee1a042548419011a0014348846708c623744488443126626e44c58db3106a07443b64577811a0824002846708c6133423a84e713e220d436e898f135a24dc2bb44198412001426684750c621064500c6810952111c018816a93ef126c26085d109d9106620c89328c63139c104808d000a119c2668475090e1a042bb89330c6227d64dc873112e639622bbc6810952334c22380310aed18c6254870f0d2224cc49a8937137226ec4d6898b12a2260c6d9896f0a3a331441587d50c461fd41f388a3055a1c9a104c08d000a1194233846306c2133431889f513ee08241b4c7310d0627fa104c00513ea0d84231846708ca023431889f70f7a04a46ff84cd08ea1db430f836903a2016c27680290baa08ac326820893ef04a46ff8691099a1a2439f8ce9093e0a1c27686130c3e18743b68163106a330418d898d053226ec5c18b8911fa16742868b8f067a1d9c73749f5811a18c4002869108ca119c2318361099a11d44fa87310d0627dc144816b0062112449988d19372234405e49ff906a1a4472c8911198127de34184cd0eda05c4307c1c101d6183a4fac1290d1233a424f828709da187c30e876d02c620d418d81710532070c57449ef935a26ac3c54803931a01844dd88fd04b518c6002846308ce023427384cd08ea200c31889331372262c2e989f0900700142318467011a27c441a812909ce37fc348846506c2133423a868919d21ae42df89ef00623304142898f131a26b44dd893711fa111425284ab008e015416984990312094c359830704ba200c40886ee93e3077c3b649ef8e7e04a46ff8691099a0bbc2bb8c191cde018418b833d106a330414289971c22096a4b1c9b112d2258c2d447f390761fca4f3c2d719f9269e4dc89a693cb233403f49e18f3e24ca4efcde71321095e72e826100c60a1c1a189971c22095a3b1c00d115e0a1c3b149cf869a0ec24e2c2d9032e04d23a6c76506861d324e1c3d9123f26e448f49c19a7e1d924dec6b908fd26d603281dd034226661a6818c92e3253c4dc898b12dd09ce13982c092df) (q (ReplayFast.packedGroup 6 0x230e4df88ea8cbb25e432e48bb92f619722e7c9670b9d15764ac855c8087230c021400d91760032459c8b3001922ae455800c962b09740df806104a92c4e025847096131a6c238c471000a11b20c4c1891135182e01b860a81ef1c3407b479180da1e421d3c695074d28b65168426937b1aec4de4abb823e2aea104c69104110e3e1c781be916f1e5445b46fb8df60192053c621014d2bae26a8e5c92eb1a244ba48838e7e220a299c6910a65068603381a090b70b7442d474381de1d0a351c67f0d450c8641a8320828305046ff42cd82520b32051c02f01452b76715834a95b711f4665439f80823482096c12d073d0b566ff82d4957f37fc68642cf9bfe0b3a1dbcdff076d2a9e01b8cce85a70d141694aa59bfe306a238c36108e111b61b08d7084530d84236421b843608a2251c43d094511be1b0846e954737fc737446b86c211aa54fcdff1cde0edc19e830707ad29263f8884a93e312a43408031088d262e6ca845c93031cd445283e7159e1ee4184878e92eb207c106494584c2018c6ec4943881e0f5a49fc5891cad24de30c861d1cf123f635a87e29197104c1c548af81ce01da44ac11f11b5220e17488be90fb018403f481d905e1e2a405c80b103a17ba3e1c2a704e91ed624785be8b6316c448446798cf200a23c8c021004601ac44147719326232a36dc19501de01f2346c261034d1896094873f1bfe018c45b85c5062e2252299c70d12d902c619e8646809f013c39f8475000a02c466a8943135a263c4a089bb11fa22bc0208693099a37fc03182870b8a1894384833d05aa109c41a831684131efc4168790824320fc47d404f800a02c40208693099a11d402786810ee202c400284eb0a5214d423a8cd5128226ec47e804f127e26e44998cd30459033604e80a100ba097436d404f88ea00140588cd5128226ec47e84eb0a6614a4046804f0c3213c424f82030eca207a027c005016213ac294853308ea33544a089bb115e033447e808d028604841048739128626b446a8041099a013c144868d02c9013e00284cd064602dc3da81630d6a013a3dac005099a0c8c05b8e5702c61a5c027c04f09290236031808d0f530d0c2e2477180622a322ddc11f126d14c638686fe88c7063c09c420988ea00140588cd5128226ec4ba88fd09d614cc29485310d2613341048121138a2044377825d00c6376443e4121800a11d40588cd5128226ec4578120871f09746ec41218ade033608f80311cd102c600285bf0162123c29440b1819a02c42df8121000a1a4c231838f099a11d4002857f08b224fc4dc8933091e291c53a868119a614c429a853319c216ec018889e8b771f1c39f8cd9075631cc3d48319085e367a239cdff076e0b5416b833d0711118e2df8005019a1a0453a838f02421a4c2668475127600c4546803f084e04a402d817b0f850e3e06685bf0242001434984cd08ea160422c893f128226e44dd893311fa001423a848f0d02334c29a893907561cfc3408939024637fc1778e6f067a37941c7436791620272066c0b110221a242df81210e7e001434984cd08ea123c29885290a66138c10186ef0cd20974066857f08b225044dd88fd1a061f1c3b783e705d232b441f40cd819a109c0bb40cd8d26160422c8943135a263c2dd8908816316fc00284cd08ea11cc23185310a5214d429980b1099a11d40028693019a15fc22c8941137623f4090873f0b7e11cc23185330a6a14a46ff8a47084e04a468c8c19076e0b5464882ed05d21dac2eb85d90dde0d9c13a835f00ca2242356cdff084e04a468c877102c503362df847308c614cc29a85290a6200142668475016216fc090873f08e6118c26e84e30a6614d429485310d1224ec3da86ef0d5a03323dac73f1bfe1dac405881d025e109c1db46ad8d120014523873f1bfe080c37786730d721ab435a84950482013c02a827500ca02740148603025d1ab633986690f6a395c356831892771cfc2138cd888e716fc0028693099a11d42c08459127e26e44ad8472927300c41c7439f9bfe0e7a485c3190301242668c89f087e337fc42883f091271dd43bd88930cb922fe344881f0b7a1dba248c8bf001911964dd898083b71acc0ed439f86320d5416a4365931e0bfe485865c83b71244395412182420d941cf881505b211d4266800508ca14c429485330b7e0bfc08f847500621a040ed48c1991a24e243ec6930e6a16041d38459128a264c4d7887d0f721e244158835118121f61f388a910562b3c1848d2a8d8f239409d439f88ea133400284650a6214a429985bf06ca048417f869300621a041d384490f8e24cc1f389b9105620fc4c58cc085ff047c349868910221ba43778671073e0b641a186c70f8e22a43b7833105fd1b1e39a8581058611641f6ccff12110e7e1f687c711520e7c3b743ed8d261cd42c0887d08b22b3c4a288a9114a264c3dc882b135e1e22090c3650b7e119426e84e30a6614d4294800508ea04841f687f5100a205435f80650ad6292a35fc68119a612c413286c687db0d9423a84cd000a1a4c2df84650a5214d429984e309ba048434083a70f8e14c41f3882b107215ac2b885ef00d6292c669802f12662a344dc803f1316076404b8708874f16047358d9b08b10486523868910221ba437786710ce619d435c856b0ae217bc0908a4886cb16fc23285330a6a) (ReplayFast.packedGroup 6 0x332264cc14d191a2c7c69f897f0d0632643ff8c9f896236ea64cc14d0d06323458f88ff07c631840178123109e0c6464c8179832a05e264cc25f00c2240c69f88cd122601fc23984a50ff22e5264bc4791282341c48a89af089220d46954c8d97d605342b784791316226c18b825f191932562ef85e106bd06ee10f81ba991b05740b28b2f081a30141528718991701846a1807e990b34246914c7d87c6112a639c8cf1279318e144870498c311dc6644c59926226a2629c82d0f112f3e3418bce9733135c5cc4beb829a05ac4c58bea934b24744d2425180be0d0412f828300ee35041284c1b8c86306656485589817384431b4bed894a15525f5c7bd17cd1bf637e8db697cf00bc34184791bde11225e7c7ff179d2f965ca806104be12944f288ba979f12c45e74bb9894a2e5237ec6fd04a907ee3418d4a829b053444d8bb903f605921bec90104b507ee0a6889b084e05342b7847906fa048c17787290e7e2a8c19e889b060e262c34a8be500820a0c03181c308be25246cc8e19124e256c05a83d503f616925f2c037024637fc023815d14190df60b2814d1136109c1be8aa70246053439f82ef15460cf444d8307062e20d420681c30c8e37f41ec437d82ca053444d8427029a15bc23c81230e7e0bbc551833d11360c1c4c5869506fa010422f8949124e0c5c20681c305060f521bec14d0ade262c23c889b006e048c6ff8065008e346418b830d141a10340b08a0301c60a7c217414d86fa2f6c1be814d16a31a6c227c7cf08d505360b58479029a1ffc22784d7188618042b985e5105105360b5847906fa053466a89411a3e2d420a6c37d109e00dc0918dff00ca109c02383b7173e053425e8ab10139284e210898692fb109c6b2444f88f2113c01b81231bfe011a227c43f12fa284a1bec16b13160df42274be3894a154a5f0c10901412b763ff8752889f1a44398868302461ecc2278d4b157e26a41838d2293171604494444f8d221a0c39886371c221e7c4998d4b13520cf41a58add0c8e20d44ff8449154e113c6db437d8d2205ac3de87310d060df43ff8d908a531e7c4cd437d8d2205ac3de87310d06048c5f08287131624a4025846f1a96018c335879f0c6e26a44cd8e110a521d641be8254931711e426b804113152f86348816b0f7a1cc4341803702462a9c23c858117be1d4c3fc8be1156212f4564855497c337fc5cf804697bf266c4d08d99064e26b64d6845e97b7109c17349cd92ce27325ecc58902412f5e252844a97ab0d943844bd38c4615425e7cb971b752f36143825d00c62eca5e5c13308d52f262f6884c978f0c9c4d083e313061ffc668875a977f12946dc4bbb8d362eea5dac41318162ed46294bbd9b0233525ddc53b08d52ee6025815d04512ede4808646976b0ab421c4bb385fe23fc12a4bb1809612241144baf9a9626a25d1c25d094a1b4a5d0c4a91c192e7e267847714112e6e0328df49733364c23049cb90f225644e54b978f3e25fa5cacac90c8615425c3c6430ab12cae13086cc925315fc02582288a531ef434887310f1e1d5418382d7076d04fe39982db027d0c56027800508ea13343418529005e0c54224893d05a22cac6ff8b8302522e544948b86972b2cac00284cd08ea013c294831517060024341802f089224f41688b928bd703bc2f54b9399de05c25c3c427114f163c4534b83805e01844cec683089224cc6cc845d0d2a213c32d868f1bfe24f4248899d023a1ee4213858f08112d3e34a8458969b1a0c0178449127a0b4408f8b4985ba1f9c09e43158a5200bc0278683000a2cac091816b062a213c213814b076d2c96427812300c22c7c66b87b3050a2c866b48aa2963f018412f8b4c943f039c0b249ab93c2334a478c913070114d62bf84588a53013c341800508ea13342df8529006224a42248933127a36641688b211bfe04a4427842711722c92294c9ab165600dc00285bf091e14a429a804f08ea13343498b49143e000422e89411a3e23c45a78b1f019b1a7c0664b4f806e019439683ab013a09743ff8b1c93171a542c087bd131526ae00285bf091e26ac59580370a5214d423a84cd0d262d2450f8001000611744a08d1f169e1cb45a8cb190c8d2d3e12e8b4d9632096250fcb2b109e048c01b80050b7e123c2948535009e1a0c23a84cd151a01042138065143e0eda5a4c0050b7e013c3418475099a1cc418a8001162d2cb63998dca9657013c39980050d0611d426689b78d2626da594c7f5114926ae34f81bf13552c9634988a708b92c8e3898ca69643047c68a4b1f809e1ffc01b800508ea13ac66a85350a5225041308d1f11e2033458ec123109e063c0d184731326103418c4b19867a0d0418c8caa962f1a4c4dfcd9308b926ee32e890c937310f40f084e8936f352c45d8941084211744d6c00108911da61848768935714d429480a0933b366422d857f1c9125ee03b897b00f1264e1c3838b13230cf416b8aa292f7097425286ec92f312ac2224969867a14341a5492980620c52493c929124d2476494891c91f324a447c400d92d2003247bc96911ed251e4b489468cbb264c32e4501932614024b3c993132122ce4d688b292bf26b44af48e3935a238a4acc9ad135524d64dd8ca2926326ec4ce4915937624d2478c9bb122923864dd88e0915726e445548eb926223c2021c9b70085)))) (q (q (ReplayFast.packedGroup 6 0x33b608a86830ed204fc0a687331a8a1a6c235846f003217cc25f8cec9a8b06fc34f814d0d22352c31b898d1c2229cc26a86470f2a25bc19e8acd159e0eca539c03706c216be024806508de19bc2d7492981de059208ac13f12522d443b484d5050e03a409f804b176211bc3de85870d3229cc3f0824304920a4c08a8a3894e70a1c5be8c9314e524a609f804908de1a3c3b4814d0e661a0c01784ab1a89200660589448ed31da44008037027e0d840a68b510286012c5d8846f125219bc02387bd0d2219fc399879f1a960bfc4cd89a911fe1d6469182b50c8d1da6400813f029a1ccc3418d4706862d4434882ff0c6e23fc71186470ed22e1a6a3c4bd037e17cc1d5801908de197c334868f0d361bb46a582870e162b244c68d31905a1c02400cd31029a1ccc40086911a8d1fce1a787f29a8f19fc6a34d57805e22ca6a3c4b1005e35163cf841e9a63018409f814d005e20045d88d178d061ccc49487bd0d22352c32e879f0c6e26a44d089331c22348c6db87530eb2112c41687f5056a12945648d310ddd34564868901016520065a8813f829a1ccc68a867f027e1a543cf8933100219fc23b8beb8952110a400cbeb029a1ccc68a867f027e1a54400816b13162e1c5dfc04117312e1e5588065165b346458bc1df1be913d634f803715620eac69e8559094a097438586ce827f04fc68a867f029a1ccc23b84a90d26133c68b413f9a2a19fc0a684f504c22cb41a1813e89eb2fac68a867f029a1ccc27a84790d2626dc3cf84d712662efc1d544f5962e200468a867f029a1ccc349879f12fe336c41f8acf0c8613bc6cf88a30e1613d258bcbeb0d3e00dc68a867f029a1ccc12e8d3d0082018c14384d70d26352c58b8751131a11e407287030e161c345c34d3d9562385269dccd91266344e349879e87572ac41d54801829a345433f87331a262002696c70b1141349e3fb8b22979f055c4c14801979e00dc0a683451a2a19fc3998693050a0d5c68d863700ba018c16d8e1115621a7c4008252965b266c596413f9a7e1edc12c800b027d349631185a4999323fc4818d3f07c623344bf8cd91991348607280de9a2b34840a687331a2a00dc34184770d26133c5cf89bf140e050c02080469a2b34840a68d150d0631844e089329a43053468a82db0e661a0c1a186930cba18dc4868e1105861d94323800b006e12f4558838f0e59346e34983570cba002c48682c28ea301046a5828709ae1d4268acbeb0d0605343998d1508ee346c02084d1162d346e23b80650be61a4c26784a51a2f1e7c58b89331131345634f81bf0d2612f42f980a11a96017403280e511a6010414384d70171344e23b8357099e001c58b41b1833e06c42f74ca981ca039c654481d8f76207267fc9491c3202e264fc3231a32077c014816300d6164c2f74beb829a1ccc01786830d261e7c499816b17b711e42244bcf8d0601840a68bcb8e660d5e3498c0b016505e63248558829b0d5c0a681791767048c39f82ef154612c4340802f19ae264663e88fe8eab31f44c1417986ae05e40a6806104c62fac4c88929154a32c45f589910f7a05e43988357029a098c030867f02461ffc5d9846f0cd61d525d9c7bd0e62012414382551c2623fa552c691106a0a146db8bdb04a926465f586910e620d5c0a6826300c219fc4c88bb3179e2a925d9c1790cd62f2a4c8c691050a2eca3aacc9f12fe260c69f899f04b226443aa493b8e162fb2394c32708890db62c885ee86af24ec0bc836d0d22048c177873f15460cf40a6802f11360c1c344806119fe24a4686872906aa0d5c12f825911fe25641f1820910221dbc3dc856b0ae21e3c32c844b094a12ac56482030aa21aec31c85ee9a1b1a2441a828504b623fc4ac82090f1a20443dc876e99ff0db42b7493b86da24ea67cc07b19c7350412a4be5862e0b523efcad704310db65f587310d061f7c0a6806104be2f943de86910f3e0bfc4cd88ff0eb21d4c1b6825897cb1f7c0a6825f00c22fac3988683005e05e409186911a961e7c17f89a9126623fc12c8255067a0a1c024846f045219ac2bf82d5060e1e3c3dd8be50956112a5f2cbe5183606540804beb82f22d425edce1113651f7e0bc8beb0d062f6c49487310d22352c4d48d231b6e0c1c41a87de97d72ec40bcc14d024605e43d98beb0e7e2a8c6718cd711fe0f8c66c856e99c705340bc8beb0e7e00bc44d83070e5232e43dc856f08f2109c34a898b19c624cc4ad8449088a168c32c84a50956188c3c78551135e33c63858ceb92ce339e14280d899c7269c41a878c99bf19fc3e087f70ea5336e33f87f70e1a1b3266cc47919a5335e19e80611ba533466f6878a999f26bc193844a999719fc3cf88c5126625fc664c26300c219fc01784b118c2375c03d86d30e1603943fb8b86997f00bc3418479197e11225f5c17917d62f6a65fc9331a7e2c9265ec61b0b2d32ce26789fe99630c5c3ef4c8d951e102c1ea4179991a05e449d4cab902233f2654c6450ab1329625984a29947129403f4ca198fa232264cc933089105e6646814d02f200bc34184790892328c4994179991a053434181790ffe12c46dd8daf163d05e60a68c99191a2c640bc8ca0994734fc58f4ca18d0600bc12f8061194611dc6504ca384be018465689031a7e2334489807f094a2e543fc840f070d328601784ab19e6) (ReplayFast.packedGroup 6 0x162c47f802912b20bfc03480670f3a1a044058ac9097a080a504c25709ea2e1a12bc1150ad611f44c58a5109aa30ec12b85970c2230f4315816484af050c26a8a09140e13d401b8125022a05340258591050e095c237802916da1a24334858700d2019c149880b053a0a8c3754a5188fa28b627a8037028626dc5cf84cf140e011a4dbc14309ea00dc1b08d44935b19bc02344f5822a13d42b7485588c234243c4474d83aa037a27ac74d09ea11e40928855029922be2cf8cd290ab294466a47c38c2a193a3a6c4f50d2604543a6873908f200bc092814d0686097c3b288ff1a7e347c1f1895f122626344908cd91a321a2442a8285135a1f1c408876f05fa22bc2228ac9094a1bbc3e18554935b050c2078833145a0f6c38081c102c605942bf81950c5a0e1c43185aa90ab13d4349811508f204940a6876511fe35fc68c814307c6336468f898d120623344af825f00c21d3401781df0b8615fc2c9858d02d2059422c8195099e01dc03f80e5094a37d406f85530aaa01b4035827d0c461c2c564880b0b561c0442a8bb48e9b13d423c898b0d2a1d34020845f1282347c0928765029925e600482c28e9b053409284f5131634640a186950e6a11e4017806104be1d9447f89031afe233422f84590012133c3a683070612077c0b181650abe06542cb807700fe18440728be289eb13d45a849558e361baa27ac14b09e922be017847d12f10cee19d87e289eb049412f84f5029a00bc3b28903119a0594406c05f032a22ba27acd810cd6197c348898b029a045409284f50e6a00bc030825f0eca23fc481895912be0bfc466879d10221dbc3dc81650b520654220807e8f3b1efc6294125822a04942b7461b80c60a1c3818d77017d182e02f818f034a039c03c45a38e1a1c0227ac02f0962053439a86811ae10ae64d789a91a0e35246ca4125822a0bec09282b916a211e427a8681029a335426b8941136e2ea468f82bb0c8d13d60a6811505f6049415c8b5108f205240a180370e72168c48a83e312ba260c59184f50b5a1ee43b786650cce011a27ac115024a0ae45a88479029a0bec0a485a307c6260c0b286810c4618ac27a45a38d02110e5f58ba3088505266698933127a0f8c69f88cf1306052215cc1250d02053439a898b057211e434a8d4b0f3e250449989ac85730454340814305f605341b0804b045211bc2c8858b0cbe19bc34785870d321e7c31b88c512fe38440a480370d3e011c0b480290ae2018c034806702ce172c2f7860b101a394a0a4c68100c2098c258802f1bae02cc12c807f0da61c3419e818f0fea3672092c1150d1205240928739196a32e43dc8b5108f2059431685ad12b6366466a41258292045440f868905f6262c15c80370d3e06fc0b48e53151e086c0b3833d024a11e434a80411b12117a092c04b08de19a42c38699024a1baa15cc98b029a0524031811505f600bc2d184790d2a010422f89411a3e24d426b864705722ea22d1c98b029a1cd40a48115103e0bec025846f0cd219ac34785870d3232e414387b90b4626bc3c4882d0fae186c23e84d501d22db46498a5e8c37304c0b386f88b470a1c03189010f2a172c58a8d8d075d052608a881f0d120bec2d180370d3e06fc032816502d234f454785f3013611f431582ab094a039430d8cb5086e052230dc98b0d2216944ad89611b3225541938527088a1c2c00086eb08be19a46c045a3822a1a2430d873919721ee46c184790ae232d401780611a32050c0a6869317860c1c0a48285106602cc47f8d1f1afe0f8c4af898d088a1c04252870b0b4612ac2aa857f0aa204040b181e10c9d168e34984590b46133c5e941498d121ce42b58571197232d40a187450b86164c3ce81650292193c3168a0f14222e9c35d8c9e9787360c349847900c2050c0a68bc30afe170c1a28285106602cc68f892107ae2f1620881648b87346419185c297872f0c1a28285106602cc47f8d1f12be263449085a30e0221d41eb4bc386462f0c2c981650c9e18b45e24d95858a002422f461b9316018408a814d1b2a051c23c86910e6a207c17d861b1b3636844d7800904121e4c22f883512822b3c68f8b048c3711e468c881f02860bec183830903be058c0b4816702ca157c2cb86110c36368c56788a5151e101c38a828d0df1368e416862d18a1368639a8d9b121a26bc1628209067a0d146cecacf0761366e48080b3160a2b3c20e87bf041218b47134d958d22262c0a68735022a207c17d8d810cd6161c34c8cb90f7236543c789af120202cc6c68147160b0ec4547833d160936561848d8d02d2059c0a386f9151d364e12e8b1500ee348613e8d209b1b2b3c20d87e2974712941d54b238d3e00dc34087f5102a2c8c1d58ba31a792fae340847d17d536264a08d879a3e191a6c2c83f158511ae34d846a9b071a6c6c0c04908dd116e020847b09a2116a6bdc82b0f6135d6258802f089535c620f879f089f1a3c348844e9adf1a8c70d8cde9adb0cc42184d69897a2e526a3c4bd19db2ac439648d791ae0f6a4a1c833128529ce341880988f22a323b4c68317b516be2ff8572827f20243f94115827e04545a8436586ca1c0a08ac7690b5e19fc0a687330d2204541b28aea822b045409f8a728b5f045401b813f06c20534399868319da0d0c5a886910c6e384432385ae9a8b012c023866f08dd)) (q (ReplayFast.packedGroup 6 0x1c4e38984cf0e4611dc61f4d7788ee27c26b8c1830895351618c834b17a5343e16886369a13099c396432d80620cb265ec27d192720b42d14c5386962fae17489058e7e2a8a475c67f0d9517ae0e5830b022a00b40c885eb1a32077c131806111d6039406f8df504fa007c12a85c311fe1624479c3e319b123ae03081df0646346403b88c5118e34fc479825504b209f419e80e30802007c20585c3040218b42c448578f96395a418c27d04c60184006890304a9208609b873791c623222f5c115032200b40e586910bd6077c131806101be039403b88c51192233469f88e304b20cf448288470e5e1cfc33f88ba8bd709f4416870d0b9f098c139c0610289072e0e581d504e601940df855d834e22c41a4809a84e7072c0ea841d04e61d141858d1902e212bc6fa801f00da01ac2e185930b1a17bc0d582190c7e330c267847b095630b2257c101099e18a423d821518790d2600780111be9072e139830b0d2634640ef8347039601945c3847701c637d4267871104fa03942f887c50e050d1e1a5884f108d072e08a8191005a09cc19181df1a320c2c08f813711c225741a481cb068e37d2253c02d079f12ac2f54349822a00b4030811f061609cc0ef8191026e237c455821d1a321a4c2bf845308ae170c55b801f024e06dc07188210bfa09f46218c3d10ae1c220e5c115005a0644139811f0646077c09b88e112ba346418581cb01c60d1e00f81630b1218b40fec4790b49072e016819100c2047c191813711ca1dc4072807704ba01e447088f311be22ac69f821d05a209f412d833d06920d1c252811f03221a4c25784a70aba072c384870108a21c2c1e781508397077c41588310806173c20588eb039607f22aec11f0e6e15725e9c84f05a92f0e6878524976b0d2c42782ce8a8f0d2c18b840084e70c2c139841d03aa151c1a58317108e24240b884030e9232f2528c7bb0e621e222a3c2730616151c185869104e61cd4528879d02e129464d88da702e21efc23c85a8945b133c4b745478b0205c2139c691145a294440f868904e60ba439f85c10edd09ce1858d1903be09cc0328b871bea11dc26780e512e217c2139c115061620b45e181df023e2944344881f0d2200b40308191176a151c39a811f17a60c1c3c587b90ede0b5c1394bd38afe34640b1801f026e038c46f827d043a22ac22b8708978704541858691105a2f4c0c8802d03be346439a811f14a201845e18bb50f260c1c0b1801f026e038c6fa88df11ca09f4072821d1a7e1dc438080791b262f963858be3894a05425e9c1df1a3201945c38df508ee133c07285f11a1e11625e1c691145a04ca2a3c6710a8e239409b4547832200b44b389010ee2364c2a346a1832200b408f8689103e19ac3b782d7027a237c4728d3f0ee2364c3504bb5822a06444d880f11769151e37586f10e16129438085eb04fa151a5dac115005a2ea608f81368d4300b433486eb0de21a9c25286a10bd6151e2a380de94a30c2c348882d0f761cc45288ba9135e1e242bf890897531cc434886830cb929463988691022a047c16e8a51170e11dc2044a51805a064409a88df0d061e7a516c82d131618b43df84330b4e256c4d3879d04121cbc5164433886636da185c1151b060124348882d06161c3452881d5140600b40308263028a09f406f80e5020212b403d88cd130e375a528cd81009208a42bf866b1b0629445d84145828a1c025d1c6811a95294641686910c5a28243ce8db7041228b639a82e9060e0d2c1674a098f7e10ca185cd810cd60c2c4fec34b108f04a45f2430b8092360c6c082290cd20c2c0ea8a030d3219ac32f811517621cd40ea841d0afe20b434887bf0f3a211c4d789a912ce24046a4893113f9280e03288b11be9211e348857f0e6a1e744d48d49136203c44d78901023e075420e80610b22280c19e834f058a096c423830704fa101a501c061005a207c0ea841d042e0ebc3b7825d0fc60954197857693fb047c16e85850eae0b0c18387f5067a100413e8701136f2c5438586ea861715fc34c866b0cbe1f4418589b7103e0ba42d98cfc936f20b434887bb0e621e240fdc1fb13510c2e1a584f50e62207c1748cfd059e0c2c3f147d18afe1cd45d884f58d2218b43df879d086726c46d385a687ab12f405042b988f215ba092c433048610d208ac115024a15ba0a6c2611ce9049615c814d16a211e44db812519aa06be3e88940824b04940a689b7067e045415c8b5108f2050c27a803700ca34644d68a2d115a2ac420680dd1bea07040ec81e1035e28241ea830713fa011c1ac89fa93fb103421e843f13fa280c0ce829f0fe210d456143d584fa10341ea8925120232ba504c68104fa2ac403286931a7a027412e84a5141223fc69f8d1f1afe0f8c4bf8921088e1b3c1ed80010dee1172504c25d195906be27a8037097a02742a98555035e193c56449b785722d4423c89b705722d4423c84f5145a2e1a4dbccd51282347c0928b2302990ae608a856f04af0534092898b04ae0ae4184833f0e6a1a4441a82890f2626cc4938cb702c90ae60a682570612049419f898b0e6a1a4415c8df0935b19b44d642b9829a26dc23c82b884af095c0a681251412294423c8cd51282347c591c3430c8d29460a186911316053439a84f5006e049408a83610096018c1a1846f04521714334866f0b22) (q (ReplayFast.packedGroup 6 0x9740c782d7056e323268dc693022a11dc6bb84cf0e1e0f244998c3f085622346cc8727188a116434b857f0641329e06388711b06063401e870d0e262ac46538b969a2b31f44c74ceb83820862653c8330d2601942088451068a0a145f6cbed07b511460e08d191be9063606388711b06045401e845103190f26349811508ee35dc1a684cf0e1e24cc601821d07921bfa0c6c693096200c43e98a25050a06340c7842d069a2fe63248a4488a3031c08a811f08a12fb64ef8700927f0c1c49f4af7806233640c18136895f1c3441986cf0c621c02228c4b10d0200c46b88cee818f11445cb803d08a20a140df887f103e21c46c18115068a12bc0638ab1097a05544ba80a10aa620cc20886b907420e5c5fb89bb8c2a2132063c477099e2fe45b68397071a2adc60181f503d6297c0638af6895f1a4c40f86890e7200c43b787b90f961f1c23c862d106616b44ad8961043a0c9c3808be508890a6e14d870288a3018401e834510e2360c08a811f00621a4c059828511fe347c6f588e307c6355c4c68cef095e19646308101183220cc384870108a21c2c5f68446895f21c46c1869310fe207c3448739022a047c018803d05860b5c3b787cb0f8e11e42578833088a1c0425284ab0e161552438c115023e00f434888710d021cd41a289bb155121c66758ca70d2221fc01e8115103e0c2439a811f068a2aa44868d4912ce26a449081bf106a0a1444b8ce70f160f5c438815499d7045401e811f068a018468a8aa8994f00f418487350d22045408f8049045220d42bf8ca38f2626a46a48ca1868a2aa243fc115007a21fc6c18c7385ba1ccc34183451a3521fe08a87330d0600f4348830910fd310632b86ce978320bc3df878c972f34640e78a028e8712943a14b2d866e10da58bc30b11fd2aa639a830905892a1e358872a838b1ce421381c4944b20cc504c70d0ac9281e69f8cd68ca31ccc16e865093971c2c3868178912f133c2e9487f8cba24342c247f3906a1c3420887bb0fee272c52847d3850a018413180508d43350403f4209906a1a4c1f987bf0b4e256c4d3878904121cbc2ae45cf8e6227fa2e4c5fd0c99159614285ce8abb0c1c18481c48a8b09744104433906a294467589ae88030514481870b119a328c2aa43f38f7a10ca197c62d0f7e10cc504879d04121cd418381c582520ba41db40d3976215fc3e884f502521cc440f82e919fa0edc19787e2807b034c01e8065022a071468c81df170e038c13e834c879f1a0408a8031157a24cc3cf87310e6635121a6cd7705361152111c693099e11720e5c67f06ca1cbc39989fc838b00f40328049038a2c5a09fc66b0cd204fa0e2cd830d2200f406981cb159e0454558870f00621a0425481c5089624cc1f1879f13061cc439a86cf05d20d2c0e4c25d075d071634087f5102a329c3988b9681a700f403281bf01a607542ae40d3807a01940698b2c82ab12f456486ee81a7072c0698693022a00f401881bf159a01945678ab108ee133c5cf8c03140e34640ef8af703e607ac61e8ab70d42023c04386f10dde00a433486711116225c0a98155076a31045e0877f1875034e01e81bf03962b340328acf06c2360402482290cbe19a4335866f0de21fcc25f84b7038a37d406e81e303ba0fcc2f783b30aca025406941c586c2022c0478029076615941a6836c831b098c03084b1005a0394080807b18e635da01ec18d09621a0401e81d5022a00b40308263089624cc49e8d3f119e0954690807a831b00f40ea81cb159e30640c684cf08ee2bdc6018417125638dc0d5c1c50b9207220c6c1cb007a30642558061159a075408a802d159e360c6c0804904521a44334866b0fe62ec42c8858b13fa063423e811f0e6a1114499893d1a7e1edc3cf88cf0182039406f8df504fa01b458a85ef035623a2060c07b00f209740c788e880a3338c03f403d807a12c43408115032200b40308263194201fa01ec1cb159e045456681df018236341a4828b00a2046c01e8ac90446089c3778a8f075e12e41a681b681830454016819103960f3c34986a103be34640308acf080203042a246a18cfa198c34489fd05ba1ccc08f86519a1e04f22a2cac9022a06446fa806b1836156423c863d036e289454381ef15511006077887e818304540e58acd079e077c0308191005a2b3c072887f1592030420088c500ee01e412e84a50ddd100608a81cb079e077c68c80e300d62b3c2a3810301fa2b243498061032234fc2a2825d04de096419e8401060e0c8c328832d0fa61a8435b45458f6e047c5648acd159e1bbc25c8545036e2294474883f03371cd43cf40c181ca34640308191005a09f40608d9b094a066a6cdc061032200b403c8821118a097469f86eb0dde096c339867509720cf401483b3024e06da43fc115099e11dc25584a715ee300c46381f310fd0f3e03081cb159a04540c8802d1b0219ac1e788c911c62ea44fe43cf832200b46ca83cf15913656334865f0dd21bac252825d00fd0ea66a0807683371bbc12e83a8831b077c093806b069a066c0c64c198c92040460c4d9385ae0eba67cc8e504ba1dc403b482180c233e22f5c02d104201e21d4cce300ed0c2e471813683970c2c0e585eb03aa3464501826300c21c343408dd712fe260c69f83e304aa318413e83a89b1b003c00880e28bd7072c18585eb170e) (ReplayFast.packedGroup 6 0xf460c8115032e040416f8919081e232a48cc19703aa097c06f827d00c20954478c8f111fd1c4e38981150d0600c4366803d12322e5a48dc477089124662558991198d23de0cb81388e271b3408a81d500621a0c3898a03007e012434984cf10ff11dc5464713822a1a0c018803d0956065c12f844b00c233ca369c03d022a065c0168061095601fa366c115007a0b7c43f840d0d061c4c3ff86d30d9a00f4130871290f717f40dc47138da600f443f840d0e261a4c47b8ab1050a12f42a985550c461c2c56488330ff221ec4e3821d0e0123de08a803d10fe103450446d3822a00c401e819305be1a0c3898477089224f416881388d9b04540c9838b1232246c4c288f70da61b34252870b0aaa15440728623040128260c982df1195268e56486e891e3238c09c48cb998e0d0412f88a79a7e23c2198c40d15422aac51382ab066210ba43fc713007a04540c982df00621a0c09c88e511c60c9c48b844b0ed211242528477170e12c412f8b950ff2232a389c03d022a064c16f8d8317621cc43de813901e2268c2d1c6830eb10e261c48e33058508260188bda818f10942a9403d8412031c01e81c48b1f20cc2d1426d97ae154a098c8330d26282201ec03d018e0824453826d172e3324389403d807a031c104884f084e04a416a8285076e0e341a9833d1bfe04542c78031026221fc499893d1a7e0b4412d888d801604ea43fc8a70d0221fc44648a7818e08240e2803d018e0a1443f8209109e09b408a80310d063464094842705aa0edc19e835307320e541c688a70262073c5cb81630afe162449dc7c117cd04c668c81310afe058c0f0884d0f6215e42e048a7959205543778061094a264412d4131882204c42bc8588826320cc60e8131109921fe063820904da0f2408a4713909e04a42138b9719ae0b521e4c4770d26133c0e2832f9bfe00c43418a8d089224f4094842705a2229a104c03d04da08243898835065e0f2432481010ab21c2c673898f07c624ea1e4c03d04da08243898835065e031c08a83c90e7e0ba468c8129076e2a8c19e887f10e3019455881591be90f2601e826d04121c4c41a832f10e20f2249dc71304121a04446c26d022a00c455e844b09622ac21e4c731022a1c4c10486810d2209b40188ccb0f3e2ac44998abc865f11dc267870f07920cbc4468c3e90ff00c425882630322322a389c26d04121c4c386803d022a031c348887f12761a040188bc102021914673855318a3263c2528c7c97831c34417841102522ee6174873f050a339c4ef8a9e95730a145b48c2505460a4249dc0c7022a1a44104803d10fe1cfc340826d006211e44c584490aba24cc4d38bc090ff1a0439887f70f763642438c115006211e43de898b1bde1da2253c061094d21263328583802e011a104c0c70d2209b408a8031007a082456685830e7e0ba43448cfd0faa11e44c581290aba2a8c64b833d08be001c6864583822a00c4341873119661e7c49987691772112a104c03d018e1a4408a858305d2207c3448cfd0b8208240638115007a1a442c182e90e7e262c0948b970aba2a8c3f9c0610dcf0cf46864209807a031c08a86910b061a2440f82e919fa08242e046438d7601b46524209807a09b44c5862d0411160e41a80310d061cc46a589ff0f3e26a44998a5119ee1122197c477099e3112167c6e70bbe2122136c0c7007a04546c18d81009208a4348865f0afe09b41678583065e19240808553094a21c4174881519fa157c2ff8ab8865f15fc41a8115095221c41748815065d160e167826d1b061a4401e883514122e5a167c26d009208a42bf8d810cbe360c348803d106a031c08a82cf159a3064106887105d20cbe67e855f0faa15d423e85d10bae17fc4288c38841b19a432f84a509560832167c26d1b02197c02482291b06031c01e8115059e040419782e9103e33f42af84250b6615d4219c4b90aa50cbe1368115007a031c6c18d81009208a416781010afe1a44219893b10e10b3e2bf865f0d2220d4388843305d2207c67e855f084a16cc2ba847d0c52323c628426d809208a42bf8d810cbe360c34880c7007a045413682cf065e160c558864305d2205467e855f084a1f542ba84bb0aa5190e41a8871094a154c31183f30c85160e2bf8115095221c4174881519fa157c21287d50aea11f431585ff18610cbe1368115006200f425881910fa50b3e1368049045215fc6c0866b1b061a4401e8835018e1c343f9841105d22824032832f15622dd4228827d01b22fb44cb833d124e0b3c18383dc865f00f46c188350d2236041368049045215fc386866b0c5e1c8c19785830dce290c63f432f906a0cba136c049045215fc6c086690cbe360c34880c7007a04541368acd10fe06fc37884a5097e21c41748cfd0abe2ae62ba87d490ff045456686690cbe00c40c8887f15920a1403086eb1b2a0974671487f822a06442bf84ab10e20ba467e855f084a1f5423e862b0aea180c55c4871906a04540188683089624cc4d38db7176109b602482291b021a64335865f01a6360a0c6c26d049d031e01e818d00ca21fc4388d83018e329c68d8ab108a21f1c40a86930d0204540188285191a190c2ac870b0e4234844158701131e0f8c55e4d219a32162406e80fb0f6132361a28681023e00c423c8449126624f469f891f0f3e0b4412981370276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x804200c03901ce04540c88031015210043eb86010252314a300c039022a02a426b860100821f423ebc03901ce045405484d70c02017c02086830e261f4608f89908e271a4c4fe872f0ea1180608a819108f22adc30181b70bce15d22dac98511c915460168041023e1c4a27ac73305fd1006143805f09ae010434980b911a634dc463899500ee01e43628702820b047c49a40ab91aa35fc23040a9807204545a8804b176211bc33580a9020a00c4055868106f2237c49989c70896129425880c70212272c2a986230c921fec41687bf10ed0de669f823180c60a1c1308254818f064c09b81390b76047416b8317076d02ae08a8bb1020a02a4025822916a202ac25e80c7031b12f408a898b01ca04240c9818d159210942a840ab822a00c408280a916a21a4401c823101ca039c055882d022a065c01c805f050e097c20089188463065c100c05f04be0ea448c418d8f7e18b420985a7040223e44b241058152012c114858b176200e408a84d508fa10942ba8c3d0c02180c314862b18862adc56b8379180502a6025846f0d32161c335865f0452162c5d88b5113161a4408a89fd0e6a00c42da80a90d0218dc45d865d05a210844d7844b0f3a12942588acf018e047c082810b026e04ec0c782d705ba20543b78a8f0fae0632054cb511762012c23782290b1619ac4fe85b5022a00c439a87d109ea02ac05484bd02f306fc11840ab959205e2054c9b70072017c5a88bb1009611bc34c866b13fa1cd408a80310452162c2da87d109ea074408f898b0d221e743df89af0a0202ac054833b160126de01c805f16a22ec4025846f0cd627f439a8115006208a42c585b50cd2197c4c5869115421e7441689b7135d13d64c5803909ea2b24550855501ce12f23e8cb511762012c23782290b1619ac4fe85b5022a00c439a86690cbe262c348803901ca2a843e8879d105a04244d7805f136f259c480811500621a4401c82871a2e1c0440f89b6954319a432f8acd15920a1c37486eb094a151425e45b5822a00c401c84d508fa16d42bc8575103e17fc1068c2c951b017c1438ddc941312940504a038d022756018844a825b213c096471380be1c4c48c49918072017c08a8031050e355c01e898f195226443858bbb0d261c0a4c8c691007203946548c1b0e1634c22f5c0e70bd511ae2bf898b08d5246602f82871b611d8e14382610ec52416199830491670b5c16f890490f7310438147638e1e135403182551a7e347c4bf898d0e06195c25486ce8e2b018c05c4713801a240a257c06300790cc6031876284ef097c03b40819a3e172a01ec0b91166235201cc03d022a00e40cb8193172d00e60408065010e00f408a8d19172e0cc455880dd1bea076425784a50aaa154c151887b0142027401c8276895f02040328d1906622ac406e80870d022e5c3898a03095e00f2198c081172e1c4c68c80650662037413e87148663021c2548081172e1c4c68c80650e2a09f40718331099e11dc55b808f18591c56043870f022a0d346c18bb11316036423e898f12be363a389c0811a32021c032803d022a2e1c0ef870f09520984071827d0d020d343678bb1130611f41f189f08dc30534318c6310b1d12be13e840d04c21c4c2578235046608dc13b86e08e2709f41308291095e0a7c14e804c886b098465682851a3e263422a4081810e12c421a80808dc310bc02643dd87ba0f6c183833d05a91b3616c833f07010206043803d022a1b340ef86d3120623342588080886b00f408a802d0d4107f607280ef0e99021e04386cd007a045450181fd031e065c0c98065156212f460c8555013a1c2c007834901ba07040ea827d081e20cc1698bec83fb280c04386cd007a045468c81fd00ca2ac425e8b87172e37d422885550aa60a1420681d90e161c74564887b106610d438989d50e721b845f64713906a103421a82cf156507f608a802d1a32280c04386cd007a097c030871303be1b4c47f890312be233403b807f01ca129406f8df50aaa154c13e801f0e162b243118145105a360c2e1857f03fa1622369c06104be1d9436982588e270a1408a802d04be018466386a112061294466807701ca15543858ac910660512369c33d0e7e211a043cd19123201940438df503b22e5c01e811503260cc42678477156e180c0dc43319a32056c1144087941200f408a8919172e064c36986cd0d12039407c80f5132237fc39f8129008e022c01c8089010e1c4c40886ef0de21c5433481e71b020edc26782d706611c4e01e840d022a064c38949918da624645cb8285132128265cf8360932300f408a80311321280e34786931b0124663698115006200f425581970d411c4e09287128d43331c030825f0d411b4e36681151a32077c48c873f02520c5c48483b706661b4c0328b971bea03d40bd81328da72464366873f108e0cf401e825f00c2350c369491983be346408a8031007a24640328b9701c609f44c8c99111be16ea4c8c03d0686045416c811f1b3234fc3db825b0586001c39a88cb1b05246601e87651a821b4a01fc03f0092232e23b82228da700f412f86d28e271c443898aae906304a41db4713807a1cac12586a7086236042678aaa8d9b1b3401e811505be1c4c0188b970cfe12c41328bc7089502061328197005a020403f80e50016001c41880de8e271b345cb86cd0e26) (ReplayFast.packedGroup 6 0x339602080b8963b018c14384d7008202fa2a4c53d0a5602a229bc5490a6e02a24c4c57b19c9152e1a282e88717063c3fd8681029a25fc4c4891d07162c741c382bb8576344a21cc337087114e62a585390071338e29e852b00710e8e2a4853700710e4e1d183931545332e3f8884c976b0b5c16f82dd1769332620987f9070d252e00d894a99531fa44264ca78b860c8c093812b0f62210c2f74c978d1217bc40586b90dd1323e23a8038991b11dc5a645f98bf2131a4abc1d512ad322e23a8c7d899a00e2621c2db19f531063fb8c3d8cfe1d6a33cc6770cf12af6184882f157a2aa261dcc0312050796094816303ca0b52616c6950e6a22ea5eccbd913353076397884f0eb611b44cd481d8e62207260cc0311831306e2a58539022920de18b883698331a0c2244c03806200325edc4b70bdd2f6603188aa97af1a0c3ad4bd3823e0b0416282d9067a2b3c2024bc98afe116434a8588978f0c1c0b14bc18e621ccc29d890a973f1ccc1a54b95828626b44c84b0196022e0c46f4b0180621a0c5808acd170624cc224844b08ee08344c84b8393ea2c7e2778bd893eb1a0c4fa4b0185be143a56ec6810952112a55ecd4912420f6255bc0ef0956147a48dc6830062246a555c0370cfe1b2c36787ff04ba1a7c04d4aa1806204ea52fc2490231294e2f1857a944f1ccc16e8a26949f1a546a74a27823e0b0a139c6e90de21c2c12e828504e5279e29d8432939712a4291405580aa124a4dbc40d03261b324c8c489162523e609b8139023e279a46ac0311bde1112265c6471c0a1c22262c4cb0baa13123c8c06d00d61e442f784c70d71225e4af85aa90ef09f412d42f780c634e412d421b849e1be417b821a90af19fc56e4823891e0d82102c5c90409202602f87d7805a041210ac20b042a058c00f8df48e971ad43a585bc8fa3182441147cf8e6220d43c44781883a100a38ac7cf16111c4e4b387028ca313440208cfe86cf069c1b34645831e064c1b3410d800a04322afc2870e2915565588df48aa713a4002450f832604e226cc5810d26335422c84af899a133c5c3446d8d2a1e7a235c8e10271116e6bf898f09b1113e4a7821d0dfd10ce34d8401809211c21e7c69319aa0a666ad870884a3135c66a8d5b0e0908fe34887350f39050641581410bc22f22043c0a9031a021a114c765163d043634d87cf009611b201ec03900be045401684d7008202a4144811f020a00f44c6810d1951063614c8235052902f601c81810082045405e803108ee0f2466a811f1282018c49a40bd8072060426b80a90512063405e8d37132a225a0c6c039030202a44c5845b1afe263c44b4181809611bc2c382290b22162c5d880a916a220d406980390512045414c8b810a1e2142086c70b0e09034e01c84d501a62d440258bb10452162c08680a9022a00c401c80e5031a065c12840d3807213540258bb10452162c069810d822a15d4212843281a7012c23786990b0e19ac32f822901522d4441a818102522ec408a80310072135414480e515420b3c3df80d3021a043c0968297047e1f8c5c74181889e00e40548b51176220d4184873508d61e4c4d789010f2904b612781e705c20eda054c039022a02a4349804109ae060409686810c020f3c26b80410d260a1c130823111fe34fc68f8d7f05fe25fc4c684611cea1c242bf878112150f3e08a8039015204b4349804109ae1a04300818102e20b6434986810c0200c40c98331079e25044c684610afe10043ea81210e6a343c09c44018e1a237437f83230f9635ea1e7c8e10b750d3623b8d77036b29b466a412d830204b408a8031007202a426b80410d260a1c0da834d00c60f3c05c80e5080211dc25e85530aaa191438581930e06263c4c688e31a3e171412a836b02711006031803109ae010466a899d12821cfc68f85cb108d0f3e01c812d036a018c054811500620d3418b8129050e135c020869311aa234c69b8d7f1a3e265422e83cf08ee35a21e7c4d70d261714384833d105a2f4a1a6c4d700821a4c23c8a7319aa1cfc4a088471a3e02c20dac0390302045405482d9068606d40b880a90072135c0c0812d050e0d0c08a82d9036a0d341e7803100821a4c07584bd0aaa1c2c0318105131a1c0a1e7ca5f1472293c23b83e11836294c209855e869b045408f80310072010407284ae836b047c26b80410d2611e43008cd50cb225046a482c2830300e405484d70d26045414381b508020d340c0812918a6072c38683ce83031a4c02084d70d021804143803100c6047c3498105001a25044c688bb08c21c0c39a857f0e1a0c8c0c0460180622022200c1b500720a1c08a80310152135c020869300c618044fe8129068e314c39784010d06267423b8d4b183626347314601807204b40df8063036a045401880a909ae0104349811f020a22ac4a088df08ba11dc25e857d014106d601c80a9022a03940da45518ce219a4191858910ad0cc608f80310ca106d601884d700820cc4005811d023e314c3418712825b06d40b881150c02065c01c80a909ae11e42a88401156e04b430181bc8c0306d401c805f022a00c405484d70082157c66a8941126a041408e8b8318a5157e23c81708803045423c898b1876157c2cb85d10ae906d601c80a909ae04540c880e70c02289c52f81b508ee1002300c03901ce04540c88031022e)) (q (ReplayFast.packedGroup 6 0x12a453b80050092078c6fa861714d21bd410541e380ca01b425685f914d106663da8049000a02144ed810d0552037c06e8065095a066413181d503c628bc37a8a30838f1ed400280850e1e0f1c538417f8f6a0014042870f038e13540bf41c78c561ed40028b970c561ed400280850e1e071c08681990e99071e25684c514d1066604289db021a0aa41318285145505fe538810d050e28e2086c2a313b5006633f847509522f3c25487b5010a11d4387801909aa05fc0328aab13e224cc4fa810c82ff1c3c6eb40198e1e375c0bf89db0546090c11e82ad078e33143ff87f509521ed4002808508ea1c3c00c8aab13e224cc48a8d3f12a21484690867f0e1e1b3c12e80eb034e30dc1d9830312d1006600c80650a762bac3488d4f131905fe33f84a90e1e1b3c12e8cc50ffa1ffc3fa8d270f6a00140428a7118ae13140bf80eb034e10b45658c370766305c0e38aab03321ecc24e88c3098224b412b8416838f15e42de8a43115105fe3da80050e1e12a462b84c5010a11d4024806501ba2aac13e89f11266087426487030d1e100208dc97f130636641f188990445023e52187d50651022e33f87ff1655021604284d508ea1c3c0458cd50d2635fc4c78d348117021426a80e508ea1c3c2548521129e0874575810c810b046c25280e508ea1c3c0e388b1010a263c4ca83e30f56148429384cf0c5627c40bf4085810a0a1438780d908aa0432042c11b038e0244458808f0116021425282a70e1e10544a7895312a2366410e87b707c6119426988230f8a0124429826113c62a4436786d10052064c1bf865906e60474161812290a7071c20a894f1b3208744a983e309a61f144a884650092001408d8085094a0a9c38781df021a038c348827d197a1c04567882b10a61d2c45048538fea23ac40a47c580b211d434984cf092e11646d984d90d6a15fc47d44d388ea280220ac1c71162046c25282a701ca11d438785210a4e133c311862b0c5e05fc34089f112660f8c5c189830faa331436787f504c20ca656788a8854f0abc4ed427f899a133c02480e2838f131408d417d8f8a148208dc70f02fa12b408d82a7055e27ca0bec0f91162276c429817c82ff00dc5ca417d862a1c3c2548c57099e039423a852718b6254c52183e313e2058208dc0e5095a098c08d827d005e208208dc4ad13b61c3c02c811b04c62cd4502800518ae134c5b98a1503aa2bf413f827b04f210741108c0f175a0ca420a892b1c6e071c0bf817d17f60e6c5604a158e1e0a145b94a058e1e12b407284750d26133c2908c57129e254402780c901960874232867f1a9e2bf45b986ff0f3e1b3c1e9873304ca0d1a4f9c26316691bd637a8a4293b71acc39340bb89aa02ea4ecc4ab08ee11124e9c68905d2221a4e8c4ab0d021c3c13286ce91af354c2a681148fc304dc37f879192ce2392226c4f1089a294a3bec8d701691abe3578a5514ae21a452c46af8d5e21d44368a7e8d5f29dc4358a7a8c9b29f443a8a8085e3193452142578bae17641b140bb851235e405d41ad9a322e6a0b0c04b022e016c24c86a908e218446ac411985e2045c6ac861100b6123c23886990931045e247811700b2046424c411784ae208c0a1862b022e03ac0778d19135a01940238633091e004438a8471161205840ef830913e5045e0a1862b13a627440d68257022e00a4178c48f009506b6315811514c611ec00841178c560c542478a6f022e1354255806d035a299a12bc2f1091e046602587150022095c3158247049a1abc35986a90d6a11c42c8858b023203bc08d84ab14f229bc53387bf0f7a135426280e1102222a42ff8791098603742f4885107d5046602587150022095c35484710d6a1acc126824702860d8431580370fc2045c08c8047154e019450b8a1b143213e450a808f13b2056c0ae80e313b627cc0f5877d061228141f58a1c8fc303ac0238a170a0e286208bc0370022050c1b0862b14de274426a80468023050c1b0862b000a0044123824d08fa283c08b8037008e03ac08c8a62822f03bc08d8a62802300141b0862b0fc203bc08b8011166211f45314117828618ac23e80ef141e298c08b80c48fc335a4002814300961c541b0862b006e11f45078029008e03ac53187e11aae05a43f147e19ae2297c3f04b31800a050c02583610c562cc401b8d4296630014266814300961c541b0862b022e13945988d439a8600a26b8c243048e1f82598c62b006a046c23e84ab054e0aac115897118622cc4261825f0c0e204c547c2fb151d35a600284cd0286012c38a83610c56350c6b48029006e00d407784ab08fa298c6188c4d0456046c24d84c30f7e0abc1558813115135a631580051a8635a423e8c4c9ad30044002814300961c541b0862b0f7e1ef423e8d57008e03140778a629aaf128400280eb14c6045c0418085186212a4408868909da1bc430c866908e1350e23e8a0e8d6f070c02345ed89161ada1adc4791c850d661ac85ed06b53506669859f19ad34e6091873f05de2a8a698c607098e068a584c049173514ee29d8b0881a7133406949fb8d2220d4144870891f720ac47d42b3856627ea690c04901b9346e359872a92e312ac38889710a39328608f8ca09a2f00047124cff8c2613b24fbc4a909aa2dcc4fb8b7a99f70a8c395823b052518163888c750c0a2e02679c3a50ddd) (q (ReplayFast.packedGroup 6 0x12423e870f02361334097891512a21474315868107c6260c34686ce84470124387832b025d0816024847d0d02006425481e30e1e026c618862b0ac6334c3a083e30fea260c36789d104ba10b40d28a8e81371a04254811b09ca1c3c26084c50c0e019401b8aa7040a026c12e86cf12fe05fc348819a840b1314024811b002222c20fac4a902361334024870f0c461a0423e83ee83c7046c273804901e60124314872300321c3c23e8c4a8333184c3c18cfe830f2edc48640c3850e0bda056c18702361c3c0f18223018603ac0e88199040a13b424d84a916e602b457e419982fe046c26680490e1e18a429989950f560664254851c818705fc08d84cd00921c3c06186290a6626543d589ca8187046c38780c309da126c25487ee818705fc025811b00921c3c30c861d0c3e184c3b687350186352468f81f50c56004463c8c7f0f0e2f4a111c1e30096046c00c8199044608a4276861908e21a6439382af050e28da114c1990236006424d84a9050e2daa111c18703c60664391811b003203ac0e8820509da126c2548b6b015a2bd2102c18701d62b5c0e880e901ca046c30982190ec6069a0facad703a202c420241e38c6a05fc348870f0236133413e8703132a1eac4c788e3030e012400c8199095214742908dad1866188c31580e501d22b5c0e88219181205940c781a701322ccc1ba8138833311f40244187831a0a2408d8049003205fc41a816108fa2dc20bfc04b0e29058630e88510bd213b208dc04900321c3c05480390512135408d883502c206345bd8b810e46222c4428b790b422df20b0c0190072135405482890e1e30fc5b682a3052e08ec393412f88fa27c208dc01916a2006401c80a905120124349839f1ab61152086c84f084e04a44b482d4810b187430f84048093012400c8085022a0d345d8408581120124275816b132219ac08d89fd010a043208dc04909d6012c38a869102d600c425486810336107a086c03109521a0420f40c3931a2baa048c9ef131d02263b18048810b012414484d511a101ee49b84e88093346400c816100721c3c02480e50192032c254810d050a02240488dd700c2098c00c8039099a1c3c4bf8987010a087469f87ab119a36cc12c852300f620ac19e862f005a08a44ab409181120184131810d050a006401c80490952032c06484cd0e1e1a043678085163d022602484a901ca22c4044801900721334521870f0e4618bc6258523129e0874299847713cd022602480f900321a040868285007212a40728161099a1c3c04486cf0d9605fc13087f50a422b3c4a78187043a20ac6d94089809203e400c8681021a0a1401c80cb01920584266897f043a1e7c6d9882b01122b3c0c38405173e2052044c049003200e406184a9021a0a140cc8161099a25fc10e8db30d020984048811b17060d844f384e709ca1f5440988050e6a1dcc09784c11bfe2cdc0448028812325fc08d8b8313ce1f543b98b410122319a0ccc01902c200e4266897f043a36cc41580f90d02290c3fa8187159e1ffc3ea811b07ce1c9c353899082ff012407c80190d020434142803909520584266870f0d9e1b2c12e82610fea2b3c0c3882b107e1b744c782ff08ee05fa0c3ca43114622943ec872682ff2b3c5e0873505d20d2c1d7410d803200e402484a901ca0584266870f030e04344c789950d020f8c3d5852105fe11dc4f3873513aa2a9a024c0190072012413e80d10952061c4c78199003200e4272870f099a04343408187131a1194367826104ba263c1f1817f0056112a0ccc3e31aee05aa0b0c69302c1061e00c8039099a1c3c381845502c31a444f3410d84c6018412a8d3f1c2225fc4cb887a8093012404984a902c2006401c861f0e1e1a046eb86cf04ba098408684e908ee126c5b5828503bd043600c80390092279c272810d126605fc0158adc82ff026c39681b3098105860248093095225fc340810d13ce046e23b811a821b087400c8039099a174c0ef408584c612b44bf8987043a34fc46685330dba174c12c882b067a101456786db15ad01260328263095a006401c80cf00ba1334521870f0d0200bc6eb897f1306261c10e8d3f07c6233412a8c6100f601fc14289e701de063c29987de803316fc00c84750e1e05fc02480e901d60f1c34084a9010a27dc0868cc50d9e1fd412e818d04c2018c20e81a7186e0ecc17d85cb0b3e27c2086c475179d0216143804982fe1ed40028085009205844ed810d05520374032806d095a07f4131828516162c342fc8505161d05863da817f000a1c3c0b085110c56141462b84c5172d05863da8049000a0214387816118da061c2568c57033217e424e8df4830f1ed40028085161212a40cc41618f6a05fc00c870f09f6078c62d8205044608cc0b0833703be307c206818682c3016c0bd8160830f307c20881f5102a2b4c454869f00b6061a119c17f03c613ec3878c5b039e0812111c17f03c613ec38784c518b508163da8049000a02143878b091bea037c077806d04c6131c59e8607053a09e410c827b04660a4420e41e382fe13ec3da8049000a021423a8199161237d406f805d04fa098c4578254833305fc04284750e1e185c1028681033201940e386f5039d071e050809d04ba338450986ce83331a0438784c519a62b041f180711a0905fe3da80850e1e05fc0e384d50332) (ReplayFast.packedGroup 6 0xb3c15582a5053e1c7414280d7068a213c0a98a3b045212e425e8071036e2a5a0a9c2cf109e054c37784b9097a07a40dbc3a1043e2a8c0db812283d3394c3d98191153221a454d4153859e213c094839281af2d5c5ac8a3310d207dc5ad83a51529025604382ab054a0a7c38e8285068202541818b0716b2097c43484bd01422d6c2ab855b0c121fa4412804e812b0a14587825f0129021e41980d7010e103c1a08c2106062fc2043c0d70e3a0a144198087184231fc208886b1906207c0a98170810f0a1438e80d704d209e40c68229097a00bc2528833010e133427184e1014a1a4c0fa8cc10d063452043c2cf050a1c7406b826904f208a425e8061005e12e4252808708ea07a4052884d03ea17943418447126634fc059857b164907a6142871d01ae09a413c8087059e06341508229097a12e42f08621199a291c119841115e229540f4816b036e2ab213ccb6108220812114c2690e3a0a1441986ef0452203c42686210c3a155c08182a1021e070c57040d78e3a0a141b980d7067a09e416787f119961784310861d06c60ac42ab81030542043c0e1841115bd0ac6134871d050a20cc25284bd005e018412d88ff1c22347c1f1899712420ac42088875040a1c040c6869319990ac64278285078e2a7c1748683089509e606b833d06e609a438e82851066046c07280c900c2096c47f8e1107c6265c11484a5005e112c32b86830e02207c43a8869185508a608d80e50e3a068e0d18556819312f406440d786e609a438e8285106608a408d80e50562035c612886f10d230a4615881f02a6170206bc18d10660a1408d80e50e3a21d4436885d17fe32241df881f1606054c06b827884530dcc134871d059e08a430e83cb082208140c6823319990f2e38e837304d208a4310861d078e0b3c14283cb068a2d5457682a1031a293466681f104650f2e427842705a90f1e142801b003e0f1c1028adf0386038a1e3c01f00360a840c68df484530b3c052884d03ea175c2f285e90fda1fa41d983c7082208a21e3c3c717e60d144c443c790de21a46138bf50f360d141bfc12905a90dce38e8833081e0d0419482a1053a06341b98bf717e62c6c434825f17ea12f438387e909c621321b9c40f106632546658c2500de21a412f8c2b069b12f43f5818501410ca61a0840f050a20cc5b48b550607325466542f1948619542e88652854f0d042078247048a0bc41538a43051e126423e8c9517dd0bc6282851b0a2e305c18a8c08854f307c28c8507180e0c5460a428f9986290a13dc599148509e62de855884af1ccc289424d88762eea119c2a10ab2291c0b842298af60692111c76902d508160878429056107d63448880838f1a4c53941a998520a7c5c741a3862a156a0a9c24704861f043f28c8719022e3c43a829f1851046e08d82a1053e0a8c3268a5a82372e2452082af05562e3443a8b68820f091c12187e50f822a0c1508b8e81931bbc1ce80a08137290c295853d0302135c23c8c4481331fc44dd4095881e02540928b6105620a0c07c4095868202543888285170902560838243047a12f42ad80a10dde155c02781a303520b7c41283050fd62e72045c4d119c901263258a428033012423e84a9011608d411d872700321c3c619828f0235022e08d84cd00921c3c04d869309d611ec04580e5095214844a789511b32231c22e8001000e025447688b0812b012404d86930236133423d808b01ca1c3c00c84eb095214844a78d9908b216042bf821d1b66115406480950c560264274861318962bec15783d30e4e1ac4090408b81360254024847b023600640e3808b0c560264274861f0c262bec53181ef180d0266024862b023600642ee85d509360bc42548c30812b012423d811b111e07d2045c11b040a022c31186130c82222c27485e309360264024847b023613ac34984cd0e1e12a428e894f039e366429a80948117012423d811b09d61a4c2668019011613a424d806d02a612a4618822308b235fc4c78d19039e025c22a42238b0216743e38c3482a7178c2ea80988117046c2e885db0c32187430f808b012a026664d8048812b012423d80190952300461c8af5185e0f2c2c087c70241022e08d861f0432063c30e86190bba1744024847b09d6006438784c7012a34c404c81a70116054c45187c70ece160411141538c32176c3af876b1a22054c111cbab180a0dd459741538c3a18642c087b1126e054c4d64205809211ec08d80190e1e29941028c4b0a2230cc24d84e90ba2177c30c861d0c3e131c6248d9f114a08642c087c71052069a102c04908f6046c00c870f0c2613a424d8204838f012404d847b0236006438781c70c2613a42ea849b0c962274102c4a91865071e024809b08f6071c0fa8ad7085a10d404d41f580920064387872303c718a462541c7809211ec08d84eb00321c3c3158a11141e312c53182ad0e4e03bc126824b02f617ea056cae103d62d82045c2df011616d409c409b815a07d400c84a902361334024870f0d0211f40e38ba1122a0f8c4a889830a3a148466286cf0c561ffc0f1809b0ac606940388ab483c7012408d84cd09521c3c23e81c7174224544a8851d0c56078c1f18983198a1ffc216852101ca08a452241c7809211f434084a9023613343878205025e24544a8852101ca088c0328229051e071a114c2230952)))) (q (q (ReplayFast.packedGroup 6 0x346c0c0415386c2046c02a80190e5620cc144823b0d0a1a6414b8b7713d6187416780a5031619ea08dc11b02a618a40c2c62f02e1046e52180f30c2a184c08d41538e220154144829517090506427897c824b213c213837e824720cc3888c7e823720cc38884d518e9043e3a5846e820f16040b54051831e069c0d28061005a014207fc4a51405035608f8c0280eb23fc01c83e300e903263e18a42813712ec0d980a0810f048c3d98aa280eb11d4669405580aa1c3403a825d010e103c133828500c2025612a8d3f12fe375a043c075053a0a9415480550e1a0a145b1407580ea015400c870d012a021c04d86210c3a0324144810301bd032606482ab055a28f457140c996c62b7c5af82af01be02bc51a409b810e025403a82cf00aa1c34665884d0fd20a14064809b0fee035415683af0a962d5206acb5901a30d140e2409b81362d9a064c0550e1a0ca43fd809b855a2e2a043c09500ea015400c840b0822103c087809b019203fc04340c98822102c16785df0c42185430e821901be0a24064887310da035457380d115c9035614483c3147e05fc3cd84d7168d032606f8a3b15c202bc5bc409580ea0a8414f80d50822103c04a80d5081e104402a807505420a7c15180c901ff063c0d2802d09621f4a06ac05500ea0a8414f82a301921c341318b2681931c3404d8a5701aa03fc0d380c918461fdc0838ccb17e6152c1d741078c42185457981f1183d032606487e9183e21340f8862115e503fe3fd8c230fd2182441340d581362c9c5578d5f01aa332c043836f17e5035631086150c3a2bcc10c81c31735026e208840f0132025604386210c2a0862043cccb109a1fa41d94075906601543868087012a0a8414f829d054631945408b3f184a01d404c80a0812b021c419805500321c3404a80d501fe026c0508099020e0a245c682ad16d1041e0328b7508f2291c62a82ad181903fe41980550e1a0aa41428b8c8137026c02a870d003220cc06a8285162201d452040d582060abc1448b8c8137021c419828516ed0256043883300aa00643868a43012a0ab415482af0136035459c8c5f16ee3044535807104ca0ef44368ac517fa0e7463540d5813612c402a406f80de01d452d409b80aa1c3400c8833010e025415782a9055a08d404d40d18fa21d8204dc0a115720266208840f034d02565218b8d0512040c0d14087850a20cc02a80190e1a021c5c682ad0a8614fc2968b69171200e45c0887310da135c5c78b911762091c1218502810f20cc02a80190e1a0a8414f82a315023094208808719c614ac63a820b015e2c0a043c833053e015438682a3184a104414e8b3f010e098c0c68b96810f20cc02a870d05460a7c6128c7f10da322442e84a5099a1c144c684650d461d8202ac247046a20cc14280870e22025404c809b0bbe178407f82a1053e0a8c0c68a811572288c510841103ae2c0c1e183bf17d22ffc1b182c9020e184c27380d101aa31fc014851700aa3152083c711050a20cc30284cf199a2c2440180d881ff20cc1428087012a026404d8711048e090c11a8b8d0a9e1b8c55c8b9110da219c5c48b8f1486184c30b87e301fd026604a8107010e1c441428833048e08d408d8b11171a2ddc2a782af06522ae404c8a408237025408380870e2220cc11a82a1053e0a8c5408ab918ca2cfc208840f00ea05e204dc2470e220494302828f0936046c2a9809b0a2e0502092c125051e046c282814198fe0a8c5c44125824a0a841518a8109f63192092cb8d16ee0abc27d8a4081372dc41518c54812b041c0438711050a20cc16780950136029442685e90fd21bc43448125099a13b427487050866279c4c7857f0c5211f43e08896824b025404d884d0fd2041c37782a3010e091c2a78329059e091405e849302fd041e1238245048608d437c82a5053a0ca204dc095059e021c38882850c42185430e80ff01360a8414e818d199a0d24267872d167629c403a8c5681ff021c38882851066091c0834095859e021c38882851066091c04a86210c3a03fc083c54f05460abc19480df017a11d4128817e81ff025430e8621010e09ec1678711050a026c14f818d199a133c57f8c1718e20f0c3cd8bd081371c445c28ae316f618bc51e84d501fd0256043827b0e22332c42685d70bd21fa404a809b05420a7c14e86af09860a9c1d981a70c5e104460f409b810e1c441428b59170a2e2c1a0862f10da10a45b14095909a1fa43f685e90bae0294665808704f60b3c14282470dca153c15186df06520ecc0a080950822130c0d3409596c227a45b3867b10ca1e5c5b240878e3a021c521809504d2026c30a884d0192175c377864f19c60634102409b810e20cc083809b19c5041e04a8269010e290c38e82851066091c1218151020e1f943e080e5168631a40d4809980ea10440bc4095810e1c74419840f06820254150829f053a063467186ef0132097c05080c917ee035e3f5818481931854654409980de026458d40958682021c142883306520a9415581250c7608441ea825f160e332c58840878e3a0a144198087053e0a94155809502362e245888b8d10d22e44064834104be0d345ae40c9853e10a41d281f71539025604382ab054a0a7c38e8285012a10a406480d7036e0d140a98b0e8193332c06486210c3a037c07381c3145106de04380950852) (ReplayFast.packedGroup 6 0x2a8a05ac50d04a6097469e4091814e02d4048828902c1024605a882f014e02fc04882890e1a035c10e8129138e35445dc4091817e02d40538735061220bc14486910122035a0ebc73f05c60c3441840bf817e1efc39f80b5014e046c417828901ae265c493812907b9046e0e18170817f1cd418487bf016a20bc1a2828307ae248c6f582c5023e15ba05ac0b5068a01ec05380bf0f761cc43fb867f02361a546c841618fee1eec417870d03ae035a08dc4e1154e00e423a843b1832355466f40bf816a1cfc19e812915460d0417440b580ca01ec558882f014e02fc4928967016a09f406bc6910b1d02d6492896716ea1a5405a40bf850a019403d8ab1105e029c02a83d707b6046c1838309038213342708d190252058c2998691059e1a0418a857f131e26340b08d7f12b2390c52884790e7e15746a585b308621ddc61440b59a3203742668530814f01ec25e80b5105e02fc0538ab100ca082c108825d0e5a035c00780370612328408f8d49157a248404bc1c1012e0f5a108c2110416029c032807b156202fc05a882f050a32b47088d1f132e24842e984cd023711441ed40d780f6029c55884bd0e5a004c05a80bf03d20284108820b105e0154167828502361c2c37780d705aa03ec5ae411b850a02d43488013001e084410580a700ca01ec55880bf105e0154673811b131e26340e08d7f1a3e1554049825b099a138407d800706261182108c07b097a029c55881bf0142063c1d580b504220c24650832d121a33c40a8421180f6029c55884bd037e1cb400980a1041602fc05a882f00aa07a41088391072e0edc167828501f62da2108c82f15460e841678bf6841701ec0538ab1017e02d425e833d068a0d040df872d03d2004c1698aa30f761cc4341820585ae07de3ac815393ea266a053c0bf016a01ec25e828302a60cf41a28341037e07a40f881c3105e015409482d5061a0c6c14b843716d2029c56f41f1897a04240bc41e9905e19c4331873f0dda1bc43dd870b0fea339c0ebc9cd10f1054e14180bf016a20bc03d84bd02a60c1c18482cf03ae06fc0f486710cc61bb438586471c0a339a0f4c12905aa20c41c6818d16d1075e05a82cf02a60c241838283017e20bc02a81d70e7e20c41718431052a2da20ebc0b5017e0a0c0a9830706121a440948bb7105e24944d783db196e29440e0857f02c605c42c0804a82a702fc05a882f05060f5c088cbb7124902fe03d84110212054a05ac07b02220a0c05f80e5021210440e180b5068a06cc41980630ef902d608881b300f602fc08481c301ca0a0c03180b511a6347c0588124836701040bf40bf822201ec25e8055017e070c0bc81b3066e10c20dbc84f106106ce0d9807b097a044405f81c3065205e20d9c11100aa0a5205fc1111066018c0bf82890082135c349860d017d048e5de80be8223048c088416182ea0cdc23c8c0c8247048c0e0807b09c21a4c26682851066019455884bd1982263c4c689971afe347c4938161068232b44a1825b04ba0c1c003809f08c2003c009831282c30704032807b156212f402a83ab037e05e404f800f002600cc04980fb0522058c11b817b0b11048e03d84e10d2613345588153050a20cc03284bd1982277c091415380f612f4208840f02f1048e1ed83450682213c0df83dd0026027a08dc34117d9044601c81110d6616fc01c8a8b02fd044603d8ab1097a1c1c52185f70222193c30b81ac822301ec03288ac814b11dc112407b814a01ec0b840bd8d121ce444340a5814a18bc208807b148602f402a88331a361cac01c824b086e3084167861d0b72279a052c055165a18bc208807b14861c4460f407b817a01ec2668039104618a402a88330e22133c0c580a502221a6c2198ccd023621342eb864b02a61f040b0411b817a01ec267871100aa13340c580a50222333431480f30245044641987bf059e321a052c0bd00f613343a5803880f7029408d883300f618a405e82cf036e04440d98c80836f015454380a5059e1c44419807b0c5202f40918c75036717dc273864a814b02f403d80a4823701ec05e87bf014b333407980bd00f6333408d869b10660d84314805500320a140b0872b04760a445c489ed0149058638880191432048c052c0a5174d046e419807b023602f466684330d361f041b0862900aa03cc0a98799150e048a0a9c7110032015450d8c8118f61e8c052872b0d5619ea08dc7c100f618a405e87db0222139c16780f3190104463148c6f036631da03dc055022201ec3e0847b0c521c4408d8c4d150e312a08dc7110f8218a408d8d1b18f501ee314847b0222015403d87110e56312c0278c6c80f7044423d8629017a01ec35886b50e22312a03dc47b0c5201ec3df8c6f009e313203dc68708f618a439c869702a600e45078a110cf6127c03d41538c52013c359871118d9044605e811082371ad408d41118222123c01c411b8fca092424b40bd80320a0c0b0815309a2046c02a872b1a3602f411d824b081e10c414b8b5e82c313ac0a9c17f105e046c02a815309e60d8414180190e5613540c58161031a106436a86990d6233a43dd8b8e82a7046c02a8d1b02a506ce30a864b0bae212a0a9c0550236054c0bf882f03661cac144816104761ac414b8b8f16e21efc28481a88367046c02a818a8353290c5c44153823601540a9818b8032)) (q (ReplayFast.packedGroup 6 0x25439f8129012201540308181132e015c174881f038a20c441781ad0636099c141829704da0b3c4178b9110d6339a02bc03d03ae1cfc094809100aa103c0cb843104be015c13a82ed10622a8c2138c95105e2924559821f037a175c1af418181223844663803d0e7e04a41748aa3067a0602133c039049313342e941ad8e7e274c47e8882830302440308dce812b0244386806104c60a1404a4131832204e201ec03d04ce0244341806105522f2c09840fd8d0226aa06bc05f01ce06544bd400d8082003203ac17f19b205aa01ec091106600f426682b1035900f603a828901221af447f8e11132e035c4ac8d7f106601d4133809100f60604158803d0cd233540bf82a1132101d6048807b005e03f4252807510660ac435e88ff1c220f8c4cb8cc1099a0a3a10accd312661a0410a40fd80ea03f210ac9ab1a2604c6348817e80eb0d1403a40fd8262099c03d805510660604158824905560a1433888ff1c2232e42b88959132e15bc660870105421334385817f0f9200e424a823901fa0a442ab816501be185c3274131812200bc08f813103222c5c155413180f6040408f8d1904ce0d1415588ff1c2220cc15882851bd6265c3808709058a1c2c26683070aae109410a407581220184131813100ea0962098c07b02621382108c52f0a8200e206bc58f01ae0842181cb9302d50bf662c875885c705fc2bf858908f2117a0c0c2b104920602169c1650593047c23342b18d2208420c0c091030224cc69f86bc8303060413380910d060aa660586bc830320cc048807b0d12207c13984a5005e0604147c03d088906064198091099a06b201ec475030211e401e4267851e11d4133865b01220a1441986bd1c22265c38484cd0552034a147c2b1126619641478090856334fc155c6bd01210aa626b8038854f0a2413cc4d7079d099e048865b14490926048827904ce024412f833f1886103c124856f005e0aa439a82a685530244207824904be0cfc621856f04ce0aa43488baf05410aa6048840f0492097c19f8c43005e15bc13382a78eca23fc1f18449053f11e40bf42678122097c19f8c43081e09241ac86570cb238c447f8959053e15bc150824b02fe1ce4048802f04be38c448188cd0cfa01842078055070e01fc3fa844104ce1dbc02b8bef0f9209d41208494854320bc18487bf0f150a7e048825f081e015411b82fd052b09d402b428f805e1122124c25f049209e64e0891284db2a7c5518925067a0df20d6c061035a02ca133c055086208dc3e6876e849706540b24249832e1b3211bc0551ad908a62bf835b0b1102ae0558d2e8417331c0d6ce05198104c6098809082c301840598b2482af334c1f189830e1a375a0a6c1d90359046e0d9806318761432086c47519b902fe1db839505a9029e1da8e211ac9026621381b681230244053809904520a242c7898f07c602fc08684cd132a34dc0a681b3023634ba0a6c681041205fa086c0bf0452029c04c82890b1e265469b898f1afe0f8c048807b02fe135c66a8a9308ea1a040188479148609b2068c4d702fd02fe053807b0d0200dc11480990512163c4c68d1f01221b8434f80b5068a043204cc09902ae02fc068804f05720532068c0a700f602643408d1900ca2ac4114870d1066024406e88ad04fa10442288bed0dc203420a6c0a701321a041058157045202440b08039131a133468f846508ba053400380b3038902fe0ab82291066029c05f8237099a08d4298424787c6082211bc0bf1a32055c032807b156208a405380dd04fa163c11ac98f07c603fe3408208817f08d468c806500f62ac41148099014e290c0188237009e155c06e80ff04fa02fc49942378d02290c03d816118a2156a119c7cb046508d668c815700ca01ec55882290122026439c80a700aa1c9411d86a70f921acc0b08681131e0f8c10485891cae0564148809284671a5c34385ec8417029c1148d7f131e08d20abc09102fd0266053809902ae2634232826119b5055e1198099014e19fc419807b0416163c0b0853104fa0a2423a84cd1562019406e800f029a1cb44c184a502ad082e053870d106601ec349820b09c2133463142338132029c33f825d1cea25fc69f8cac8133029c114809904ba336c1428630817f08742c74099845202fc0538233013208d6142858e8133133405387f70e1a20cc048807b131a087423289c70d46129404c88790f82093426b8cec846708a405f88330122029c03d8531132a263469b846515261a8c252872d013e02840d9801f0042008c37d86b7034d08a604882118d2605fa105c6930cb6029c048807b049a337c10589a104ba261466d420b814e1fdc38688331ade1f0466f84a5126202644e48878817f029c33f870d10660244007802b050a02fc347865b0d2614ec66f899b1342087419387051976133423740bf850a029c0158037017e129433f87f70e1a20cc048807b0b1e263c4c6821d11c613d417f8d1f08ca271c66d825d013221e43a7810d1562118c05041619066163c298828918f9026603d841101322f8205fc67f0eaa1a8a048c0a700f602442058411081e0264084870d017e058434087bb0e621fdc0a9c1530ea505863488681050a339c4c7898d05fe347c232873504a60ba412e8a09186d02fe34880910776029c1de80d7131e256440e833d081e0d1439f82e90252) (q (ReplayFast.packedGroup 6 0x2440d486ed0dd2205c2f7806b03b2024c14e80fb10620bac13a41ad9486156a0d4c1590121067601a814b007a2b2404886b9100e1ba40acc4a5005e092c35040918296015c01a81291bfe12f40ac84dd09c617ec0328ab10ce6199421f8a4b106e024440389a282b300d40ac8109033a226c18b8427106a04420cec03502b2235c072814b097a015c2668683033a05fc398869113ea0bfc5e6899b11fe1bbc0b586470ef21fd43de836b0eb9067603180410d26030c3a887311631056602b8315029600d425e84cd03520c5c44d8683033a010434981ad11fe35fc0ac845c835b015c0a58035099a12f418a81a9062e226c341819d0c8e1de419e836b06e23074423419d862e226c0948837006a12f402b817f09be136c398869105fe2f3447f80a10c8e067419e8749108d06a6031803d06822b242e2855b120638443248d37132e070c2e98b1d02fd052e0d48427029606da0d4c1a9035a05ac39886950d0211e43de858117be215a08cc581023106b60d480570ade226c23c8581062e390c6bf898f0492015a0d4c68100ae133401a817f09c21a4411888ff1c220bfc4cb873113f60c5c44d415988f205aa08bc265032a33d2056c3e30445015e02b816a810f0a14605825a80af021c0308117084e015c34a8317060e045423a8581015a098c6da8d39067a096447988fe815b16040308695015a348c4d783271a0e06a422f40ad8e7e0bbc3738d38810f045c18b8427106a015c08a8475006a0a9c68c887080af045c18b803d084e00d40948dff06c2015c2fd8063050620d40c6815d162619ac0b2815903862ba408887b30d3e021c1a983f104da2a1431c840b03f202b2088c2830682044465b4057822a00d40178117084e0c5c1838691106a08dc39f82ef1a7208ac02b856b0359015e01a8115022e0c1c213802f0d220c5c41a82371a7210ec02584750cd211c42bf8d4100ad08ae18b8427106a04a41a88061050a09b42068164835b00d408a8117060e109c0178691062e20d411b8d3900960c3418d847502523504183802f0d2220d411b8483090200f41158c13035a1be42ef835e846f10ec39887bd0d06334465d41ad85960b1c41a843b007a06b440888170ae506b601e8ac9005e120c24086e90dd6129425c84b30df217bc0d687f1052201843508285168a0ddc136422b8cfa197c34484710e6232ec2bf8ded0f2506b656486e90dd614f425c82a50bde1fc44524117822a11d401a889b022e05fc21d87bd035a15fc2d4889b02fe27d44ad41ad962619ac0a58830822f05ac44d811508ea00d46ff8117024a0cf40d68cbf041f17ec21f8065041e175c2b9420f9a3217ec5588555087a10fc0f085af149506b66c48cd4822f1a4c44d86830252160439887bd17be1d6416b83b70cee2efc44d87bd0b0237fc5f385fa818b226c3de80c500c232c412f8d630d26366469f89a70dfa1162062c1650afe16044848125036e0b9c592833d05ae103412f8195114d00d6094816b018a00d40d68117022900d601a8693099e05ac23d8317084e07a62c084591afe06ee4c785d2835b00d426780c51a3205ac23d81291136059411581ad0afe16040b189b90d5906b60b5803508f61a4c26784591b32256c6c78164835300043b441179a32059408b80730c2e18440b14119860e109c34a8c8508b103160b58035091e13ac08a407b99aa34043bc40739ab2045a01ac035022a05ac037c11902c9015e0bf873f11360bbc69c83070fe60c5a01ac04b02fe0d840b581291bfe0014037801908fa12ac02b86bb09ca128424d80e9005201cc52e80350d12083a02bc06f095605ac23e800502fe04a402b8d7300e61cfc44d82ef1a720c5c41a8c390fe218741f840738d221cc434189e115b5015e02b816b08fa13342b8822b02c9015e03784ab02d611f40028361025237fc02b80c50c4e24a452e406f80960d840b58dff0bf618cc034805799fe00440b2403d80ae2f1402b803d02c9015634c8b12807b015401e81a9013220bc02b806f1a721eec0d68c290fb605aa037c057037601cc02a803d03520264417809100f60e6c16781e91836296c03780e704cd01ce02a803d035202644178057012201ec11b81ad156607a452d80e700e6099e6718c10846f015401e81a9013220bc02b807b18360b3c0f4cc210c5a05aa02ac05700aa05a421b81648377015c02a871900ae05940d6803d035202644178057012205ac0ca8ab30f7e18b46148c210fb617f439f81ba835b00f40d482cf013106a602b803d01221ecc12f803d00ae015404887b305d608dc207829483030e041c382d70fea1dba0a9c4b90ae9025606985d280af025402b818100f6054c38b81a90e161a443dd8731105e00f4094809100c20a146738145131e263412e89591a3e1e2c12d833d07760b540f48749097215ea0d4c2cf0f7620bc01e8055061a1f7414280fb171d054e0c082cf0d22015c3dd8731105e01540a981ad060e1e2c4d78967050a03ec6738b91171e21a40d441ad82a6060434880570e6200f40948095012200b40308285035a19c433186e9094a06f634189f5083d06b616a833d04b61a0c60541538302015c3dd87f502a506a63ed81a882a71cc434181528303015c01e812502fe0cf404888330d260184142825b11fe38441f189971982133426b803908ea306202bc03d03ae) (ReplayFast.packedGroup 6 0x2fac02a867f0f7a03143988129040a2afa062c09502522fac02a867f018a03ec18386911b6903163de87310cd61a3c16a8aa3106a0c1c16b82fd0f1502ee00c8054812b04a462980350f7a1cc402a867f0175015601a8129018a056401880550cd61cbc39f80fb0d06025405dc31710b607da04ac73f0cc619c40ac803d159a02540df80bb094a12ac4d140bb837a1cfa04ac03d159a1a0c37886910f9e12946674055818a00d40188091025227f40d4822b094a01540ac8835012a02ec12e80bf0ef20c1c47f89590f1902ee348803d159a1bac0fa867d0e622ebc3e74095807a1c2c5648ce708fa16dc4c74055845612940d489fd007a2b3406280350062024407d865f106a0a2402a86eb0e162b2423e84d50622111202ac0c501f6197c2bf858100aa08ac25281a913fa00f404880350252097413481bf04de02fc3bc80bb03ce38442408997012908ae0d489fd007a2b340628035006202443488835045603ec32f86f104e606fa115c03d159a018c3488835051208ac3858ac919ce051423e898f04ba0f8c378867d089108ae377820304ba2a920d4c9fd018a00d435c81a910a217442ed85748353031433480fb012227f40c68835050e00d40ac806302522e3c2bc87670aba1b9c55140fb8afe03ea05dc02d01d202ec12e8283104102ee56680630dd6135441a82890e1602ec38281c3085a06a2062c12904561cc4341824b13220314335843b13fa034c4ff424b825208ac124c0b1012208c60208683006a1cc409484d71a9627fc4fa82871732263418b885b13361c243bd87588457207c6298689007a08da062c9910cbe19ac4fe803d159a08c2058c68f0d2a2642048c091018a00f40588019159a08ac118c231046f1cfc17487d50edd08c600c87310d0632cc4ff85bf01a508ae00c867d0cbe1a244c88731196508a62538170840305cc09641a9850a263c4c688e31a3e373c12a833d04ba0ebc1d982d708c502c6048803508fa053c048847d018a00f40948dff0e7e20541748aa30352274c0588cfc835304a439f82e915460cf4062803d102a024423e803500621ee40d48201095601842228933044734fc6e7420188fa00c401e81bf0402359c4ad8961043a0c9c2e98ce7041713e42224201885a1e820d4c019012104d60048134818b24242bf812918a61cc418b803510b6024406287bb026618a42d3895d1262168a062c9090afe04a40ef831718a600d442d834b01222b3c2a3840304fa20ac09986911b6e365c1f989af09fa14543894091806a04a46ff8091099a00e423a80c503520c5c1a58c5310b624240ef82cd00b615fc1708d9702f620ac416842d080507e60c78191085a04045fc41c78c9208620ddc02d026e16940c781910c4610b40808a44835304a401a8d190122133406281a9037600f401c84751bfe00c43408449122a25742d487b90f7a1cfc40a82e919fa2a8c058c665016106ee01c84750afe1604200866b00621a042248933123e1a0441a8691007211d43cf828513ea1e141748aa3067a35041ef8065038215520d4c035018a00f404884cd007211d40948acd159205640d4857f0b02100402a84810cbe19a433585870dd602fc18686f8835300f4083806115922b34142819d91aa16a4252895b11ce1bba0acc7b90f7a1cfc4e940c58122133401c803508ea16c401e80c5029f30640a5c9f51265041e56681bf02a9031640a82e90faa03143328cfc818b11d40948dff0e7e205417487d511062a8c67e80b19a82160a048c03502521a4404883170696314c42d890903be15fc05680b1159e151c201827d10561c246ae8db681631ef439886910f3a20b44d789a907e6259c49886ff10d21d5a056c133121102463488035025200f441a82850ba6263c4c683e31afe256468f809106d204a46ff873f102a0ba43ea8aa313a633f466b88488123015c2c08db708c21cfc17480071641015e270803908ea00c460c8449088a1a042528ac9162a054201ac03500ae02443d98099018a02b408384e0815b02443d980991962015c26685d3131a347c0588057099a024465887b30132174c4c78959015a0c1c34888351a721cc43c587bd02d50316056830701221ecc04c8691196220d402b84cd006a03142e9898f131a256468f87930e621892062c691106a133427081bb1afe256472187930e620ae2056c0910f6602646588057099a04a46ff83b7157e19dc19e82850ba6263468f850d04b601842fd409182d602b418b809100ae00d40a7814b09c211e40628e431a022c920a5c09100ae13340a5414f815a024402b84cd0afe24240a5c16502830a1c12f805f01ce065468b820081f7160458940ad82d602b40488057099a00bc48c8e11132e174c21380fb113504660208a7281f705fc0d981c6815b024402b84cd006a138434980ad0cfa1994017816b08f2227c2bf8581029e1ab2056c14100ae00d4270814b007a2b240488129023203ec29781010dda1ba40ca840d04ba1fd4408802f132602b448b414180ae00d42708693012213343348cc7041623fc41588351afe08a40a0411980ae00d42708693012213344278835041503ee04880fb0bce15a40ac8118829f109c0a781b6823300d40a5805709c211e40ce803d1592133437488110352046421341a982520d7c16a40fb833a00d402b84e309ba34640a5803d1592))))) (q (q (q (ReplayFast.packedGroup 6 0x1f543fa88b5021e13340558ad90eea1a044ff410f881a00e423a80310d021afc2248065156224cc22889c282131184645845e81ef1a2465540c385be1cfc16b821f037102ee02280350326001c0008009025222cc19e81370446237a055c61d12d50246056804d808a00d4094804d062e02ec39f8847076e0cf416b864711fe238c048850f02e1024602680bb0e7e211c19e864711fe238c18b8129076e0b5c06180ab01ee12f402680bb0e7e211c19e86471c22265c4818d3711fe257c4718d7f050e0c5c09483b705ae018c3448045006a00c405780c706c205fc02581d10212058c2bf8139031e0f5404880d308ea11a42d28ce90c461b5c02a40918d221c0c384870b105a024207bc04d01761cfc423833d0c8e38444cb88ff11c635fc1f182870156011401a84d501b205fc025869112de1c0c38488110e1620ac23e8031088a031c2528ad70406229445086690d7633fc08740d98d260e7a057c2870082335434984d7119602e438184bd01ca1c2c05740c3806a23dc02240bb806a1a0c05d865b0e6205fc0d980c309ae1802061c04d01761cbc0318847067a1cc401a804505be05c42c4819312161fe42098385122634fc2e240bb806a011416f804d062e030c07b80bb106219ac06c810c82231ef423c8408821b02fc3de899081ef030c34180350062013418b812901ee012c086847508fa2ec40588489099a05c43078162821b053c01a40f78082134434a887e81871a0c01a804505be0134092817f067a018c061847902e216240c9890b0ff2104c3ad89a50709030e0d9803109ae267205dc035008a0b7c05d80d9018603163de80be8187011421d80c5028205c205dc035008a0b7c05580bb0185036634a823081871a0c05f87bb02aa1fd44fa8d60817f1a0c0fb40bb806a02ac0228271120902be23a8479035902ae0228379008a00d44cd80ab0e5e1cfc16f87ff187902ae4898019009a011413080af01561ffc0268019050e211c19e86471c22265c489804504c202bc055868112660c5c01a80310892112c23a86c101521334382870310561a3c3488ac2815f0114130897f0d0239d2055c31702520edc16b8847067a011401a84730706063c0cb8193081604240e881c680a71cfc029884e812b064c0b8407780fe01dc25280e50ab5024632480558ab6013c2ab405385be0c72026c289007a011401a83410c8e06347088d1f132e248402688350ba6339c08884d50e16192402a809100a605c2048c835008a0d0401e8129038207340e983db081602444b5835f0fd62292048c83516ba0b543a3885080ab0d043238e11132e174c26a88350222347c4908903119a06340318289060e0f7c1eb80af00aa28cc084802d032e09da02ac835192a25ac1638a41168a04241ba8377005a01da029c0450682191c7088997009a174c26b804b106a044434888ff12b20634144812902c615fc2c88db70e7e0b544b58b5315d202bc52083c304262da2026c0450682191c7088997120634dc47f8d7f031a0a2401e842702fe06cc34984d719aa2c7417b84610e061c240e1851907a219240b8859b1695011601a81291bfe01544278125084e05fc0e28347067a22e405f8693050a024433f80bb0f72011428684d7031a23fc4818e11133e34dc4cb875d163a1c0c38481c10d860f445634045809a0254048801900aa0d1c0928285084e06dc1cb82e1109e04a405f80351a32058c0f081cf02f6091411c804500a60a444ee82631a79013605d87b900aa02540488019068e00f4092817f0afe0134311864901ee169c06c8a0712b5013605d80550f3215fc0bf8693068e00f40928427036e0e341cc8397067a2294385804d0366135c06180ab01ee0394675404d8122006402a817f0d260d1c01e8125084e06dc1c68397109e04a405f803501b207e41318565009a0f1454440d9806a024400c809500aa02ec3dc8125084e06dc1cb884f025202fc0bf8ab108f2282446a40bb812a024400c8055038a19fc1a38125050a05fc349803d084e06dc1c68399006a02ec06c882b021a22a43858701048e263a086c03d0c7a171a07bc6930366135c0e180aa81b31a4c01e88a311420e8c324870b0366135c0e1861a81770254048801900aa0d1c01e8125084e06dc1c6839905c2213c01a87b11cae20ac41e866d0d3a1a5c05d88a90c9205ec022c055068e109c427804503ca014c02d86ad007102ee048801900aa0d1c092828502fe1a4c01e8427036e0e5c172833d109e04a438587210e021594096898d0066347c05a40958122006402a8347007a049421381b7071a0e64172884f0252290c2c484ef1152395c38f87210d3a0802048c055068e00f40928427036e0e341cc817f006a024452184ef11520f24564409180aa07142bc803480ab02444998055017619fc398809501621e7a048c091012a27f43358991049202ea048c0bb012a024401a8c1908ea0da4062c4cd09ae2ec205dc09500aa024401a812905d2314c141803d116e1f5440a88ff1206384467e83e31a6e265c33e803108962b7422484a5096211d407b80d8812b01540488035012a02ec062833d12d20a0c47f8e111a3e0f8c4ac89971242056439f86910aba04320d4c82b1149043601e883513f603641ef84cd0e16070c324881b0f721e343c5898b0cb204320acc7310cfe1a4417f40c58252) (ReplayFast.packedGroup 6 0x2e4072822c809f05fc23c8cd5128224542c68593094a00cc02788190979013e2478019022a12fc2ba4047896a006425b4033893613c2015c17f08f2011439c87c70d2616342c9857f006600ac0238143135a0ed46c2882b1072044468c84cd099e049425a84bb03b217ba023cd1902fe11e4349857f0062043c4998d9908b21334267815b024900ae0bf84790d2600d4015810f1266366469f845f08b2001c26684cf01662e1a019c0651a3205fc23c8693006a011c01580370066013c02984cd099e2e1c01c8ab1092a037411d829080a7047c23c8052809f00d408f8b971162133422c889f128219643408d4911b605e2023c06502fe11e43498035008e047c018804f172e0d9c26682d90c8a116406d813c808f05fc39c87c70d26050c4d683b51b0a20ac41c8047099e0442023c14300ca2ac4525843d09ba128c33a8046809f11e401a811f0062013c01c84cd00a7116444f89411b3219643408d4912b6236c6c78106809f00c401a811f00ca3464027848f170e2ac439680dd013a097413e818f026e237c47288e31a7e0c9c48b80ff136e2c52022c17f0d26164c2bf8035008a06cc26b84611282014c044408d9a4a0152044cd1f148e022401880630209022601b811509d613c40858721093601a4046809d128a1a7a029c17f0d26135c2bf81b308c2250468f89150f8e1ce401a805f0fae11e4669804d8eca32e2022c17f006a011434987c70176291c01c84cd08b2250448a8d1f19a6204438d86bd107e108c450404582fe1ce43e38693008a0ed46c2882b0176291c01c84cd02210116336866f0bf6011401880bb148e1a042ca8038808b19a432f812e806b00d4022804d0122022404c80bb00a600f406180c7047a090c5238039099a04244278427036e0c1434981290cbe19a4096857f113e1a04097c8110e3609ac375412d809a031c04480350176014c06180450212109c121823d036e0c1401e87c7048a34640c488390f6104a601e87c70d260ed40bb882b0afe044622c8d7f131e3302084ca470072133405d869503d1031e061804d0112026405d805300ca346406384cd0212073c458809304fa04440268099021222c468c8065039e024c06384cd0186022405d8053006a04a421381630afe213c13e803d0d260a4419784590d3a1f1c6bf83b5131e25da088c6930b0220d414c8b4e8213031c18a8045009a022405d8053081a042401a817b06660cdc0eb82df174904260268089013202ec01a8045025237fc0198047087e05b42ba81930c06275a063c0c3009a022404c803500722e5c53a81ec818701340448099017600d402281291bfe0d840bf80470066030c5cb80c703ae05ea063c2df0f7a1cc420440c382fe013404480bb00a600d40488045099a0d042e9898f131a238c68f8dcf195a002c09d837b026d02ee23a847908fa02aa029c0bb0e7e211c1aa81d7009a014c484857f0252077c04480350132019468c8dff01860d840bf85910b16011c01980c702f625745cb88b10b4a16a427280930c461ee43df880b07ea0f8445140c3809a24242bf8089013202440618449088a195c063894112ba11642d284cd09ee2e1a063c31701761cfc41882d7108e0cf402681df006a026403280911a32011468f88e1018e04ec458800b01ef21dc04940c381761cfc02689090afe00d404c8091008a24cc49e8d9905a2031c7218b9681770134484857f02520c5c0448035013202440228dff0d0602ec4188333060a0904113817b008e2e5c1b084cd08f21a4c44f4053809a077c02280350d02030c19389a100a601340ef80c3127a0b444998d3f062e00d40488045108e20c4130833d05ae223412c40c3809a026434080891a3200d409780ff024a24e40bf4099813200d4022819701120244255847d088a24f4467825f10f9026606180610131033e26684e108f2362a061c25f008902ae2708038813300d4022819701320c5c05d883105ae04e446f8d3f015502ee0448045006a19ac397873f109e0b7c088810c813300d402281970112013405d82d70132030c3408cf51272323a061c0bb05ae00d402282df0e7e20c4183812911660cf404c803d032e02240488ac910221a8468684a501f619a410140ad815a23fa05dc035008a065c4788cac815b35fc471813508bd02560cb8cf4812300c401a4089809a02244c884890cbe19a434c8587121200f408484e10032033c0b98a430faa204407b88bd07722552044c045006a025401a80890122250402282df08d502ae0228847067a342a044c04d015a15b401e87d503ae1cfc048894111c2290c0268045006a04a40b881330b7e064c01c813905ae22cc061809901ee20c40558835060e2b44044803d0175049603285548177228c1f382ad085d02460b880bb012200f43498a43008a00d40c98109099a033c09c88df043a34fc1428cc1195a1c0c41582610e1605ba087c4a5088a112c23b86810979033e0848091007a013468c8045006a04a46ff810f109e109c0db858909de395c0b181750cda033c18282270051043e0848683099a173c0484109809a049205dc091007a1a4c521804d008a00d409482d705be22cc04c873f0faa0edc18380f702e2064c05d810901121dbc2b6867d0186043c092c5bf0071043e41a803d0d2613340558ad907ce1c2c44940898326022441a833d007a)) (q (ReplayFast.packedGroup 6 0x20ac386801b0e022634232898f07c62114421868101fe045c66d8e75022a137423f89b50026068208bc05d007e00f4349882b0e1a006c380898f07c603fc00c8ab100ca097404f80e1802602762c485c2803700fc01e801904fa0a1c0328ab10036097404f800f1121006e415803f050e027413e86930036038466d803f007a00644158845050e2ac4032809d04fa1a4c4218115099a1374298898f07c603fc68c809303ba11fa08ac019007a2e1a070c01915620194349870d007a25fc4c1821d07c61bfc07f84cd148602a406e87070916003c684872480371a04018803f007a006455880650e1a20ac73a897f130608741f188e30dfe133405480dd01be11d400d81d507fa0fdc60c85bb0e720b5204ec28700bb00dc01f801900ca158c55883ab013a104c130838a807f038401f8115099a20fc4158117006a05fc02e86930d061ccc5ea4117850a20fa03ac03302fd00fe41f807501c200fc41f882b023616fc3418475024600d43998117075605fc2528d13126636e2091c475054e05fa08dc475007e038441c883f006a05ac08d81b302fe1a4c66a84d7128229cc6a48d2882370cfc08b8315156205fc53a8a47172e0534206820f085e0d744fc4117891e05fa088c4d70245042e0178768821306941d8403f82fe00fc01a87330d0620fc34982a8807f038441f803f00162eca082ca6d19b1038641f817f006a31cc02e40b589ae1c22059c11d023e0eda04bcac907f1025616e831917690226191817f006a06cc23a829f0b1205ac04487b90f6202a4422844c81130b7408f87330d0600c45ec8758810f00d44a0880902d501d601a800b801605fc02ec05d02ea00f400580b3010e00fc00c805d02e6022452187c7012a205405a8075049d025601e800b0f8e025401f805d02e215bc08f8739067e0b640c9840d01b6237c47288e30f6e0c9c48b82bd070a24fc3fa865f012d031e08f80c681b700c42dd40c7806204f205ac7c70e72205403e409780321f1c39c876f0d0200c42258d75094a2ac44b940898e3e08ca043c69d064a05da03ec68b05f21dba03ac42b0e4222a202ec03f001600f404a807508f2017465a86650cce021c2fd89331a7e058202ec0b300ea02540b2840d067e02d468c847900161a4c01f8681018e248404b8cd9096203f408b8265032a24f41f18007119e24744c1845d00fa0e0436780e5056e1bdc02e8088812f050c68c803f007a006401b8065156226b40bb8321012d031e68f8cae816b02cc03a809502ca050c68c8479007e002c01e80191282252448a892719b200dc0328ab1135a05dc1908087067e103404bc3070113025c1ec4075823e002c01f8089018e00c407f8933084234fc03a8d33007e006401e87c70e72205409b813b031e0b5c3b78017050a02d2063c03f0112047c340803101fe24cc15d813a8187250448a80fe81670574059803d00160112059c00b0b1102560d78cd505720d1408f800b0235021e6698681088615ba005c345007e1a043488735012a2aa40058086813324cc6ba4095921a0246340865c807f00f43448811007e24344d780b3006a030c0488095106a1a4439a83090f260afc16b876f0ade19ac07d4095812202cc01e88110d121ce44834091818600d4059803f121a00f44088689023e026455487390ede00c416b82c30cb205fc04889330129030e1a28034813300d41a2803f121a0262059c03f135e00f43dc87c7106a1a4401a87351c5d02b608f8b92807f00f405680b30ade20443448031046e259c6838901064e00f41a08cad198e191c01f8dce816702b44b38d0712020c9c01e8811068a191c14286bd0166376c129803f800e09740aa803f119614ec67385d309fe082a056c035120200f44088689015a20d434887350612030c06387930f1603ec3dc866b120d031e1a283090e6a24044d48d490db1030e18487350d2220d408f8ca306121cd43488835007a204434480fb0cd6030c16b876f0f721e2c4d48d491941030e18487351576000c05940ad82fe00d4480803d102202b414283450d7a094c12e8154815b341c48088cb000e02ca04cc091007a20443448035023e2aa439c87c70ede0b5c16180350e6a05fc32c89330411024601e88110d1200d408f87b715521ce43e3876f05ae0b0c32c8091007a1ce43e388110d121dbc16b817f006a047c01888c1012b290c224844b08ee12945648910812300f439c87c70cb22044344876f02fe024447283270411024601a811f0062085a044c8e5064e03fa03ac03512061af2029c7090e0620ac696404f832e07e2022c58d0afe0114015804d02fe1a4c23c804f00323364499893d122a3664168895d08be0024003805302fe11e401a8165022e0bec0a440538376099404a404f82fe11e40178693009e12ac26787ad0889013e39c87c70d1220443b782d702fe11e40178693006a2b2402782030dde19a41108d8504ea1af417d81f90159013e56487390f8e1a24408876f0bfe338c2ba80e11152059465c82f5085e20fa026c17f0d261f1c39c857f006a06cc26b805f08c200bc4a08105122a347c03a804c805705fc01a8479005633544a08d1f009e13ac24787950151013e015804f02fe15fc01a808908f233544a08d1f122a135c349803100a603fc59181f0811305fc23c8cd5129238644a08d1f09ae06cc01a8063050e) (q (ReplayFast.packedGroup 6 0xe22095c28d0516093a094c6910f1d049608d81a51609048e3148970823b1ccc005411b88fa18ac55b41178ad615c41b640b391c602ca08ac3ed1129044e67f85d500b904460e8811282131a2440f81f500ea1bc207fcd530a9a02a2079c70b12da2b2206bc82d0d221efc05e878b0afe0c1c0a1804b02ca058c0ca862d01ae104c0e0877111ea07fa070c71711ae14dc0b287bf01ce18b419d8a78809b1f1c026812081bb08b401a40d580322c02068c06107d1029e00780a681931a5442a40c78082044205ec6910f3902d6305869e808b01142c440b385a600d2051c1991485023e40a808e810f03a40fe406d89520832034ca4302dd01761f28a42809317245214047801e0ed201fc4dd0c8500ce00787b0804f05fc19181b3001e162404387b119aa02243e5400f801e05fa012c5cb050e0cd2010c5cb083a042200ec02f1155005e143801a801f007423c816b002e1a0c00e84790d26003c01a817103220cc200bc03f007a007423a80a908f2005c3e5802109ba00942ec803f007a21142c48ca6804b00fc01e8845108611fa010c01d08f200fc01e84750152211401984f1093e003c02f828701660954546891904ba1a2440f86f0803b1a4c415801d19aa135c22d401d808e1e643d1857f007e0074007802102ca24ec0ab8023806a00f43448cb9032a097c1a186d3082634fc48981808043011c2c68035003a003c01f803d1056047c0108025004d008601a811f007e00f4023858d0afe077c00e8017108620ac080804902da009402e84cd015222b41a484950042008c03686b3193e18fc2ff855680bb00d408f803f007a011c3cc857f001e00bc3498459113e25043408d1f11c21b4c02e404982021a4c00f894b115a09f426682991c85011e68c803f007a077c00e800f005e005c3498845108620ac2e1811d003e050c0958127004a009c4568101099a137404985ef04fa0fac31f87090432263c0c7830a804f01840178693007a18b40c88af7026e237c168821d1a7e22ac4b286d30b5a169440f84570dfe15d430188630bee2b5200ec01d001e06cc0438cd4803b00fc01e8171001e00bc00b8845108602740b5811d003e049c0c880250aa204dc472832719a6007423f84cd1949009604a8224803b00fc01e817502e605c40b5800f032202740138025023a00d4017869310562d342a88ba7026e1a5c34e88df043a34fc37f86d30e161be40fa4017801e00fc01e8845002e13a42ea849b0092007407784ab08ee0c54618862902e1007601f8047030a11dc01f84cf0e221a4c415801c808f00fc26787110d2620ac314847b003b113c2924017807e00f4267800f0152005c68d86b3048a0a8c1578497148600740fe80df14de18bc0ea401d807e133c388800f105606cc07486f2802f00fc01e84cf0e22211400b862901e631b200bc03f099e1c4452180bc801f00fc01e8845001e011c00b80c7003a13a40ed80a8803b00fc01e80170032003c06386d50dc61b941b0869b00d202a40c586b3048a0a8c157849913ce14ec0518287016a00746af8b7f01d62e9c3fc81a680d30d8401f803d002e006400780c70dbe1b5413d8047108a154c27689e7086602ec3148a0f00d1031e01f800f002e09ec01e8711008e2114063855309d213b44f380bb03c5031e0bf803f007a02a400b800f04f61c44267848f017b061463640b5807e005c388882b036613543794017801e00fc01e80170a8214bc05440758a5a14fc0544017802e00fc01e80a908ea003c25e870d105605fc5c3828704a1005e01f803d001e12f4340870d094a20ac266807500ca005c3498531131e263447184650d461b2436787f50ff6097401a81df1a32024c1fa83eb075e0ecc16b82fb031e031a03ac03f007a003c42280748167290c0d9803f1056240c7088d37132e006c05180b90e0a039438587110876156a051c4cd09aa093200dc6930169003e00d8287001e20ac01a817f06861a4c26b84ca8037003c01f803d105601940bf869300362ac401a81df170e34641a184cd012609f4384898f131a35fc68f825304b60974003872d019e0382034c7a50f4619ea00dc03f001e05fc349882b099e1c4437f898f1afe26543d5898d1a3e006c471803502e2036c0b5401b899e1c44349803d00ca18a423e852508ba00d40ef8d1901ca001c1a180f6802b104c6258c07055a10e2007c17f00d2006c01f803d002a2114415869301461c4437f898f132a0f8c3d5800f01ca22c423b85f0801f01942f981bf0e5a246c00789750d7613a2051c069002a006c03285f3007e00f40df882b03e22ac4050809b0e5a028c0c780c90026351408f800f062a156c38587e080d3006c0328015037e00fc01e84cd02fe133c558872d001f003c1a483ff01b9017609d82d70179006e0688015037e006c3858151007e00f4143882b02fe02241e7401b802a06fc0318287036620ac38289951a6e02e407280a10d3e035401a4015802a05fa00bc06509c22ac45ba83ff1611005601f870d10561a4c00d8701131a347c02e87af007e00f400d870d10560174128847908ea02a442284f1093e01a421e84d70d261c044c781b311c603fc3e5856f0062005407286f2802b1ce404f80a1002a005c0c7867b026e23e43d3876b016503fe01f803d00ba006c386882b0112094202ec05d007e00f400c8ab10d26) (ReplayFast.packedGroup 6 0x8400d800d000602a40bf84cd006a012c033c0630d2200d439a8003026a1a04048869f159e18dc4d08e110ef2172c12e83b3075a205416b87bd0eb1012e34888dc8043006c00680030152137c26d817f006e050c2668029004205aa014c4bd02fe1a4401a873500960d840838ac90686191c47f82ff0cfa1a0c40881550dd219a433a86b9162600a42c58067010617bc31e805480430a1c3488035105a04f438483431b0e263200dc00d000602a42668035023e00843498041015e046439a811301921a04616863705fe03c44a38e23131e118406d82870e06006c38587870b0a023a064c0030152133400680210d2600d408f80af019204660208003064602b434086010b121f2c01940af8082018c0188491126a25244cb88d3015d008600180a9099a00d40bf87350d22046401086810226024417f88e5134223fc4c780db050e1c0c3bc870b0d86023c16e8bd681b700d406d8170804300d40bf8735001a018c0108107112a378c3d44021850e04644c8866902fe1a4401a8735000602a4266882d0042047208cc17f0193032434880350e6a000c05484cd0d0200c417f88bb11fe263c210844b050e1c0c362877882271a4400180a9099a237401a40c9806a1cd400680030152133414380b7020e031644a8343030d02de34880350e6a20b409e80218e12057c44a400d801a00840b54051959a0eca010c00d000602a4010804d82ca13ac08980108043000c05484cd00a202dc3498021025e02b402640b780a2003400180a902fe04bc0bf8691006a1cd402f8003016e1ef434189f505fe266c47f87590ea624643bc85cb05ae1fd456781c8816f0a1c564803502fe1cd426f84db099a000c40880b705f62b3c05f857f0b160314295863d192e067c4e740c58d222294454882b0f7235f205fc689005e0a1c00181651626039c3348097021212942a240b7806a1d940a080b311fd0146028802108f206d466c40ad8082000c01a80890e6619fc4df402180821a4c006805f000602a42668479050e335403d802f023225044a4825f05f6207c68f8e190042039c05c40858e6a20b43df85810191014600180a9099a05fc097817f105a1a4401a8287027a1c247028764801b000c0548035023e00b4006801909d605fc1438735007a014405b8acd159e02b405f4081931a020404240ad93ea02b205fc17f0d22000c05484cd0faa0c0c3c88052816f13ac4c886990cd2197c01a817f0e6a00f43488287005a047c02f84cd000620b44b78711004a263c0a288e304ba2d24034c019103e07d43788cfb0a9e126c04284ec80a300d40068019000602a4275817f0e6a00f4348828701d200b408f805f099a005c5668acf004f12ac23e8821088a0974499893d0f6e1e7c467886111d1005e3488735005a047c416896f0f7e0312006c02d006a047c00180a9099a01443498041001a202448789951282234c23080b7017e009c0988693002e03cc415882d0f0e161403440bf806a047c016805f00821404472800d1206000c16485810b9604dc007832303221e02028c003015213340288131017d02b646f802d015a00d2098c7e7006a047c02f84b10bd605c205fc9910cd2290c01a817f0e6a000c01e811d15922b3c566808f11520b743dc80be823b0a1c0bf8691006a1cd4001882d0e12263468f877904ba04243dd82dd017d00f608f803c80a305fc348802d006a047c00180a9099a04740288a8d050e23fc70888e3132e14cc3848703159e20ac385811105ba20544528cef0c91014608e80030152017c266828700a205fc348802d000600d409e8ac9159e2b3409882d705ba04ec2528549114a20ac1fa870907620ebc4ca818f04ba279209dc17f0d2200d410180d10cd238445898997084a06a43844131827a2b340018ac90d2200d439a811f0222237c10e8d3f134e1edc4fa87090582034441587870a922602088c02d0017002c01a4051823a000c02880a8821b0a1c0bf8691006a1cd408f882d0f7e1c24062c98f131a25644718d1f0f16191c15a813a80a30a1c0bf8691006a1cd42668003027a2b245678acd00a219a4330867101f62c4c2c580c505ae0b743b787b90aea10942ff88a501a220ac47f89590f11031602886691626162c266817f050e04f456480350e6a0444086815301a10146266817f050e04f45668003159e2b240168035018a0b74084820304ba12942a4852f1042039c02881d104310316143803502fe1cd4088877904ba031460941118d2200d439a811f000623fc7088deb11c6265c16081310e120c1c4158110827b1a4401a8735000620b4384898f131a256417f8d1f017a1a0c58a80fb0cd2042201ec2d90079047601a82d902fe1cd408f803d8686173448c400b823e04ea001c00b027a00f401a84790d2604741ab879f00063262005c13d007a00d408e800b02fe0c243de8691106a2ebc3c5413d806a1a0c00540b18cae37ac6bf8d1d0012117201ec16b006a02c42c4803c816302c401a830900160d145138e23136624344b38901023a1e5441a85d30f2633dc1e6400d80be003201ec00b007a13bc01983070b0a243c07882dd023e2a82090c7c7006a002c0904135826a04bc3408019017600d45c384cd074e138209ac6810d2200d439a8800825f12c401786810d22112c499819b006904b608f87f5103e065c1a182d904be)))) (q (q (ReplayFast.packedGroup 6 0xa34145802702d2086c01d824e804f005c0a1800d015611d421d803502fe1cd400184e1170e0854348802f009a00fc0308d1903be097c3b288ff120625644668025159220440b2801b032a039403f8df5094a01ac0d182030c7a18e433486b90bde162c58940258d2200d439a800d1a32000c0ef882d0f7e02f43c5857f178d008600b8143001a02ac23a803502fe1cd400184e1170e0854348802f009a00fc24084831a32077c06f80e301ca0404108810301fe01ac00d881f02a2080c13786b9022e08ba00dc061006a097c3b281950751005e00680ab08ea10ec01a817f0e6a000c2708b87042a1a44017804d00c2077c08f812d0106005c06f827d0042006c027813711be239469f832700ad008608f82d90eca378c68e401781ca040410880ff03221bbc67c8136801b000c01a800d08ea008400c84d5050e018c00b80250d26335403d8941129235fc12e8d1f1c32263c323808b0e060cf41a180eb0e22069c56b8050804b00a40b58029132219a432f8017004200640bf8691006a1cd414384d5001a11d40628031037e0094566806d0dd61114385829a804b005c0108019006a05fc39a80c5037e00a44c88669001a121c3488063050e135423a896f0e2220b44c7802507c630644ba81f5103e12942a783b3004e03ac0d3402980520034037802080571efc285898e8053005c0108019006a05fc39a80c5037e047c348828709aa003423a80030062020c341881f00522b3c057898f0e96014a014c0310042135408640178042018c143800d08ea03a400b865119a9005e00b802101d2006414384d5001a11d40bf89910d2212ac017865f0cd2208412e825f004e1c2c3888acd0dd5009e0be8702802f00840748063050e005c32880d8802f0084006806f02fe1a4401a8735004203a400c8063050e1354001811f002e00f45678acd005a009a010c04b02d6003423a8003006a008401486930082135c66a8d7f131e017c044802a80bf00a4006847519aa041401040298042012c01a817f0e6a1a440978681050e0bfc033898f19250086025800d08ea00d414380630042010426b8cd51292386405c816501ce12f404240218096050c0108037097a01a4344805f1592204437486690d762c4c2c8802880d312f4006817f0d22012c00180350d0613d419c88ff01fe037202fc021097a0034240848300c60a1c0258003006a1a2402f838f0c8e03741a180ff02a1017e0bf882d0d2200d439a88ff1c2225644cb80bd0e0203ec38586690b0e05a42fa402182fe1a4401a8735001a0a1c0258475000600bc02686890042204402f8acf017e16442c580691826025c12e84a5143e2082034c2fb0d721aec2b885ef0362273a02fc03504be1d9447f8903119a2034059404d8d06020a010c17f001a00bc01a87350906018c143804b00061a2402680210e16017c4ac80bd01f619ac0b487e31971017e17d881f00c60a1c01a88c911fe03443bc85cb094a097405a8e52804320b43488701028a263c12e895900420422026c02f006a05fc39a804b00061d9407088ff12b2008406b404b801a11d401a811f009610ec018806300d100ae19180ad012200ac090404b801a012c026847501863352026c475006a05fc34886810062066c64c404b809a003423a8003006a12f4143806300be1a4c02084d719aa01ec13c80c7009625044a48d7f04ba20ac0e083231a3e38644c7864701721c0c19e834301ca1c2c2018cf30141017e02684bd001a11d4001803502fe1cd43488031018a020c0df86830212054433480ff1626026c648404d806a047c006847500be00b4034817f0e6a0854026843a80d3010464e8cd4809b0a1c016805f006a003423a817f0e6a1a4401e80830cfa1a0c096801b1592013447f83e311c6111400584a505ae025c334867101f61dbc3dc819c809b000c01a817f0e6a00f4006805f050e006c5678ac90d2200b423a80830d0604b42e58b1501a20ebc25282d7088a060c088401b806a05fc39a8691005a11d40418683025a19f4001882d00361c2c03a8701028a263c12e89590de2008605e866901f5006e01a817f0e6a1a44016847501061a0c096867d003623fc1f18959088a02f425280fb0cd21ba200dc03502fe1cd4348802d08ea020c3418003162a034408484b90cd23244589400d801a05ac00680030152013400d400d800602a400d84eb02fe1a4401a87350032018c0068287099a047c06281bf0042264432f86690b0e01a45678acd0dd61bc4385871b096e1c0c149808109d901a600180a9003613ac006803502fe1cd4348811f0032031401089910d3219a432f81bf00c613344b78711105a263c01282ff0d0601a2010c019037e00c414380a908fa00845678acd010602bc341898f014502be6f588e30afa23a2051c019159a133438187090e1620ac0fa88a50d7633fa041c79f19310086314871101462dbc67d8c4a8037008400d816a8043020c01080410d26000c05484cd006a022419180ad08f233546bf898f015e01160228120815f1334048c70d1a69022639a858108c22e8c4a040838042010400d800d000602a42668035097a020c0428cd508f202242b74085806e25044a48d1f1c32191c2af834301ca0332041c01b0042003400180a9099a00d40b5804b80c601043498581010a118408389411a3e1ea2010c01b02d6) (ReplayFast.packedGroup 6 0x51c00a873c8023301457c81f303de311c29c8a608013210431c88a48003002c0038143000a1a4c0068003006a1d941a188ff1bd635fc00080450b861ccc16d897905c5000601a87651206233447f895f1afe37ac1a1800b000e05940ca825f1592018400284790d261cd42c0845f00120004161801b00fe0b6c07284a50119002e005870d0055002e0038143000a1a4c0068003006a11e400584cf0c521c444e285c302ca15fc0778bc308b1002e005800702860014006800303be00fc00885c30e8a15fc2c9858d036200542f7893b0ae1005603589988023001c0028479028616043df89630049002e003800508f2050c0068003006a097c3b2834311fe34fc4ac895f122600942e181650afe06543168cc90b561ce43dc8022800f00140018035023e002c003801908f6133c00880270b0213641d38015128236640df8acf159a35244ad88e91b1e069a013c011000e001423d8693006a0114399803100990056002800708f6002c00180350e6a045426c4011800e006400284cf08f6002c349800d1a32000c0ef80350e2227140078323091e00c40088039037e005413e80cb0e06263c1f18d7f021e1164396857f0026170a00ac065080e024c20d841d01ea05ea008c2d90e22133c23d80650d26123c00888b1012609f4381898f07c602c410440118c520bc400a4007801a002c03280050d26346400181df006a2e1c558809304fa00440038027001e0c8c02287330cfe005c32e8acf121a100c19e8a26804f1a0449c4017823e0b6413083430b9a094a003c007020d0046001800d1a32002c03281df1562024c13e8b87099a001434980110e1a08d4381401180060034005806515622e1c27184dd097a004400381bf00861d1404d809f0bde004c2c685c2800f00d416c83430006346403281df1562024c13e8b87006a047c01886c71202341c12d8007019d0046001800d1a32002c03281df1562024c13e8b87099a02da005c00b000a123c008400b802e00b40028693000600d40138041008a0254399867f1a1e002a022c00306460112020c01108ea001434980350e6a03f2013c027002e2b24006804f002211d40168035023e001400187350b0200845668acf026e0b444b285a50b52188c3dc88a8805700141958cd8802f005c013c01108ea00b40028693006a009c399804c804f00440018323000a1ce402d84950d6a1aa40234017802211d400280350b021efc4b1823e802300143498003001a077c01a8039099a009c00c8061002e00445678acd0056003c1918403080e0cf413e825b11fe38446f58997144e1f1c029402b800a1a4c0068039099a009c23d858108b235fc4c78d07135e25044708d1f1a9200d400c83a70e6a005c0088acd00062b3c016811f03be00ac1838d2b025220ac3dc8bd304fa014a015c137031e2c1447483950aee2c52013c00d0072133400b800d009e00b401a811f000a1a4c23c813711be23946cc832708b2042c2bf85810241005e0068039099a01840168035023e00143498003001a077c23c8011138a003c1918017083a0644316813711be0b446cc896508b216b42bf87b90065005e3498407080609f419e825b11fe38444af89970e061c2442f88590b59004601a82d9032e23c43b24005804e05ac0138143002e00340158037135a2c4c2c88011000a01cc5cb4011801a00ac0138143006e26b45898591002e006423e83610bf6019401a803902ca004402e86f50bae17642f98343056500ae00b802700de005c23e84ab004e00640bf8003001a077c01c80d309ce00ac0208acf02ca004437a804915ea30040f58ab4808300d43b289030f56046c0b2402b88fa048a013c017003200d40bf8735001a346400181df004e01940158991006219ac34c8041000a12145cb80e30096035401e88110faa22fc03e82f30255012e013800d0006077c0208005161203e468c806501c62e5c01584891486005c0bf8711105a346c3178c7f18f20fec2de8bdd0efe31ea020c02b13221a64334865f004e005c00c8031006a05fc39a800d1a32000c0ef803901a613942738041007a06fc566806d027e1bc425f80430bde06f42b340438006049c4da404180ca0064348873512de081c4c78deb05fe225434181bf03e900ae00b8019004e11f40bf8691006a1cd4001800d03be00c40418683005600145cb8b0900b2126434c86b301f6363c4ad89610f6e0c9c44a8445037e2f8a015c017003200d40bf87350d2200c4013847d01061a0c0068065023e346400181df0072034c273802b102200f40df8acf015e254c4c780410c56010c072809304fa1c0c384870b1056054437a88a4808714945f2851e808306fc0d388b111d205e448684a50e5100f601a811f05b2236444a402b88fa18a4015896e804f00d400b8027005a047c1818737045100ee4ca88cd045100a6566883b069e1ae439d4027806a05fc39a8017003200840168061023e1a4400184ab08fa020c2228683126624f40968d3f0f6e22ac46782d1094e1074060802704aa096c58a8071067a364c09c4027802e03b4001841d001a077c13e8281004e021c0218005125e23bc20b81ab15dd009e4d3821d002e05fc001800d03be25bc012801f04fd008608f82d90d4a1d9200bc17f0d2200d439a800d000602ac2708475090612045c38215005e013434480170042)) (q (ReplayFast.packedGroup 5 0xc8c2c485c10065001e0038035000a00046468001000e00d439a802100122b340018acf000a133c52186930faa023c451870b105600ec37f4009800a001c516898f005a0f8c4ec4007806a1cd40108001000a1a4c00180150322001c564808f0d060cc2003c007105a00d439a8021002a0644016800b0012007c40f8001001a346400181df001e02a40718df5091a122c146821101fe1bbc0ba86f8801f049c0008567000a1a4c001800d03be003c4c788e3175200d2007c4e3099a00fc38480f304fa252c108856d192d002e3dd82568013001c41680350e6a008408f8001000a1a4c001800b00120c1c187831f0f2626bc4d48d071a92390c16080a905ae1234245800f117d002e01a87350042207c0038015032200b408f80610002290c0028693001a346400181df0afe058c183813711be238400e84570b7e002a007c6710df20422005c82d131a26a437f878b10de218c6274007801a11d401c84cd105a00d439a8021002a064401680610002290c00286931a32000c0ef80070016003c183881f0012007c093801b0882008c68f88c711c201e409c80e5056a03da011c82d131a26a438486ff0f1209f443788631296084462e401b801a00e427184cd006a1cd4030800114860014349800308da352c462898d01e601dc4de825d021100560008170801f07ec528400b80c2001c01a8735005a047c00080050d261e4c4d880f10605002600680011a32000c0ef813302c5001e01a802d023e00040028453003a237c1814001800a1a4c0068d19000600d400381430012000403280370cf226b4008800b001e0c8c0b2801508b225046cc895b014e18b402287331a99005600680ba801f00040058011000a00d423c8681074d002e0008011001a001c0a18037135a3464032867900120014349800303be00d423c800f0646059422c89411b32347c4ad80a70c5618b40054011800a003400184ae801f001c0028479000200dc0a1800d1a32000c0ef803509b225046838d1f135e0094005848f000200240038005001a00e40078a0d141617ea007c61909d2178c2cb400b80ca2ac425e810701261cb41a1827d0601000600280350016000400780450e6619fc69d400f825e00060058035000a1a4c00084cf000e11e400484591282347c3b28acd00062b3c6cc894f122a042c17d81248013001c0a18005001a000c2bf85810b85000600580070286000c00681df007e2b240008acf159a0024008800f0646170c3a288a50806163431e83c0802300142c080350e6a000c0058ac900022b3c5668009001a001c0b2803f08f2050c34981df005e013468181670022125435a8cb90ae2) (q (ReplayFast.packedGroup 4 0x16240b58b1f00661f2c34080950e6614a46204009800205ac01a8735000e00640008a43000a1a4c0068d190006077c004806500222ac4049827d002e002c16e8a4f0cfe072c4c6846d0e161c34384899b159e20ac594875a801700d4001800d1a32002403281df000e006455880930e6a09f400b801100020014349868111ba0d94385808e801300d439a8007000a1a042368098800f00040028003001a00d40038009064616240b5809d0066047c00987cb0ac2025405281bf1a8d0026000816b000a0024005814b1235002e0038001148600340018567001606fc021881f001e2b3c3ea8029114621044de897511122f6a007c00b103e001c0df80010062001400484770d1200d408f873500221a4c416896f131e26541f18deb1afe25643d58bc9001e0c1c160878b05ae1ee43b78671021e25d2007c7110002003468c800303be058c0b880130c5e17c43a1851c801700c401a87350079002600380050d26003401a8ab10012002c0df83d50d06063c198400b800e003468c80650006077c558809304fa00d439a8343112a24344808d6b007900260068d19000e019400181df1562024c13e8b8709c612f401f80350e6a00440008a43000a1a4c2b3805501e6263c4c68deb1a3e225458a804312ea026c4a64007800205ac0008003000e) (ReplayFast.packedGroup 0 0xc01a80050d26000400380090646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok477589 : (runProg 6 (evenMask 217) (s477589,get4 s477589 0) p477589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h55 h76 h106
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u75 := (R Z5876 u11 11)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s477589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3179,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z803 u12 12),Z4498,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1600,Z5708,Z1600,Z1600⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z273,Z3293,Z273,Z273⟩,⟨(R u55 (R u21 Z1142 21) 55),Z4900,(R u55 (R u21 Z1142 21) 55),(R u55 (R u21 Z1142 21) 55)⟩,⟨Z1849,Z5867,Z1849,Z1849⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z388,Z3522,Z388,Z388⟩,⟨Z1336,Z5289,Z1336,Z1336⟩,Z2037,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨(R u109 Z648 109),Z3811,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1521,Z5487,Z1521,Z1521⟩,Z2197,Z3011⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),Z4718,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1639,Z5746,Z1639,Z1639⟩,(R u109 Z2424 109)⟩,⟨⟨Z297,Z3312,Z297,Z297⟩,⟨(R u84 Z1214 84),Z5107,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u109 Z1912 109),Z5888,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R Z2626 u119 119)⟩,⟨⟨(R u65 Z437 65),Z3608,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1385,Z5365,Z1385,Z1385⟩,Z2053,Z2886⟩,⟨⟨Z705,Z3847,Z705,Z705⟩,⟨Z1538,Z5529,Z1538,Z1538⟩,Z2259,Z3035⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3247,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1014 84),Z4812,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u34 Z1724 34),Z5765,(R u34 Z1724 34),(R u34 Z1724 34)⟩,Z2477⟩,⟨⟨Z329,Z3328,Z329,Z329⟩,⟨(R Z1259 u17 17),Z5161,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R Z1971 u98 98),Z2748⟩,⟨⟨(R u76 Z486 76),Z3644,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u21 Z1449 21),Z5415,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2069,(R u113 Z2930 113)⟩,⟨⟨Z724,Z3880,Z724,Z724⟩,⟨Z1557,Z5609,Z1557,Z1557⟩,(R u106 (R u76 Z2284 76) 106),Z3064⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3274,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1085 21),Z4862,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1791 u33 33),Z5811,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u113 Z2507 113)⟩,⟨⟨Z351,Z3413,Z351,Z351⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,Z2010,Z2773⟩,⟨⟨(R u75 Z557 75),Z3729,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1498 u85 85),Z5459,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u109 (R u106 Z2115 106) 109),(R u106 Z2984 106)⟩,⟨⟨(R u75 Z768 75),Z4272,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1581,Z5645,Z1581,Z1581⟩,(R u109 Z2321 109),Z3102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z809 76),Z4560,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1605,Z5713,Z1605,Z1605⟩,(R u109 Z2365 109)⟩,⟨⟨Z285,Z3297,Z285,Z285⟩,⟨(R u55 Z1149 55),Z5075,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,(R u113 Z2553 113)⟩,⟨⟨Z394,Z3555,Z394,Z394⟩,⟨Z1354,Z5316,Z1354,Z1354⟩,Z2041,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨(R u109 Z660 109),Z3817,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1525,Z5502,Z1525,Z1525⟩,(R u75 Z2225 75),Z3020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨Z1646,Z5751,Z1646,Z1646⟩,Z2452⟩,⟨⟨Z305,Z3316,Z305,Z305⟩,⟨(R u84 Z1221 84),Z5138,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u34 Z1936 34),(R u84 Z2664 84)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3613,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u20 Z1405 20),Z5370,(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2057,(R Z2890 u119 119)⟩,⟨⟨Z712,Z3852,Z712,Z712⟩,⟨Z1545,Z5543,Z1545,Z1545⟩,(R (R Z2266 u12 12) u42 42),Z3044⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3259 u119 119),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),Z4833,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5775,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,Z2481⟩,⟨⟨Z335,Z3375,Z335,Z335⟩,⟨Z1273,Z5167,Z1273,Z1273⟩,(R Z1975 u98 98),Z2754⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3651,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u21 Z1465 21),Z5437,(R u21 Z1465 21),(R u21 Z1465 21)⟩,Z2073,(R u113 Z2939 113)⟩,⟨⟨(R Z749 u11 11),Z3888,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1562,Z5620,Z1562,Z1562⟩,(R u45 Z2305 45),Z3080⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3278,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1117,Z4872,Z1117,Z1117⟩,⟨Z1799,Z5815,Z1799,Z1799⟩,(R u113 Z2511 113)⟩,⟨⟨Z357,Z3420,Z357,Z357⟩,⟨Z1321,Z5221,Z1321,Z1321⟩,(R Z2024 u119 119),Z2781⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3756,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,(R u106 Z2166 106),(R u106 Z2989 106)⟩,⟨⟨Z779,Z4328,Z779,Z779⟩,⟨Z1587,Z5649,Z1587,Z1587⟩,(R u109 Z2325 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z819,Z4572,Z819,Z819⟩,⟨Z1616,Z5724,Z1616,Z1616⟩,(R u109 Z2409 109)⟩,⟨⟨Z289,Z3302,Z289,Z289⟩,⟨(R (R Z1177 u85 85) u119 119),Z5084,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R Z1866 u98 98),Z5877,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨Z400,Z3561,Z400,Z400⟩,⟨Z1374,Z5326,Z1374,Z1374⟩,Z2045,(R u55 Z2848 55)⟩,⟨⟨Z682,Z3822,Z682,Z682⟩,⟨Z1529,Z5508,Z1529,Z1529⟩,(R u75 Z2233 75),Z3024⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u55 Z3219 55),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u20 Z1000 20),Z4794,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1654,Z5756,Z1654,Z1654⟩,Z2456⟩,⟨⟨Z310,Z3320,Z310,Z310⟩,⟨Z1232,Z5146,Z1232,Z1232⟩,(R u34 Z1943 34),(R u84 Z2672 84)⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨(R u84 Z1431 84),Z5377,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2061,(R u49 Z2895 49)⟩,⟨⟨Z716,Z3856,Z716,Z716⟩,⟨Z1549,Z5573,Z1549,Z1549⟩,(R u106 Z2270 106),Z3048⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3263 u119 119),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4844,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1772,Z5782,Z1772,Z1772⟩,Z2485⟩,⟨⟨Z342,Z3382,Z342,Z342⟩,⟨Z1285,Z5182,Z1285,Z1285⟩,Z1984,(R Z2758 u53 53)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3690,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨Z1479,Z5441,Z1479,Z1479⟩,Z2077,Z2959⟩,⟨⟨(R u75 Z756 75),Z4030,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1572,Z5628,Z1572,Z1572⟩,(R u109 Z2313 109),Z3085⟩⟩,⟨⟨⟨Z261,Z3282,Z261,Z261⟩,⟨Z1121,Z4879,Z1121,Z1121⟩,⟨Z1815,Z5832,Z1815,Z1815⟩,(R u113 Z2515 113)⟩,⟨⟨Z377,Z3467,Z377,Z377⟩,⟨Z1326,Z5263,Z1326,Z1326⟩,(R Z2029 u119 119),Z2785⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3761,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,⟨Z1509,Z5472,Z1509,Z1509⟩,(R u106 Z2181 106),Z2999⟩,⟨⟨Z786,Z4446,Z786,Z786⟩,⟨Z1592,Z5658,Z1592,Z1592⟩,(R u45 Z2331 45),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3199,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z827,Z4694,Z827,Z827⟩,⟨Z1630,Z5729,Z1630,Z1630⟩,(R u109 Z2419 109)⟩,⟨⟨Z293,Z3308,Z293,Z293⟩,⟨(R (R Z1181 u85 85) u119 119),Z5098,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R Z1870 u98 98),Z5883,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u113 Z2604 113)⟩,⟨⟨Z404,Z3602,Z404,Z404⟩,⟨Z1380,Z5346,Z1380,Z1380⟩,Z2049,Z2880⟩,⟨⟨Z697,Z3830,Z697,Z697⟩,⟨Z1533,Z5521,Z1533,Z1533⟩,Z2242,Z3031⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3238,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z4805,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1658,Z5760,Z1658,Z1658⟩,Z2469⟩,⟨⟨Z323,Z3324,Z323,Z323⟩,⟨Z1241,Z5152,Z1241,Z1241⟩,Z1964,(R u113 Z2712 113)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3637,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u84 Z1438 84),Z5389,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2065,(R u113 Z2921 113)⟩,⟨⟨Z720,Z3866,Z720,Z720⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,(R u106 Z2280 106),Z3052⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3269,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z4857,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨(R Z1786 u33 33),Z5803,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u49 Z2492 49)⟩,⟨⟨Z347,Z3388,Z347,Z347⟩,⟨Z1294,Z5191,Z1294,Z1294⟩,Z1999,Z2769⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3706,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R Z1494 u85 85),Z5450,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2081,(R Z2970 u42 42)⟩,⟨⟨(R u75 Z761 75),Z4170,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1576,Z5641,Z1576,Z1576⟩,(R u109 Z2317 109),Z3095⟩⟩,⟨⟨⟨Z269,Z3286,Z269,Z269⟩,⟨(R Z1125 u85 85),Z4895,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u34 Z1820 34),Z5853,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u113 Z2519 113)⟩,⟨⟨Z382,Z3475,Z382,Z382⟩,⟨Z1332,Z5271,Z1332,Z1332⟩,Z2033,(R u55 Z2797 55)⟩,⟨⟨(R u76 Z604 76),Z3771,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1516,Z5483,Z1516,Z1516⟩,(R u106 (R Z2186 u98 98) 106),Z3004⟩,⟨⟨Z793,Z4470,Z793,Z793⟩,⟨Z1596,Z5664,Z1596,Z1596⟩,(R u109 Z2357 109),Z3171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z804 76),Z4516,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1602,Z5709,Z1602,Z1602⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z276,Z3294,Z276,Z276⟩,⟨(R u21 Z1143 21),Z4902,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1850,Z5868,Z1850,Z1850⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z389,Z3524,Z389,Z389⟩,⟨Z1338,Z5309,Z1338,Z1338⟩,Z2038,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨(R u109 Z651 109),Z3813,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1522,Z5498,Z1522,Z1522⟩,Z2220,Z3012⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3205,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z921 84),Z4720,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1641,Z5748,Z1641,Z1641⟩,Z2435⟩,⟨⟨Z298,Z3313,Z298,Z298⟩,⟨(R u84 Z1215 84),Z5121,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1920,Z5889,Z1920,Z1920⟩,(R u20 Z2646 20)⟩,⟨⟨(R u65 Z440 65),Z3609,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u75 Z1386 75),Z5367,(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2054,(R Z2887 u119 119)⟩,⟨⟨Z708,Z3848,Z708,Z708⟩,⟨Z1539,Z5530,Z1539,Z1539⟩,(R Z2263 u42 42),Z3037⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3250,(R Z113 u11 11),(R Z113 u11 11)⟩,⟨(R u84 Z1016 84),Z4816,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5766,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,Z2478⟩,⟨⟨Z330,Z3343,Z330,Z330⟩,⟨(R Z1260 u17 17),Z5163,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R Z1972 u98 98),Z2749⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3645,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u21 Z1452 21),Z5416,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z2070,(R u113 Z2933 113)⟩,⟨⟨Z732,Z3881,Z732,Z732⟩,⟨Z1559,Z5611,Z1559,Z1559⟩,Z2285,Z3077⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3275,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1086 21),Z4863,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1796,Z5812,Z1796,Z1796⟩,(R u113 Z2508 113)⟩,⟨⟨Z352,Z3415,Z352,Z352⟩,⟨Z1318,Z5218,Z1318,Z1318⟩,Z2012,Z2774⟩,⟨⟨(R u75 Z564 75),Z3730,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R Z1499 u85 85),Z5460,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u109 (R u106 Z2116 106) 109),Z2985⟩,⟨⟨Z770,Z4298,Z770,Z770⟩,⟨Z1582,Z5646,Z1582,Z1582⟩,(R u109 Z2322 109),Z3103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3189,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z810 76),Z4566,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,(R u45 Z2383 45)⟩,⟨⟨Z286,Z3298,Z286,Z286⟩,⟨Z1163,Z5077,Z1163,Z1163⟩,⟨Z1861,Z5873,Z1861,Z1861⟩,(R u113 Z2557 113)⟩,⟨⟨Z395,Z3557,Z395,Z395⟩,⟨Z1368,Z5318,Z1368,Z1368⟩,Z2042,Z2840⟩,⟨⟨(R u109 Z664 109),Z3818,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1526,Z5504,Z1526,Z1526⟩,(R u75 Z2230 75),Z3021⟩⟩,⟨⟨⟨Z35,Z3211,Z35,Z35⟩,⟨(R u84 Z967 84),Z4784,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1647,Z5752,Z1647,Z1647⟩,Z2453⟩,⟨⟨Z307,Z3317,Z307,Z307⟩,⟨(R u84 Z1225 84),Z5140,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u34 Z1937 34),(R u84 Z2667 84)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3614,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u84 Z1422 84),Z5371,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2058,(R Z2891 u119 119)⟩,⟨⟨Z713,Z3853,Z713,Z713⟩,⟨Z1546,Z5545,Z1546,Z1546⟩,(R Z2267 u12 12),Z3045⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3260,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u84 Z1020 84),Z4834,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5779,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,Z2482⟩,⟨⟨Z336,Z3376,Z336,Z336⟩,⟨Z1274,Z5168,Z1274,Z1274⟩,(R Z1976 u98 98),(R Z2755 u53 53)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3654,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1474,Z5438,Z1474,Z1474⟩,Z2074,Z2946⟩,⟨⟨(R Z750 u11 11),Z3889,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1563,Z5621,Z1563,Z1563⟩,(R u45 Z2309 45),Z3081⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3279,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1118,Z4875,Z1118,Z1118⟩,⟨Z1812,Z5816,Z1812,Z1812⟩,(R u113 Z2512 113)⟩,⟨⟨Z362,Z3452,Z362,Z362⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,(R Z2026 u119 119),Z2782⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3758,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨Z1505,Z5464,Z1505,Z1505⟩,(R u106 Z2172 106),(R u106 Z2991 106)⟩,⟨⟨Z780,Z4334,Z780,Z780⟩,⟨Z1588,Z5650,Z1588,Z1588⟩,(R u109 Z2326 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3196,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z820 76),Z4584,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1622,Z5726,Z1622,Z1622⟩,(R u109 Z2410 109)⟩,⟨⟨Z290,Z3303,Z290,Z290⟩,⟨(R (R Z1178 u85 85) u119 119),Z5086,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R Z1867 u98 98),Z5879,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨Z401,Z3598,Z401,Z401⟩,⟨(R u75 Z1377 75),Z5327,(R u75 Z1377 75),(R u75 Z1377 75)⟩,Z2046,Z2854⟩,⟨⟨Z683,Z3823,Z683,Z683⟩,⟨Z1530,Z5515,Z1530,Z1530⟩,(R u75 Z2234 75),Z3025⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u55 Z3220 55),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z4801,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1655,Z5757,Z1655,Z1655⟩,Z2459⟩,⟨⟨Z320,Z3321,Z320,Z320⟩,⟨Z1235,Z5147,Z1235,Z1235⟩,Z1953,(R u84 Z2673 84)⟩,⟨⟨Z465,Z3632,Z465,Z465⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5378,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2062,(R u49 Z2902 49)⟩,⟨⟨Z717,Z3857,Z717,Z717⟩,⟨Z1550,Z5574,Z1550,Z1550⟩,(R u106 Z2271 106),Z3049⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3264,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z4851,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1774,Z5784,Z1774,Z1774⟩,Z2486⟩,⟨⟨Z343,Z3384,Z343,Z343⟩,⟨Z1286,Z5183,Z1286,Z1286⟩,(R u55 Z1985 55),(R Z2759 u53 53)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3691,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨Z1480,Z5442,Z1480,Z1480⟩,Z2078,(R Z2967 u42 42)⟩,⟨⟨(R u75 Z757 75),Z4032,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1573,Z5638,Z1573,Z1573⟩,(R u109 Z2314 109),Z3089⟩⟩,⟨⟨⟨Z262,Z3283,Z262,Z262⟩,⟨Z1122,Z4880,Z1122,Z1122⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,(R u113 Z2516 113)⟩,⟨⟨Z378,Z3470,Z378,Z378⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,Z2030,Z2786⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3765,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1510,Z5477,Z1510,Z1510⟩,(R u106 (R Z2183 u98 98) 106),Z3000⟩,⟨⟨Z787,Z4450,Z787,Z787⟩,⟨Z1593,Z5659,Z1593,Z1593⟩,(R u45 Z2332 45),Z3153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1633,Z5730,Z1633,Z1633⟩,(R u109 Z2420 109)⟩,⟨⟨Z294,Z3309,Z294,Z294⟩,⟨(R u20 Z1201 20),Z5100,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u109 Z1899 109),Z5884,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2615 113)⟩,⟨⟨Z405,Z3603,Z405,Z405⟩,⟨(R u75 Z1381 75),Z5352,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2050,Z2881⟩,⟨⟨Z700,Z3842,Z700,Z700⟩,⟨Z1534,Z5523,Z1534,Z1534⟩,Z2247,Z3032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3241,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),Z4808,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5762,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2470⟩,⟨⟨Z324,Z3325,Z324,Z324⟩,⟨Z1242,Z5153,Z1242,Z1242⟩,Z1965,(R u113 Z2713 113)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3639,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5393,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2066,(R u113 Z2924 113)⟩,⟨⟨Z721,Z3868,Z721,Z721⟩,⟨Z1554,Z5603,Z1554,Z1554⟩,(R u106 (R u76 Z2281 76) 106),Z3053⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3270,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z4858,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R Z1787 u33 33),Z5807,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u49 Z2496 49)⟩,⟨⟨Z348,Z3390,Z348,Z348⟩,⟨Z1295,Z5195,Z1295,Z1295⟩,Z2004,Z2770⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3725,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R Z1495 u85 85),Z5452,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2082,(R Z2971 u42 42)⟩,⟨⟨(R u75 Z762 75),Z4234,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1577,Z5642,Z1577,Z1577⟩,(R u109 Z2318 109),Z3099⟩⟩,⟨⟨⟨Z270,Z3288,Z270,Z270⟩,⟨(R Z1126 u85 85),Z4896,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1823,Z5863,Z1823,Z1823⟩,(R u113 Z2521 113)⟩,⟨⟨Z383,Z3517,Z383,Z383⟩,⟨Z1333,Z5272,Z1333,Z1333⟩,Z2034,(R u55 Z2804 55)⟩,⟨⟨(R u76 Z617 76),Z3773,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1517,Z5484,Z1517,Z1517⟩,(R u106 (R Z2187 u98 98) 106),Z3005⟩,⟨⟨Z797,Z4474,Z797,Z797⟩,⟨Z1597,Z5676,Z1597,Z1597⟩,(R u109 Z2358 109),Z3173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3185,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z4534,Z807,Z807⟩,⟨Z1603,Z5711,Z1603,Z1603⟩,(R u109 Z2363 109)⟩,⟨⟨Z277,Z3295,Z277,Z277⟩,⟨(R u55 (R u21 Z1144 21) 55),Z5058,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨Z1851,Z5869,Z1851,Z1851⟩,(R u113 Z2549 113)⟩,⟨⟨Z392,Z3525,Z392,Z392⟩,⟨Z1340,Z5314,Z1340,Z1340⟩,Z2039,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨(R u109 Z654 109),Z3814,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1523,Z5499,Z1523,Z1523⟩,Z2223,Z3015⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3207,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),Z4758,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1642,Z5749,Z1642,Z1642⟩,Z2440⟩,⟨⟨Z299,Z3314,Z299,Z299⟩,⟨(R u84 Z1219 84),Z5122,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1924,Z5890,Z1924,Z1924⟩,(R u20 Z2648 20)⟩,⟨⟨(R u65 Z441 65),Z3610,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u75 Z1387 75),Z5368,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2055,(R Z2888 u119 119)⟩,⟨⟨Z709,Z3849,Z709,Z709⟩,⟨Z1542,Z5532,Z1542,Z1542⟩,(R (R Z2264 u12 12) u42 42),Z3042⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3256,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u84 Z1017 84),Z4821,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5767,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,Z2479⟩,⟨⟨Z333,Z3372,Z333,Z333⟩,⟨(R Z1261 u17 17),Z5164,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R Z1973 u98 98),Z2750⟩,⟨⟨(R u76 Z496 76),Z3647,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u21 Z1458 21),Z5430,(R u21 Z1458 21),(R u21 Z1458 21)⟩,Z2071,(R u113 Z2934 113)⟩,⟨⟨(R Z745 u11 11),Z3882,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1560,Z5612,Z1560,Z1560⟩,(R u76 Z2287 76),Z3078⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3276,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z4864,Z1096,Z1096⟩,⟨Z1797,Z5813,Z1797,Z1797⟩,(R u113 Z2509 113)⟩,⟨⟨Z353,Z3417,Z353,Z353⟩,⟨Z1319,Z5219,Z1319,Z1319⟩,Z2016,Z2776⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3732,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,(R u109 Z2122 109),(R u106 Z2986 106)⟩,⟨⟨Z774,Z4318,Z774,Z774⟩,⟨Z1583,Z5647,Z1583,Z1583⟩,(R u109 Z2323 109),Z3104⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3191,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u76 Z814 76),Z4568,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1609,Z5716,Z1609,Z1609⟩,(R u45 Z2384 45)⟩,⟨⟨Z287,Z3299,Z287,Z287⟩,⟨Z1172,Z5078,Z1172,Z1172⟩,⟨Z1862,Z5874,Z1862,Z1862⟩,(R Z2574 u98 98)⟩,⟨⟨Z397,Z3559,Z397,Z397⟩,⟨(R u75 Z1370 75),Z5319,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2043,(R u55 Z2842 55)⟩,⟨⟨Z665,Z3820,Z665,Z665⟩,⟨Z1527,Z5505,Z1527,Z1527⟩,(R u75 Z2231 75),Z3022⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u55 Z3216 55),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z969 84),Z4788,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1648,Z5753,Z1648,Z1648⟩,Z2454⟩,⟨⟨Z308,Z3318,Z308,Z308⟩,⟨(R u84 Z1226 84),Z5143,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1940,(R u84 Z2669 84)⟩,⟨⟨(R u65 Z449 65),Z3615,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1425 84),Z5372,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2059,Z2892⟩,⟨⟨Z714,Z3854,Z714,Z714⟩,⟨Z1547,Z5555,Z1547,Z1547⟩,(R (R Z2268 u12 12) u42 42),Z3046⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3261 u119 119),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1021 84),Z4838,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,Z2483⟩,⟨⟨Z340,Z3378,Z340,Z340⟩,⟨Z1282,Z5169,Z1282,Z1282⟩,Z1977,(R Z2756 u53 53)⟩,⟨⟨(R u106 Z504 106),Z3680,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1476,Z5439,Z1476,Z1476⟩,Z2075,Z2947⟩,⟨⟨(R u75 Z751 75),Z3890,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1569,Z5622,Z1569,Z1569⟩,(R u45 Z2311 45),Z3082⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,Z4877,Z1119,Z1119⟩,⟨Z1813,Z5828,Z1813,Z1813⟩,(R u113 Z2513 113)⟩,⟨⟨Z366,Z3460,Z366,Z366⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,(R Z2027 u119 119),Z2783⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z3759,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,⟨Z1507,Z5465,Z1507,Z1507⟩,(R u106 Z2174 106),(R u106 Z2992 106)⟩,⟨⟨Z781,Z4350,Z781,Z781⟩,⟨Z1589,Z5652,Z1589,Z1589⟩,(R u109 Z2327 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3197,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z821 76),Z4602,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1627,Z5727,Z1627,Z1627⟩,(R u109 Z2411 109)⟩,⟨⟨Z291,Z3304,Z291,Z291⟩,⟨(R (R Z1179 u85 85) u119 119),Z5090,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R Z1868 u98 98),Z5880,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u49 Z2589 49)⟩,⟨⟨Z402,Z3599,Z402,Z402⟩,⟨Z1378,Z5329,Z1378,Z1378⟩,Z2047,Z2877⟩,⟨⟨Z685,Z3824,Z685,Z685⟩,⟨Z1531,Z5516,Z1531,Z1531⟩,(R u75 Z2235 75),Z3026⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u55 Z3229 55),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z4802,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1656,Z5758,Z1656,Z1656⟩,Z2460⟩,⟨⟨Z321,Z3322,Z321,Z321⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,Z1954,(R u84 Z2674 84)⟩,⟨⟨(R Z480 u12 12),Z3633,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 Z1435 84),Z5386,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2063,(R u49 Z2908 49)⟩,⟨⟨Z718,Z3860,Z718,Z718⟩,⟨Z1551,Z5592,Z1551,Z1551⟩,(R u106 (R u76 Z2272 76) 106),Z3050⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3265,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z4854,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1782,Z5785,Z1782,Z1782⟩,Z2487⟩,⟨⟨Z345,Z3385,Z345,Z345⟩,⟨Z1287,Z5185,Z1287,Z1287⟩,(R u55 Z1987 55),Z2763⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3692,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨Z1485,Z5443,Z1485,Z1485⟩,Z2079,Z2968⟩,⟨⟨Z758,Z4146,Z758,Z758⟩,⟨Z1574,Z5639,Z1574,Z1574⟩,(R u109 Z2315 109),Z3090⟩⟩,⟨⟨⟨Z263,Z3284,Z263,Z263⟩,⟨(R Z1123 u85 85),Z4889,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1818,Z5834,Z1818,Z1818⟩,(R u113 Z2517 113)⟩,⟨⟨Z380,Z3472,Z380,Z380⟩,⟨Z1330,Z5268,Z1330,Z1330⟩,Z2031,(R u55 Z2792 55)⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z3767,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨Z1511,Z5479,Z1511,Z1511⟩,(R u106 (R Z2184 u98 98) 106),Z3002⟩,⟨⟨Z791,Z4454,Z791,Z791⟩,⟨Z1594,Z5661,Z1594,Z1594⟩,(R u45 Z2333 45),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3201,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1635,Z5742,Z1635,Z1635⟩,(R u109 Z2422 109)⟩,⟨⟨Z295,Z3310,Z295,Z295⟩,⟨(R u84 Z1209 84),Z5101,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1906 109),Z5885,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2616 113)⟩,⟨⟨Z406,Z3604,Z406,Z406⟩,⟨(R u75 Z1383 75),Z5363,(R u75 Z1383 75),(R u75 Z1383 75)⟩,Z2051,Z2882⟩,⟨⟨Z702,Z3843,Z702,Z702⟩,⟨Z1536,Z5527,Z1536,Z1536⟩,Z2248,Z3033⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3243,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1012 84),Z4809,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5763,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2475⟩,⟨⟨Z325,Z3326,Z325,Z325⟩,⟨(R Z1256 u17 17),Z5155,(R Z1256 u17 17),(R Z1256 u17 17)⟩,Z1966,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨(R Z484 u42 42),Z3641,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,Z2067,(R u113 Z2927 113)⟩,⟨⟨Z722,Z3874,Z722,Z722⟩,⟨Z1555,Z5604,Z1555,Z1555⟩,(R u106 Z2282 106),Z3055⟩⟩,⟨⟨⟨Z194,Z3271,Z194,Z194⟩,⟨Z1076,Z4859,Z1076,Z1076⟩,⟨(R Z1788 u33 33),Z5809,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53)⟩,⟨⟨Z349,Z3395,Z349,Z349⟩,⟨Z1298,Z5197,Z1298,Z1298⟩,Z2007,Z2771⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3726,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨Z1496,Z5453,Z1496,Z1496⟩,(R (R Z2107 u33 33) u42 42),(R Z2972 u42 42)⟩,⟨⟨Z764,Z4256,Z764,Z764⟩,⟨Z1578,Z5643,Z1578,Z1578⟩,(R u109 Z2319 109),Z3100⟩⟩,⟨⟨⟨Z271,Z3291,Z271,Z271⟩,⟨Z1129,Z4897,Z1129,Z1129⟩,⟨(R u34 Z1829 34),Z5864,(R u34 Z1829 34),(R u34 Z1829 34)⟩,Z2522⟩,⟨⟨Z386,Z3519,Z386,Z386⟩,⟨Z1334,Z5281,Z1334,Z1334⟩,Z2035,(R u55 Z2807 55)⟩,⟨⟨(R u45 Z622 45),Z3774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1518,Z5485,Z1518,Z1518⟩,(R u106 (R Z2188 u98 98) 106),Z3006⟩,⟨⟨(R Z798 u12 12),Z4476,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1598,Z5679,Z1598,Z1598⟩,(R u109 Z2359 109),Z3175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3186,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u76 Z808 76),Z4558,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1604,Z5712,Z1604,Z1604⟩,(R u109 Z2364 109)⟩,⟨⟨Z284,Z3296,Z284,Z284⟩,⟨(R u55 (R u21 Z1145 21) 55),Z5063,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨Z1852,Z5870,Z1852,Z1852⟩,(R u113 Z2550 113)⟩,⟨⟨Z393,Z3553,Z393,Z393⟩,⟨Z1341,Z5315,Z1341,Z1341⟩,Z2040,(R u55 Z2812 55)⟩,⟨⟨(R u109 Z659 109),Z3816,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1524,Z5500,Z1524,Z1524⟩,(R u75 Z2224 75),Z3018⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z923 84),Z4760,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1645,Z5750,Z1645,Z1645⟩,Z2446⟩,⟨⟨Z300,Z3315,Z300,Z300⟩,⟨(R u84 Z1220 84),Z5123,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u34 Z1931 34),(R u84 Z2661 84)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3612,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u20 Z1403 20),Z5369,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2056,(R Z2889 u119 119)⟩,⟨⟨Z711,Z3850,Z711,Z711⟩,⟨Z1543,Z5542,Z1543,Z1543⟩,(R (R Z2265 u12 12) u42 42),Z3043⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R Z3258 u119 119),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u84 Z1018 84),Z4832,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5774,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2480⟩,⟨⟨Z334,Z3373,Z334,Z334⟩,⟨Z1262,Z5166,Z1262,Z1262⟩,Z1974,Z2751⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3649,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u21 Z1464 21),Z5435,(R u21 Z1464 21),(R u21 Z1464 21)⟩,Z2072,(R u113 Z2937 113)⟩,⟨⟨Z748,Z3887,Z748,Z748⟩,⟨Z1561,Z5619,Z1561,Z1561⟩,(R u45 Z2297 45),Z3079⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3277,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1116,Z4871,Z1116,Z1116⟩,⟨Z1798,Z5814,Z1798,Z1798⟩,(R u113 Z2510 113)⟩,⟨⟨Z355,Z3418,Z355,Z355⟩,⟨Z1320,Z5220,Z1320,Z1320⟩,Z2021,Z2778⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3741,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,(R u106 Z2165 106),(R u106 Z2988 106)⟩,⟨⟨Z777,Z4322,Z777,Z777⟩,⟨Z1584,Z5648,Z1584,Z1584⟩,(R u109 Z2324 109),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3193,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z816 76),Z4570,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1610,Z5721,Z1610,Z1610⟩,(R u45 Z2396 45)⟩,⟨⟨Z288,Z3301,Z288,Z288⟩,⟨(R Z1176 u85 85),Z5080,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R Z1865 u98 98),Z5875,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2575⟩,⟨⟨Z399,Z3560,Z399,Z399⟩,⟨(R u75 Z1373 75),Z5322,(R u75 Z1373 75),(R u75 Z1373 75)⟩,Z2044,(R u55 Z2843 55)⟩,⟨⟨Z671,Z3821,Z671,Z671⟩,⟨Z1528,Z5507,Z1528,Z1528⟩,Z2232,Z3023⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3218,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z988,Z4790,Z988,Z988⟩,⟨Z1653,Z5755,Z1653,Z1653⟩,Z2455⟩,⟨⟨Z309,Z3319,Z309,Z309⟩,⟨(R u84 Z1227 84),Z5144,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u34 Z1942 34),(R u84 Z2670 84)⟩,⟨⟨(R u65 Z452 65),Z3616,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z5376,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2060,Z2893⟩,⟨⟨Z715,Z3855,Z715,Z715⟩,⟨Z1548,Z5572,Z1548,Z1548⟩,(R u106 Z2269 106),Z3047⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z3262 u119 119),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1022 84),Z4841,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1770,Z5781,Z1770,Z1770⟩,Z2484⟩,⟨⟨Z341,Z3380,Z341,Z341⟩,⟨Z1283,Z5170,Z1283,Z1283⟩,(R u55 Z1983 55),(R Z2757 u53 53)⟩,⟨⟨(R u106 Z505 106),Z3689,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1477,Z5440,Z1477,Z1477⟩,Z2076,Z2950⟩,⟨⟨(R u75 Z755 75),Z3998,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1570,Z5624,Z1570,Z1570⟩,(R u45 Z2312 45),Z3084⟩⟩,⟨⟨⟨Z247,Z3281,Z247,Z247⟩,⟨Z1120,Z4878,Z1120,Z1120⟩,⟨Z1814,Z5829,Z1814,Z1814⟩,(R u113 Z2514 113)⟩,⟨⟨Z368,Z3463,Z368,Z368⟩,⟨Z1324,Z5258,Z1324,Z1324⟩,(R Z2028 u119 119),Z2784⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z3760,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,⟨Z1508,Z5468,Z1508,Z1508⟩,(R u106 Z2178 106),Z2994⟩,⟨⟨Z785,Z4366,Z785,Z785⟩,⟨Z1590,Z5653,Z1590,Z1590⟩,(R u109 Z2328 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z822 76),Z4630,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1629,Z5728,Z1629,Z1629⟩,(R u109 Z2412 109)⟩,⟨⟨Z292,Z3307,Z292,Z292⟩,⟨(R Z1180 u119 119),Z5097,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1869,Z5881,Z1869,Z1869⟩,(R u113 Z2603 113)⟩,⟨⟨Z403,Z3601,Z403,Z403⟩,⟨(R u75 Z1379 75),Z5341,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2048,Z2878⟩,⟨⟨Z688,Z3825,Z688,Z688⟩,⟨Z1532,Z5517,Z1532,Z1532⟩,Z2236,Z3030⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3234,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1009 84),Z4803,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1657,Z5759,Z1657,Z1657⟩,Z2461⟩,⟨⟨Z322,Z3323,Z322,Z322⟩,⟨Z1239,Z5149,Z1239,Z1239⟩,Z1960,Z2675⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3635,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5387,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2064,(R u49 Z2913 49)⟩,⟨⟨Z719,Z3861,Z719,Z719⟩,⟨Z1552,Z5593,Z1552,Z1552⟩,(R u106 Z2279 106),Z3051⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3267,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u21 Z1047 21) u53 53),Z4855,(R (R u21 Z1047 21) u53 53),(R (R u21 Z1047 21) u53 53)⟩,⟨Z1783,Z5792,Z1783,Z1783⟩,(R u49 Z2490 49)⟩,⟨⟨Z346,Z3386,Z346,Z346⟩,⟨Z1288,Z5188,Z1288,Z1288⟩,(R u55 Z1996 55),Z2764⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z3694,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,⟨Z1486,Z5449,Z1486,Z1486⟩,Z2080,(R Z2969 u42 42)⟩,⟨⟨Z759,Z4152,Z759,Z759⟩,⟨Z1575,Z5640,Z1575,Z1575⟩,(R u109 Z2316 109),Z3091⟩⟩,⟨⟨⟨Z268,Z3285,Z268,Z268⟩,⟨(R Z1124 u85 85),Z4894,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u34 Z1819 34),Z5836,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u113 Z2518 113)⟩,⟨⟨Z381,Z3473,Z381,Z381⟩,⟨Z1331,Z5269,Z1331,Z1331⟩,Z2032,(R u55 Z2795 55)⟩,⟨⟨(R u76 Z603 76),Z3769,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1512,Z5480,Z1512,Z1512⟩,(R u106 Z2185 106),Z3003⟩,⟨⟨Z792,Z4458,Z792,Z792⟩,⟨Z1595,Z5662,Z1595,Z1595⟩,(R u109 (R u106 Z2356 106) 109),Z3169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4710,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,Z5743,Z1636,Z1636⟩,(R u109 Z2423 109)⟩,⟨⟨Z296,Z3311,Z296,Z296⟩,⟨(R u84 Z1213 84),Z5103,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1911 109),Z5886,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z414 1),Z3606,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u75 Z1384 75),Z5364,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2052,Z2883⟩,⟨⟨Z703,Z3845,Z703,Z703⟩,⟨Z1537,Z5528,Z1537,Z1537⟩,Z2250,Z3034⟩⟩,⟨⟨⟨Z88,Z3244,Z88,Z88⟩,⟨(R u84 Z1013 84),Z4810,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5764,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2476⟩,⟨⟨Z326,Z3327,Z326,Z326⟩,⟨(R Z1257 u17 17),Z5157,(R Z1257 u17 17),(R Z1257 u17 17)⟩,Z1970,Z2734⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3642,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1448,Z5414,Z1448,Z1448⟩,Z2068,(R u113 Z2928 113)⟩,⟨⟨Z723,Z3875,Z723,Z723⟩,⟨Z1556,Z5606,Z1556,Z1556⟩,(R u106 (R u76 Z2283 76) 106),Z3058⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3272,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1084 21),Z4860,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R Z1789 u33 33),Z5810,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2506 113)⟩,⟨⟨Z350,Z3412,Z350,Z350⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,Z2008,Z2772⟩,⟨⟨(R u75 Z550 75),Z3727,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R Z1497 u85 85),Z5456,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u109 (R u106 Z2110 106) 109),(R u106 Z2978 106)⟩,⟨⟨(R u75 Z767 75),Z4270,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1579,Z5644,Z1579,Z1579⟩,(R u109 Z2320 109),Z3101⟩⟩,⟨⟨⟨Z272,Z3292,Z272,Z272⟩,⟨(R u55 (R u21 Z1133 21) 55),Z4899,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨Z1843,Z5865,Z1843,Z1843⟩,(R u49 Z2527 49)⟩,⟨⟨Z387,Z3521,Z387,Z387⟩,⟨Z1335,Z5288,Z1335,Z1335⟩,Z2036,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨(R u45 Z634 45),Z3810,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1519,Z5486,Z1519,Z1519⟩,Z2189,Z3009⟩,⟨⟨(R Z800 u12 12),Z4494,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1599,Z5704,Z1599,Z1599⟩,(R u109 (R u106 Z2360 106) 109),Z3176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p477589 ok477589)
