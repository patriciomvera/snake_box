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
private def s529136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306159669) (lf 57349) (lf 57349)) (node (lf 999887088878043278) (lf 3195187) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 139101174472877) (lf 9298239962830412316700) (lf 139101174472877) (lf 139101174472877)) (node (lf 134155184259220) (lf 9298276018015710412876) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 42334217707533) (lf 70926621122617) (lf 42334217707533) (lf 42334217707533)) (node (lf 1908913) (lf 3309923) (lf 1908913) (lf 1908913)) (node (lf 96718788228421268288176160) (lf 7600959372857044434988) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 6510321741)) (node (node (lf 82209907429036952849072136) (lf 9335178535360133824700) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 1080971125167358006) (lf 63225878470707) (lf 63225878470707)) (node (lf 128107668971721) (lf 8855256909476329340980) (lf 128107668971721) (lf 128107668971721)) (lf 1990885)) (node (node (lf 14563942549) (lf 141303419248833) (lf 14563942549) (lf 14563942549)) (node (lf 1515703) (lf 9371864802941729341456) (lf 1515703) (lf 1515703)) (node (lf 53331750412361) (lf 8855446063959214129210) (lf 53331750412361) (lf 53331750412361)) (lf 130307900154029))) (node (node (node (lf 1204363) (lf 139104933028021) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225564) (lf 3375425) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356146207) (lf 9371729702649489375262) (lf 35738356146207) (lf 35738356146207)) (node (lf 1108007568621101266) (lf 9150666047623862812768) (lf 1108007568621101266) (lf 1108007568621101266))) (node (node (lf 112710479093893) (lf 141303956283625) (lf 112710479093893) (lf 112710479093893)) (node (lf 3020201997) (lf 3482023) (lf 3020201997) (lf 3020201997)) (node (lf 9445602264933595545776) (lf 8264961095818015064110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 6510338079)) (node (node (lf 7674566190327676371080) (lf 1153061709118619838) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834773) (lf 1135019267223158860) (lf 33538661834773) (lf 33538661834773)) (node (lf 1679437) (lf 9298239976024551850036) (lf 1679437) (lf 1679437)) (lf 16443613413)) (node (node (lf 10537361555) (lf 3318163) (lf 10537361555) (lf 10537361555)) (node (lf 105016045559963) (lf 9150296715071022415900) (lf 105016045559963) (lf 105016045559963)) (node (lf 101553901350691461298487368) (lf 8265069192104676802624) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8523751527))) (node (node (node (lf 1105927) (lf 69826975031351) (lf 1105927) (lf 1105927)) (node (lf 15101075617) (lf 3424585) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 8855355976573503766558) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564384969) (lf 1622086) (lf 14564384969) (lf 14564384969))) (node (node (lf 81605370723237347941498886) (lf 17114816755) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1062952877965025420) (lf 3449251) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 47834058006599) (lf 8855301942174068244526) (lf 47834058006599) (lf 47834058006599)) (lf 53332287299617)) (node (node (lf 29139004465171) (lf 70926889590897) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 9150296708473952649232) (lf 134702591025301) (lf 134702591025301)) (node (lf 1062963875027697804) (lf 8265042165009354391606) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7584161865)) (node (node (lf 103914654638235) (lf 3457297) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311931) (lf 8264961085922410414108) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709085556937) (lf 7600977402648716738632) (lf 123709085556937) (lf 123709085556937)) (lf 8657969233))) (node (node (node (lf 1646729) (lf 140204310421687) (lf 1646729) (lf 1646729)) (node (lf 8486322024707295297670) (lf 3342681) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551833775) (lf 7084360466799689891884) (lf 140200551833775) (lf 140200551833775)) (lf 1827037)) (node (node (lf 113810124955783) (lf 141304224768189) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703057) (lf 878307491057238046) (lf 7583703057) (lf 7583703057)) (node (lf 8486430125394151096454) (lf 9298086850338686091310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141302345441489)) (node (node (lf 12147925125) (lf 141304359002361) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 7896026197850478526480) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609573945543) (lf 9371954895824997842998) (lf 122609573945543) (lf 122609573945543)) (lf 68727060930637)) (node (node (lf 8117414157133615939724) (lf 3522847) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687724) (lf 9298059818845317169180) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1522279351986053138) (lf 9371909869724328706120) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 9445818463007429755056)))) (node (node (node (node (lf 155655) (lf 112434676557187077582389300) (lf 155655) (lf 155655)) (node (lf 999903581552459918) (lf 3326259) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7084401006900703232156) (lf 8264916051025648255006) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 5973401671) (lf 9150593980134220103758) (lf 5973401671) (lf 5973401671))) (node (node (lf 81000834017453136398098442) (lf 113643491687329514818043960) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8560118009300832780424) (lf 3244397) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197744829) (lf 9371864818334892130348) (lf 141300197744829) (lf 141300197744829)) (lf 15101305037)) (node (node (lf 97316511015053) (lf 70927023792191) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920815357093109778) (lf 1008911880586788928) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1044949476249747592) (lf 9298023803242437673012) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1892515)) (node (node (lf 14564139169) (lf 9482770506746634698944) (lf 14564139169) (lf 14564139169)) (node (lf 16711622837) (lf 9150512881256066826256) (lf 16711622837) (lf 16711622837)) (node (lf 53331750412305) (lf 9372026955618059157562) (lf 53331750412305) (lf 53331750412305)) (lf 139104396091597))) (node (node (node (lf 7158066364012550996100) (lf 16980549813) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357631633) (lf 3195205) (lf 88521357631633) (lf 88521357631633)) (node (lf 34638576082975) (lf 7896026205547059920926) (lf 34638576082975) (lf 34638576082975)) (node (lf 1777753) (lf 9372063005305799114848) (lf 1777753) (lf 1777753))) (node (node (lf 7526974222789667537028) (lf 9445854497302812360920) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59927477723149) (lf 3228021) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602263833815416992) (lf 9371765740242601426990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17114603743)) (node (node (lf 1204243) (lf 1148555360443547838) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1135030262339436640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 59928820162573) (lf 7896044233139708969014) (lf 59928820162573) (lf 59928820162573)) (lf 1892455)) (node (node (lf 12550660251) (lf 3178765) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 7600833263271384809500) (lf 105015911276699) (lf 105015911276699)) (node (lf 101553901350691461298454544) (lf 9371873836529263165504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7583948847))) (node (node (node (lf 9597689991) (lf 113038991888536552793096246) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 3211601) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 8855446048566051340318) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711950553) (lf 1998964) (lf 16711950553) (lf 16711950553))) (node (node (lf 87420906365067) (lf 2072701) (lf 87420906365067) (lf 87420906365067)) (node (lf 516143) (lf 3416479) (lf 516143) (lf 516143)) (node (lf 12027736546106405347334) (lf 7527172397661583638574) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 106389051217826615441096736)) (node (node (lf 1243022086335799314) (lf 70926889525313) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 134702322458773) (lf 8264916043329066860560) (lf 134702322458773) (lf 134702322458773)) (node (lf 1695823) (lf 8855355989767643299894) (lf 1695823) (lf 1695823)) (lf 16175145189)) (node (node (lf 88521223348365) (lf 3227925) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 9150422815860589019164) (lf 33539064438813) (lf 33539064438813)) (node (lf 132505178579089) (lf 9150503904843137646664) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347177))) (node (node (node (lf 106507) (lf 140204310192311) (lf 106507) (lf 106507)) (node (lf 89464347826477860477239304) (lf 3318163) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9371810785588751548590) (lf 7084387488397454164012) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1810587)) (node (node (lf 7600770206283894702214) (lf 141304224719085) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 819750800632234030) (lf 16174686383) (lf 16174686383)) (node (lf 5436416071) (lf 9298122879135705120814) (lf 5436416071) (lf 5436416071)) (lf 9445746397716005191888)) (node (node (lf 3691241479) (lf 141304358969585) (lf 3691241479) (lf 3691241479)) (node (lf 135801968418983) (lf 8264979093723850162192) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609439662223) (lf 9298276005921082507318) (lf 122609439662223) (lf 122609439662223)) (lf 68726792233005)) (node (node (lf 4228128799) (lf 3293473) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899516968988) (lf 9298077833243826683932) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (lf 7986896947)))) (node (node (node (node (lf 1138821) (lf 13724936103172250566708) (lf 1138821) (lf 1138821)) (node (lf 35736342749201) (lf 3244349) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298010295745849426076) (lf 7379481342685233922078) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 103367511432038939215151174) (lf 9372062995410194464846) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112711552835723) (lf 136905775554793) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959808011) (lf 3162479) (lf 3959808011) (lf 3959808011)) (node (lf 141300197744817) (lf 9372026947921477763116) (lf 141300197744817) (lf 141300197744817)) (lf 2072797)) (node (node (lf 97317584773263) (lf 141304358985975) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816619585683) (lf 927851487487967304) (lf 102816619585683) (lf 102816619585683)) (node (lf 5302231115) (lf 8855337974269622157364) (lf 5302231115) (lf 5302231115)) (lf 1990819)) (node (node (lf 118759605043336) (lf 3187075) (lf 118759605043336) (lf 118759605043336)) (node (lf 1531963) (lf 9298167898639304491024) (lf 1531963) (lf 1531963)) (node (lf 44535388905489) (lf 8265042170506912530496) (lf 44535388905489) (lf 44535388905489)) (lf 139104127590573))) (node (node (node (lf 106501) (lf 69827109511283) (lf 106501) (lf 106501)) (node (lf 15100813471) (lf 3342661) (lf 15100813471) (lf 15100813471)) (node (lf 69823216672799) (lf 8265006123018195828766) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526963769417) (lf 9372081028500401651824) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 7527046286980976582788) (lf 9445854497302006923448) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577741) (lf 3162487) (lf 130304007577741) (lf 130304007577741)) (node (lf 6778626121) (lf 8264979110216524578862) (lf 6778626121) (lf 6778626121)) (lf 14967038111)) (node (node (lf 417811) (lf 70927023841377) (lf 417811) (lf 417811)) (node (lf 103915996995749) (lf 1144046259834699888) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912724082829) (lf 7379562420672666271798) (lf 114912724082829) (lf 114912724082829)) (lf 7986798663)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 7379481341585722294300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132505178595533) (lf 9150593972437638709312) (lf 132505178595533) (lf 132505178595533)) (lf 1648386740367179822))) (node (node (node (lf 13356032135) (lf 136905775538391) (lf 13356032135) (lf 13356032135)) (node (lf 15369347237) (lf 3342673) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117023) (lf 7084333445201925619756) (lf 140200686117023) (lf 140200686117023)) (lf 2040025)) (node (node (lf 113809185431687) (lf 70926889558077) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105872015) (lf 3506559) (lf 105015105872015) (lf 105015105872015)) (node (lf 127007486189767) (lf 9371846805035894243374) (lf 127007486189767) (lf 127007486189767)) (lf 106390194929469984315408416)) (node (node (lf 10537312403) (lf 70926620958785) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 8264925050528321617936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465167) (lf 8265105215404137693238) (lf 5436465167) (lf 5436465167)) (lf 16175145161)) (node (node (lf 121508719763613) (lf 3162391) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506252353681) (lf 8265069196502723313736) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081))) (node (node (node (lf 13624254603) (lf 9150697582724241866934) (lf 13624254603) (lf 13624254603)) (node (lf 1368201) (lf 3473761) (lf 1368201) (lf 1368201)) (node (lf 9371806279240076607646) (lf 7527136367765052981292) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1826971)) (node (node (lf 7600842271574514024582) (lf 141304224653501) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460881) (lf 918829992434565166) (lf 12953460881) (lf 12953460881)) (node (lf 7047159881) (lf 9371954891426951331886) (lf 7047159881) (lf 7047159881)) (lf 9445746397715736690848)) (node (node (lf 1252030385236361222) (lf 141304358904001) (lf 1252030385236361222) (lf 1252030385236361222)) (node (lf 1107986675685277862) (lf 9298023783451228373008) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 999913480378728590) (lf 8265006138411358617658) (lf 999913480378728590) (lf 999913480378728590)) (lf 13429788193594314162220)) (node (node (lf 88521357615247) (lf 3162411) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 8855364982673246896156) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443482329) (lf 8855401037858544992332) (lf 16443482329) (lf 16443482329)) (lf 16443662547)))) (node (node (node (node (lf 1138823) (lf 139104664576181) (lf 1138823) (lf 1138823)) (node (lf 53330676293661) (lf 3244351) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244527) (lf 8264925058224903012382) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804250415303) (lf 9371954913417183887446) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95118293082253) (lf 141303956299993) (lf 95118293082253) (lf 95118293082253)) (node (lf 163831125213194) (lf 3285391) (lf 163831125213194) (lf 163831125213194)) (node (lf 141300197728433) (lf 7379508373079091216430) (lf 141300197728433) (lf 141300197728433)) (lf 16980353181)) (node (node (lf 114909770817677) (lf 141304358756543) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061900174174208146) (lf 1008916280780783688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 13758980235) (lf 8855446060660679245876) (lf 13758980235) (lf 13758980235)) (lf 893029)) (node (node (lf 3959660571) (lf 3252619) (lf 3959660571) (lf 3959660571)) (node (lf 4228341811) (lf 9372062961325334003728) (lf 4228341811) (lf 4228341811)) (node (lf 62128917192777) (lf 8855355995265201438784) (lf 62128917192777) (lf 62128917192777)) (lf 8855504637150434525356))) (node (node (node (lf 10000375941) (lf 69827109511223) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938193) (lf 3260743) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856891422) (lf 9371810767442782191646) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1549304248486510664) (lf 1310752) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 43433863553039) (lf 8523833403) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884109) (lf 3277175) (lf 130304812884109) (lf 130304812884109)) (node (lf 1459221259950292996) (lf 7379562416274619760686) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1843297)) (node (node (lf 12013756563) (lf 70927023808577) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 6862900443329807499280) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (lf 16577781927)) (node (node (lf 33537050976269) (lf 3244303) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 9371729701549977747484) (lf 1548349) (lf 1548349)) (node (lf 114912858284177) (lf 9372026958916594040896) (lf 114912858284177) (lf 114912858284177)) (lf 1974385))) (node (node (node (lf 13490004103) (lf 136905775440087) (lf 13490004103) (lf 13490004103)) (node (lf 11745419399) (lf 3211609) (lf 11745419399) (lf 11745419399)) (node (lf 105015911243935) (lf 8264925065921484406828) (lf 105015911243935) (lf 105015911243935)) (lf 761939)) (node (node (lf 96217938911371) (lf 68726792364093) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465417232526) (lf 3277185) (lf 104465417232526) (lf 104465417232526)) (node (lf 127007486173319) (lf 9371864819434403758126) (lf 127007486173319) (lf 127007486173319)) (lf 123709890961569)) (node (node (lf 1286293) (lf 116061638510497148659564608) (lf 1286293) (lf 1286293)) (node (lf 3691405351) (lf 7379508356586416799760) (lf 3691405351) (lf 3691405351)) (node (lf 6375989263) (lf 9371909859828724056118) (lf 6375989263) (lf 6375989263)) (lf 15906726091)) (node (node (lf 121508719730829) (lf 3293463) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 7896107269240841109532) (lf 68723570810925) (lf 68723570810925)) (node (lf 8855446076609906966672) (lf 9371873840927309676616) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1153054011597586608))) (node (node (node (lf 42332338626571) (lf 70926621139061) (lf 42332338626571) (lf 42332338626571)) (node (lf 1351817) (lf 3162467) (lf 1351817) (lf 1351817)) (node (lf 70922862583841) (lf 8855301941074556616748) (lf 70922862583841) (lf 70922862583841)) (lf 2056395)) (node (node (lf 44532435656719) (lf 9445872513900345131228) (lf 44532435656719) (lf 44532435656719)) (node (lf 1466419) (lf 837769597188259894) (lf 1466419) (lf 1466419)) (node (lf 128107132035271) (lf 9372062977818008420398) (lf 128107132035271) (lf 128107132035271)) (lf 942183)) (node (node (lf 1252047979033116678) (lf 141304224686305) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 4362543157) (lf 7896107262643771342864) (lf 4362543157) (lf 4362543157)) (node (lf 44535523156041) (lf 7600959380553625829434) (lf 44535523156041) (lf 44535523156041)) (lf 132507057873101)) (node (node (lf 122608365609119) (lf 3309867) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 8855446047466539712540) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155184308434) (lf 9371954907919625748556) (lf 134155184308434) (lf 134155184308434)) (lf 16577880243))))) (node (node (node (node (node (lf 90117) (lf 68727329415221) (lf 90117) (lf 90117)) (node (lf 999903581619609754) (lf 3227955) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472861) (lf 9372026939125384740892) (lf 139101174472861) (lf 139101174472861)) (node (lf 134155184308372) (lf 9372062994310682837068) (lf 134155184308372) (lf 134155184308372))) (node (node (lf 80999653353768227677749252) (lf 66528305946681) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515657) (lf 3342691) (lf 1515657) (lf 1515657)) (node (lf 106115691421881) (lf 7896107278036934131756) (lf 106115691421881) (lf 106115691421881)) (lf 8389402717)) (node (node (lf 82209907429036952849055752) (lf 9445872510601273245884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11289668611578937106450) (lf 878307492936286266) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 119311039013001) (lf 8264979113515059462196) (lf 119311039013001) (lf 119311039013001)) (lf 1876131)) (node (node (lf 14563844233) (lf 9482770506747171700960) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 7896134284241535614992) (lf 16711622839) (lf 16711622839)) (node (lf 62127843434569) (lf 9150593969139103825978) (lf 62127843434569) (lf 62127843434569)) (lf 139104396091621))) (node (node (node (lf 1335435) (lf 16712114405) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516225552) (lf 3408193) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823350956079) (lf 8855247890182446678046) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108004270019068102) (lf 9298240000213807661152) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 112711552835717) (lf 141303956283609) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094009357) (lf 3424627) (lf 4094009357) (lf 4094009357)) (node (lf 9445602264933595545760) (lf 8855256906177794457646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8523604047)) (node (node (lf 7674638247921714299016) (lf 9445881521099733975230) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325524299827) (lf 1008923975214694486) (lf 64325524299827) (lf 64325524299827)) (node (lf 5167996941) (lf 9372026952319524274228) (lf 5167996941) (lf 5167996941)) (lf 15906676901)) (node (node (lf 12550643867) (lf 3326211) (lf 12550643867) (lf 12550643867)) (node (lf 138001528627387) (lf 9371657643955939688476) (lf 138001528627387) (lf 138001528627387)) (node (lf 101553310987325458780586000) (lf 8855365002464456196160) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7584145455))) (node (node (node (lf 122887) (lf 113039213253971786519593046) (lf 122887) (lf 122887)) (node (lf 8265006124671624773776) (lf 3162443) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405487) (lf 9150503881753393463326) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885015) (lf 1704016) (lf 16711885015) (lf 16711885015))) (node (node (lf 81605370723245044590043146) (lf 17114816747) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1433647) (lf 3187075) (lf 1433647) (lf 1433647)) (node (lf 43435608825863) (lf 9150449847353957941294) (lf 43435608825863) (lf 43435608825863)) (lf 70925010280481)) (node (node (lf 29139004465157) (lf 70926889590881) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 6420241635954756255760) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898132620) (lf 9371846809433940754486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121032777)) (node (node (lf 86322065875085) (lf 3522833) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 8855256896282189807644) (lf 33539064504365) (lf 33539064504365)) (node (lf 132505178579145) (lf 7896125307828606435400) (lf 132505178579145) (lf 132505178579145)) (lf 8657969201))) (node (node (node (lf 1138699) (lf 135805995245751) (lf 1138699) (lf 1138699)) (node (lf 466993) (lf 3440987) (lf 466993) (lf 466993)) (node (lf 140200551833759) (lf 7084369473998944649260) (lf 140200551833759) (lf 140200551833759)) (lf 1810643)) (node (node (lf 113811198697607) (lf 139105067245805) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702701) (lf 864785697394393132) (lf 11879702701) (lf 11879702701)) (node (lf 8486466154191170060422) (lf 9371873826633658515502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 123709622460577)) (node (node (lf 3691241491) (lf 141304359002353) (lf 3691241491) (lf 3691241491)) (node (lf 135802505339063) (lf 8264961079325340647440) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858267791) (lf 9150666024534118629430) (lf 114912858267791) (lf 114912858267791)) (lf 68727060930605)) (node (node (lf 8117414157133615890572) (lf 3178785) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95509714830349899919687708) (lf 7600977378459460927516) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1761491) (lf 8855446071655795523656) (lf 1761491) (lf 1761491)) (lf 1990771)))) (node (node (node (node (lf 155659) (lf 13724936103172250681396) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 6641611579735509680158) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7986683991) (lf 9150666037728258162766) (lf 7986683991) (lf 7986683991))) (node (node (lf 81000834017453136196747268) (lf 113643749955258445145505848) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959808045) (lf 3260781) (lf 3959808045) (lf 3959808045)) (node (lf 106115691389089) (lf 8855364991469339918380) (lf 106115691389089) (lf 106115691389089)) (lf 16980386013)) (node (node (lf 114908697059469) (lf 8658083903) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289920815357227327506) (lf 1135012670153392192) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1044953874296258696) (lf 7527172400960118521908) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1990891)) (node (node (lf 101165808386184) (lf 9482770504547611443392) (lf 101165808386184) (lf 101165808386184)) (node (lf 1581241) (lf 8855401004873196158992) (lf 1581241) (lf 1581241)) (node (lf 62127843434513) (lf 9372080998813587701818) (lf 62127843434513) (lf 62127843434513)) (lf 139104396091565))) (node (node (node (lf 1089541) (lf 16443547829) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 3227973) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705567) (lf 7379535385880762466334) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287348809) (lf 9372081019704308629600) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7527046280383705464964) (lf 9445854497302812360888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307602444) (lf 3277173) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630403) (lf 7084387489496965791790) (lf 1630403) (lf 1630403)) (lf 15101321375)) (node (node (lf 172051) (lf 2105473) (lf 172051) (lf 172051)) (node (lf 103916265447603) (lf 1144037461594194016) (lf 103916265447603) (lf 103916265447603)) (node (lf 6241755149) (lf 8264979114614571089974) (lf 6241755149) (lf 6241755149)) (lf 974951)) (node (node (lf 12550627475) (lf 3195149) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 9297933718055750565916) (lf 138001528610995) (lf 138001528610995)) (node (lf 101553901350691461164236816) (lf 9298122889031309770816) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523669583))) (node (node (node (lf 13355786375) (lf 113039213253971785714155574) (lf 13355786375) (lf 13355786375)) (node (lf 3020201989) (lf 3244369) (lf 3020201989) (lf 3020201989)) (node (lf 140200686117047) (lf 9150593953745941037086) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843417) (lf 2015350) (lf 1843417) (lf 1843417))) (node (node (lf 96216999387275) (lf 68727732084845) (lf 96216999387275) (lf 96216999387275)) (node (lf 385039) (lf 3359103) (lf 385039) (lf 385039)) (node (lf 12027736550504451858438) (lf 7600959373956556062766) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 106390194929471084095537184)) (node (node (lf 1243022085866012676) (lf 70926889394241) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 6936804533563976614036) (lf 6862972500923845558288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (lf 16712016101)) (node (node (lf 103914654638229) (lf 3277077) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 9371783744745506291740) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506252353737) (lf 9298077857433082495048) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856721))) (node (node (node (lf 122891) (lf 9372063017957968363734) (lf 122891) (lf 122891)) (node (lf 1368229) (lf 3375457) (lf 1368229) (lf 1368229)) (node (lf 9371810785588751548574) (lf 8855274919476792344620) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1827027)) (node (node (lf 7600842263877932630150) (lf 141304224719069) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953460909) (lf 837765199141748782) (lf 12953460909) (lf 12953460909)) (node (lf 5973286983) (lf 9371909855430677545006) (lf 5973286983) (lf 5973286983)) (lf 8302034753247350751392)) (node (node (lf 5838725127) (lf 141304358969569) (lf 5838725127) (lf 5838725127)) (node (lf 135802505322663) (lf 9371783738148436525072) (lf 135802505322663) (lf 135802505322663)) (node (lf 999913480378728646) (lf 9372062982216054931510) (lf 999913480378728646) (lf 999913480378728646)) (lf 13429788193594314358860)) (node (node (lf 34636831121423) (lf 3408169) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 9371864809538799108124) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443449555) (lf 9150666034429723279432) (lf 16443449555) (lf 16443449555)) (lf 111830139851395719213236274)))) (node (node (node (node (lf 1204357) (lf 139104933028083) (lf 1204357) (lf 1204357)) (node (lf 53328528793617) (lf 3326269) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808193998979228) (lf 7527055295275178770462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 135804250415315) (lf 8855446079352376918102) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 86321394720901) (lf 136905775554777) (lf 86321394720901) (lf 86321394720901)) (node (lf 1342104577880981514) (lf 3211631) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 141300197744801) (lf 9298276000423524368428) (lf 141300197744801) (lf 141300197744801)) (lf 1810589)) (node (node (lf 114909770817679) (lf 141304358985919) (lf 114909770817679) (lf 114909770817679)) (node (lf 6863008549520194945170) (lf 963880282359513160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1486230763086635018) (lf 9150485879449511854132) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 8929278100447367282850)) (node (node (lf 118759605141640) (lf 3195139) (lf 118759605141640) (lf 118759605141640)) (node (lf 34638710399027) (lf 9371954874934276915216) (lf 34638710399027) (lf 34638710399027)) (node (lf 62128917192781) (lf 8855337980866691924032) (lf 62128917192781) (lf 62128917192781)) (lf 139104127393965))) (node (node (node (lf 172037) (lf 66528440377399) (lf 172037) (lf 172037)) (node (lf 10805813393) (lf 3162439) (lf 10805813393) (lf 10805813393)) (node (lf 69823216607263) (lf 8855301933377975222302) (lf 69823216607263) (lf 69823216607263)) (node (lf 12691900407449987498056) (lf 1146892) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 1171471) (lf 9445854496202495295672) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 3211639) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167980549) (lf 8855274920576303972398) (lf 5167980549) (lf 5167980549)) (lf 17114587343)) (node (node (lf 10403094675) (lf 70927023841345) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 5829873768000938803216) (lf 103915996995733) (lf 103915996995733)) (node (lf 130305886871693) (lf 7896071254737473241142) (lf 130305886871693) (lf 130305886871693)) (lf 16577798375)) (node (node (lf 18143888187405) (lf 3326221) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004373065261210) (lf 8264925057125391384604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 114912858316945) (lf 9298167925027583557696) (lf 114912858316945) (lf 114912858316945)) (lf 1648379043114500142))) (node (node (node (lf 891803995215036551) (lf 140204444672231) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12148056197) (lf 3277139) (lf 12148056197) (lf 12148056197)) (node (lf 105015911309487) (lf 7527055302971760164908) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930377)) (node (node (lf 96217938927759) (lf 70926889492541) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780697969049742) (lf 3178881) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113812943986823) (lf 7896125293534955274286) (lf 113812943986823) (lf 113812943986823)) (lf 123710025179345)) (node (node (lf 1220755) (lf 70926084087873) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 8855220860888101011472) (lf 1499191) (lf 1499191)) (node (lf 5302214727) (lf 8855401025763917086774) (lf 5302214727) (lf 5302214727)) (lf 16712016073)) (node (node (lf 103914386137229) (lf 3211543) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 9371810766343270563868) (lf 68723839311917) (lf 68723839311917)) (node (lf 8855446076609906966728) (lf 8855365006862502707272) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419314385))) (node (node (node (lf 10403045515) (lf 9372063017957162926262) (lf 10403045515) (lf 10403045515)) (node (lf 1908903) (lf 3490145) (lf 1908903) (lf 1908903)) (node (lf 1581121) (lf 7600923344060025405484) (lf 1581121) (lf 1581121)) (lf 1728715)) (node (node (lf 1187857) (lf 141304224522429) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 1008901984982138926) (lf 16174817457) (lf 16174817457)) (node (lf 5973286921) (lf 9150666020136072118318) (lf 5973286921) (lf 5973286921)) (lf 9445746396616225063072)) (node (node (lf 1252047977422405638) (lf 141304224751857) (lf 1252047977422405638) (lf 1252047977422405638)) (node (lf 1107989974287311014) (lf 9371810759746200797200) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999913480378695822) (lf 8855301948771138011194) (lf 999913480378695822) (lf 999913480378695822)) (lf 13429788191944442740780)) (node (node (lf 105014166282395) (lf 3195179) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 9150512887853136592924) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832836757) (lf 9150548943038434689100) (lf 14832836757) (lf 14832836757)) (lf 16443662515)))) (node (node (node (node (lf 1204359) (lf 16443662517) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 3277119) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244511) (lf 8855220868584682405918) (lf 35738356244511) (lf 35738356244511)) (node (lf 135804116164807) (lf 9372026971011221946454) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 112710479126669) (lf 141303956299961) (lf 112710479126669) (lf 112710479126669)) (node (lf 163831125229578) (lf 3309935) (lf 163831125229578) (lf 163831125229578)) (node (lf 141300197728417) (lf 7896017207143898185774) (lf 141300197728417) (lf 141300197728417)) (lf 6510338135)) (node (node (lf 114910844559501) (lf 140204578889919) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929061901273685835922) (lf 1080973872671359048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15772278987) (lf 9150593965840568942644) (lf 15772278987) (lf 15772278987)) (lf 958565)) (node (node (lf 2080595979) (lf 3260675) (lf 2080595979) (lf 2080595979)) (node (lf 3959840795) (lf 6420178592157042720796) (lf 3959840795) (lf 3959840795)) (node (lf 53331750363153) (lf 9298077853035035983936) (lf 53331750363153) (lf 53331750363153)) (lf 9298240007368015970476))) (node (node (node (lf 11074117765) (lf 66528440148023) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 3293511) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608856825886) (lf 7600959365160463040542) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12691900407449987498056) (lf 1458226) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 43433863667727) (lf 17114833147) (lf 43433863667727) (lf 43433863667727)) (node (lf 846773498580074636) (lf 3309943) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 178127595175940) (lf 7600923345159537033262) (lf 178127595175940) (lf 178127595175940)) (lf 53332690018385)) (node (node (lf 14161436819) (lf 70927023743073) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 7084261372214724771856) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306960629901) (lf 9371810780636921724982) (lf 130306960629901) (lf 130306960629901)) (lf 15503777959)) (node (node (lf 85837127663781805736280084) (lf 3260687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 8855247889082935050268) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506252353743) (lf 9298276011418640646208) (lf 132506252353743) (lf 132506252353743)) (lf 8657969261))) (node (node (node (lf 13490004101) (lf 136905775440055) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 3227993) (lf 15503581351) (lf 15503581351)) (node (lf 140200551866543) (lf 9371729710346070769708) (lf 140200551866543) (lf 140200551866543)) (lf 614427)) (node (node (lf 113810124955787) (lf 114852675792889672121417788) (lf 113810124955787) (lf 113810124955787)) (node (lf 855780697969049742) (lf 3309953) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 127008023044231) (lf 8265069182209072152622) (lf 127008023044231) (lf 127008023044231)) (lf 141302345474257)) (node (node (lf 1220741) (lf 116061638510497148122693696) (lf 1220741) (lf 1220741)) (node (lf 7986405427) (lf 8264952072126085890064) (lf 7986405427) (lf 7986405427)) (node (lf 100948774286038799349235726) (lf 8855446061760190873654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 137454793089226)) (node (node (lf 6936696433977169445004) (lf 3326231) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 8265042150715703230492) (lf 68723570810909) (lf 68723570810909)) (node (lf 8855446076609906933904) (lf 8265105225299742343240) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1085497268139327664))) (node (node (node (lf 24740152582149) (lf 66528440393817) (lf 24740152582149) (lf 24740152582149)) (node (lf 1908901) (lf 3195235) (lf 1908901) (lf 1908901)) (node (lf 70922862567457) (lf 9150449846254446313516) (lf 70922862567457) (lf 70922862567457)) (lf 1663131)) (node (node (lf 44532435656717) (lf 9445872513900345131196) (lf 44532435656717) (lf 44532435656717)) (node (lf 32439284441139) (lf 963870386754863158) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912455614601) (lf 9372080992216517935150) (lf 114912455614601) (lf 114912455614601)) (lf 194621209362532)) (node (node (lf 10256777044239291924486) (lf 141303956250849) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 8120639541) (lf 8265042144118633463824) (lf 8120639541) (lf 8120639541)) (node (lf 53331750412365) (lf 7896107285733515526202) (lf 53331750412365) (lf 53331750412365)) (lf 132507057873069)) (node (node (lf 105014032031887) (lf 3326251) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 9150593952646429409308) (lf 106115557138605) (lf 106115557138605)) (node (lf 120960776290452) (lf 9150666036628746534988) (lf 120960776290452) (lf 120960776290452)) (lf 16846315699))))) (node (node (node (node (node (lf 155653) (lf 68727597867061) (lf 155653) (lf 155653)) (node (lf 8191210140627843104910) (lf 3277107) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 9372062967922403770396) (lf 139100905971869) (lf 139100905971869)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367))) (node (node (lf 81000833945388945089052676) (lf 70926621024345) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1908921) (lf 3178861) (lf 1908921) (lf 1908921)) (node (lf 106115691421873) (lf 8855355984270085161004) (lf 106115691421873) (lf 106115691421873)) (lf 6510321693)) (node (node (lf 79724190736521) (lf 2089087) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357227335731) (lf 1008908582051905594) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1044953874766045382) (lf 8855274923874838855732) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1925351)) (node (node (lf 14564139157) (lf 9482770506747171700928) (lf 14564139157) (lf 14564139157)) (node (lf 12953526453) (lf 8265069165716397735952) (lf 12953526453) (lf 12953526453)) (node (lf 44535523123217) (lf 9298167921729048674362) (lf 44535523123217) (lf 44535523123217)) (lf 132507057823949))) (node (node (node (lf 1335443) (lf 16712114357) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209168) (lf 3547567) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823350956063) (lf 9150395795362336374814) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108007568621101254) (lf 9372026976508780085344) (lf 1108007568621101254) (lf 1108007568621101254))) (node (node (lf 112711552966797) (lf 141303956283577) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315365933) (lf 3178869) (lf 7315365933) (lf 7315365933)) (node (lf 9445602264933595480224) (lf 9150404811357684154414) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15101321431)) (node (node (lf 7674638256168252850312) (lf 1153061709118423230) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 1080987066810892384) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315529805) (lf 9372062981116543303732) (lf 7315529805) (lf 7315529805)) (lf 16443547813)) (node (node (lf 10671579283) (lf 3350935) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648923) (lf 7084324429206577840156) (lf 103916399648923) (lf 103916399648923)) (node (lf 101553901283135817486237712) (lf 9150512907644345892928) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523751503))) (node (node (node (lf 4764852231) (lf 113039213253971786519593014) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 3359055) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 8855364983772758523934) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777879) (lf 1769560) (lf 1777879) (lf 1777879))) (node (node (lf 81605370723245044590043142) (lf 17114816699) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 401455) (lf 3219847) (lf 401455) (lf 401455)) (node (lf 12027736550504854519879) (lf 9298023799943902789678) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 70925010214945)) (node (node (lf 10182836931262867980292) (lf 70926889590849) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 7084324422609508073488) (lf 134702859460773) (lf 134702859460773)) (node (lf 1062970472097464460) (lf 7896125297933001785398) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175145191)) (node (node (lf 103914386186389) (lf 3178773) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 9150404801462079504412) (lf 33539064504349) (lf 33539064504349)) (node (lf 114912724066449) (lf 8265060189303468556360) (lf 114912724066449) (lf 114912724066449)) (lf 70926084186193))) (node (node (node (lf 1006739467) (lf 140204310323415) (lf 1006739467) (lf 1006739467)) (node (lf 466953) (lf 3473755) (lf 466953) (lf 466953)) (node (lf 140200551768223) (lf 7896026213243641315372) (lf 140200551768223) (lf 140200551768223)) (lf 1810635)) (node (node (lf 113811198828687) (lf 139105067245757) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460911) (lf 878307491996762156) (lf 12953460911) (lf 12953460911)) (node (lf 8486466157489704943750) (lf 8265105211006091182126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141302345441441)) (node (node (lf 5838725139) (lf 141304359002337) (lf 5838725139) (lf 5838725139)) (node (lf 105015642841255) (lf 8855256889685120040976) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609573945487) (lf 9298239977124063477814) (lf 122609573945487) (lf 122609573945487)) (lf 62129722466349)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 8855355975473992138780) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1990867) (lf 9150593976835685220424) (lf 1990867) (lf 1990867)) (lf 7986913395)))) (node (node (node (node (lf 1161938600137375748) (lf 13724918087124272316468) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 35736342749213) (lf 3178813) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697948) (lf 6862972508620426952734) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 5839151175) (lf 9298239990318203011150) (lf 5839151175) (lf 5839151175))) (node (node (lf 81000834017453136398098436) (lf 113643749955257345633878072) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3154485259) (lf 3309933) (lf 3154485259) (lf 3154485259)) (node (lf 141300197744825) (lf 8855446056262632734764) (lf 141300197744825) (lf 141300197744825)) (lf 15101304989)) (node (node (lf 88520417992841) (lf 8523800639) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 1135014321366990912) (lf 102816619602099) (lf 102816619602099)) (node (lf 8560262142083443769480) (lf 7600959377255090946100) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1925315)) (node (node (lf 118757994430600) (lf 9482761497348356702400) (lf 118757994430600) (lf 118757994430600)) (node (lf 16711688377) (lf 8855446040869469945872) (lf 16711688377) (lf 16711688377)) (node (lf 53331750395977) (lf 7600959383852160712768) (lf 53331750395977) (lf 53331750395977)) (lf 132507057627309))) (node (node (node (lf 73733) (lf 9298276040563618513076) (lf 73733) (lf 73733)) (node (lf 10805829777) (lf 3260741) (lf 10805829777) (lf 10805829777)) (node (lf 34638307647519) (lf 7379562407478526738462) (lf 34638307647519) (lf 34638307647519)) (node (lf 66526963769431) (lf 9298276037806919712880) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 7527046286980976582794) (lf 9445854497302812229816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511117) (lf 3309941) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663171) (lf 7379535394676855488558) (lf 1663171) (lf 1663171)) (lf 14967038159)) (node (node (lf 3422724115) (lf 70927023841401) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 1117024659922944112) (lf 101716973740181) (lf 101716973740181)) (node (lf 7315496973) (lf 8855274924974350483510) (lf 7315496973) (lf 7315496973)) (lf 843847)) (node (node (lf 12550627467) (lf 3244301) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221082) (lf 6862972507520915324956) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 114912858317001) (lf 9371909865326282195008) (lf 114912858317001) (lf 114912858317001)) (lf 8523472943))) (node (node (node (lf 11208351879) (lf 113039213249465437307715638) (lf 11208351879) (lf 11208351879)) (node (lf 3557072901) (lf 3260753) (lf 3557072901) (lf 3557072901)) (node (lf 106115691307167) (lf 9372026940224896368670) (lf 106115691307167) (lf 106115691307167)) (node (lf 16711885001) (lf 2097280) (lf 16711885001) (lf 16711885001))) (node (node (lf 113809185431691) (lf 68727732019261) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228243471) (lf 3383707) (lf 4228243471) (lf 4228243471)) (node (lf 12027736550504854511622) (lf 7896107279136445759534) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 106390194929471084095471648)) (node (node (lf 10182836931262867980292) (lf 70926621089889) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759972) (lf 7084333429808762830864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523106831) (lf 9371864823832450269238) (lf 44535523106831) (lf 44535523106831)) (lf 15638241481)) (node (node (lf 103914654638221) (lf 3293461) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 8265006121918684200988) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709085524113) (lf 9371864833728054919240) (lf 123709085524113) (lf 123709085524113)) (lf 141303419347153))) (node (node (node (lf 9597722763) (lf 9372063017957968363702) (lf 9597722763) (lf 9597722763)) (node (lf 1450151) (lf 3408225) (lf 1450151) (lf 1450151)) (node (lf 9371810785588751483038) (lf 9371783753541599313964) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1827019)) (node (node (lf 7600842271574581174410) (lf 141304224719037) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879686289) (lf 878307492130979886) (lf 11879686289) (lf 11879686289)) (node (lf 48933703852103) (lf 8855446057362144362542) (lf 48933703852103) (lf 48933703852103)) (lf 9445746397716005191840)) (node (node (lf 5838921759) (lf 141304358969537) (lf 5838921759) (lf 5838921759)) (node (lf 855785096552530086) (lf 8265006115321614434320) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8191291231262545068174) (lf 9372080996614564446262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13429788193594314358828)) (node (node (lf 4228112399) (lf 3424553) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187757) (lf 7896134290838605381660) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564352149) (lf 9372026963314640552008) (lf 14564352149) (lf 14564352149)) (lf 16577896691)))) (node (node (node (node (lf 1335429) (lf 16712114419) (lf 1335429) (lf 1335429)) (node (lf 35736342732817) (lf 3162431) (lf 35736342732817) (lf 35736342732817)) (node (lf 1564735) (lf 7600842271570151194654) (lf 1564735) (lf 1564735)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 95117487743109) (lf 136905775554745) (lf 95117487743109) (lf 95117487743109)) (node (lf 163831125229612) (lf 3244399) (lf 163831125229612) (lf 163831125229612)) (node (lf 141300197728441) (lf 9372062976718496792620) (lf 141300197728441) (lf 141300197728441)) (lf 16980353229)) (node (node (lf 114910844559503) (lf 141304358953183) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273753084066) (lf 963880284506996808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13893214411) (lf 8855355988668131672116) (lf 13893214411) (lf 13893214411)) (lf 1876069)) (node (node (lf 972878685320413320) (lf 3219847) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4228358203) (lf 9298239956233342550032) (lf 4228358203) (lf 4228358203)) (node (lf 53331750395921) (lf 9298059838636526469184) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007368016167116))) (node (node (node (lf 9463472261) (lf 69827109511271) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 3211591) (lf 15100813469) (lf 15100813469)) (node (lf 96111964126363120197550110) (lf 9150449838557864919070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1549291054346977352) (lf 1163278) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 25840603766799) (lf 8523849851) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 3228023) (lf 130304812884133) (lf 130304812884133)) (node (lf 178127595208776) (lf 9297996778346138517550) (lf 178127595208776) (lf 178127595208776)) (lf 14966972575)) (node (node (lf 12013707411) (lf 70927023808625) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460787) (lf 7379400270195359711248) (lf 134702859460787) (lf 134702859460787)) (node (lf 130306960662733) (lf 8265006136212335362102) (lf 130306960662733) (lf 130306960662733)) (lf 15638257863)) (node (node (lf 33537319477269) (lf 3162383) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 8855220867485170778140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709085573321) (lf 9371954901322555981888) (lf 123709085573321) (lf 123709085573321)) (lf 1648386740366983214))) (node (node (node (lf 1122313) (lf 140204444672215) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 3359063) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 7600842279266732589100) (lf 105015911309471) (lf 105015911309471)) (lf 16711950553)) (node (node (lf 113810124972175) (lf 68727329366109) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465417232550) (lf 3211649) (lf 104465417232550) (lf 104465417232550)) (node (lf 118210990497927) (lf 8855355985369596788782) (lf 118210990497927) (lf 118210990497927)) (lf 141302345490641)) (node (node (lf 12147925139) (lf 116061638510497148659695712) (lf 12147925139) (lf 12147925139)) (node (lf 4228309043) (lf 9150368766067990708240) (lf 4228309043) (lf 4228309043)) (node (lf 6375989319) (lf 9150548930943806783542) (lf 6375989319) (lf 6375989319)) (lf 9150666052579048063176)) (node (node (lf 121506572181645) (lf 3227927) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 7527172387765978988572) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265082710607389065360) (lf 9150512912042392404040) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419117745))) (node (node (node (lf 13624270987) (lf 9372058511608756486326) (lf 13624270987) (lf 13624270987)) (node (lf 1450149) (lf 3514795) (lf 1450149) (lf 1450149)) (node (lf 35738356260897) (lf 7896071249239915102252) (lf 35738356260897) (lf 35738356260897)) (lf 2056403)) (node (node (lf 18143082831885) (lf 139104664527069) (lf 18143082831885) (lf 18143082831885)) (node (lf 16174686353) (lf 1144009973803499566) (lf 16174686353) (lf 16174686353)) (node (lf 99135754527527676485877768) (lf 9298239972726016966702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 843877)) (node (node (lf 1252047979033116690) (lf 141304224751841) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 3825655861) (lf 7527172381168909221904) (lf 3825655861) (lf 3825655861)) (node (lf 999912930287337614) (lf 9298023806540972556346) (lf 999912930287337614) (lf 999912930287337614)) (lf 110016824881924623227781164)) (node (node (lf 105014166282383) (lf 3244331) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 9298086840443081441308) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443449493) (lf 8855446073854818779212) (lf 16443449493) (lf 16443449493)) (lf 16846348531)))) (node (node (node (node (lf 1335431) (lf 139104933028069) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 3326271) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 9150368773764572102686) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804653068487) (lf 9298276023513268551766) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552868493) (lf 136905775456473) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 3342703) (lf 1417261) (lf 1417261)) (node (lf 141300197630113) (lf 9371756733043346669614) (lf 141300197630113) (lf 141300197630113)) (lf 6510338127)) (node (node (lf 114909770817673) (lf 140204310257855) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 13893197963) (lf 9298167918430513791028) (lf 13893197963) (lf 13893197963)) (lf 15906709733)) (node (node (lf 3959676955) (lf 3285391) (lf 3959676955) (lf 3959676955)) (node (lf 8254873651) (lf 7084261378811794538524) (lf 8254873651) (lf 8254873651)) (node (lf 62127843385361) (lf 9371864829330008408128) (lf 62127843385361) (lf 62127843385361)) (lf 9298226494919463764140))) (node (node (node (lf 11074183301) (lf 69826975260759) (lf 11074183301) (lf 11074183301)) (node (lf 12953329809) (lf 3342663) (lf 12953329809) (lf 12953329809)) (node (lf 96114251527134608588390430) (lf 8265042151815214858270) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1549304248956297288) (lf 1540156) (lf 1549304248956297288) (lf 1549304248956297288))) (node (node (lf 81604190059559036492267526) (lf 16980599019) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062952877965025444) (lf 3342711) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 178127595208708) (lf 7896071250339426730030) (lf 178127595208708) (lf 178127595208708)) (lf 53332555800657)) (node (node (lf 945853788618653843) (lf 70927023743041) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 103916265447573) (lf 7526983229984559317008) (lf 103916265447573) (lf 103916265447573)) (node (lf 1062970472298815690) (lf 7600959378354602573878) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1108013067185733798)) (node (node (lf 85837127663781805736230924) (lf 3293455) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 9150395794262824747036) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709085573265) (lf 9372062987713613070400) (lf 123709085573265) (lf 123709085573265)) (lf 7584194641))) (node (node (node (lf 1187977) (lf 136905775308983) (lf 1187977) (lf 1187977)) (node (lf 12282290311) (lf 3277145) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866527) (lf 6715425585324827770924) (lf 140200551866527) (lf 140200551866527)) (lf 1007643)) (node (node (lf 113811198697611) (lf 141304224768245) (lf 113811198697611) (lf 113811198697611)) (node (lf 104465350049934) (lf 819744752043212816) (lf 104465350049934) (lf 104465350049934)) (node (lf 8486466157489772093634) (lf 8855364992568851546158) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 123709890896033)) (node (node (lf 1482901) (lf 116061638510494949099438144) (lf 1482901) (lf 1482901)) (node (lf 7986470967) (lf 7084369458605781860368) (lf 7986470967) (lf 7986470967)) (node (lf 114912858300615) (lf 9150593966940080570422) (lf 114912858300615) (lf 114912858300615)) (lf 1941613)) (node (node (lf 8117288054694580748428) (lf 3391773) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 8855337961075482624028) (lf 68723570745373) (lf 68723570745373)) (node (lf 8855446076609772716176) (lf 8855401035659521736776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1153054011597390000))) (node (node (node (lf 24740957921293) (lf 70926621139033) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515697) (lf 3228003) (lf 1515697) (lf 1515697)) (node (lf 96716463925156082222497824) (lf 9298023798844391161900) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2056347)) (node (node (lf 82209907356971112272592904) (lf 9445872513900345000124) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 63225610018867) (lf 1008906383028650038) (lf 63225610018867) (lf 63225610018867)) (node (lf 128107668906183) (lf 7896026217641687826484) (lf 128107668906183) (lf 128107668906183)) (lf 1892581)) (node (node (lf 10805747849) (lf 141303956250817) (lf 10805747849) (lf 10805747849)) (node (lf 12416639157) (lf 8855337954478412857360) (lf 12416639157) (lf 12416639157)) (node (lf 62127843434573) (lf 8855355991966666555450) (lf 62127843434573) (lf 62127843434573)) (lf 139104127639757)) (node (node (lf 122608365592719) (lf 3440941) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 9371954881531346681884) (lf 106115557138589) (lf 106115557138589)) (node (lf 1098999269854691476) (lf 9298239989218691383372) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16309182643))))) (node (node (node (node (node (lf 90119) (lf 13724936103172250681444) (lf 90119) (lf 90119)) (node (lf 999903581619609742) (lf 3309875) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139100905906333) (lf 7084324430306089467934) (lf 139100905906333) (lf 139100905906333)) (node (lf 65426915254343) (lf 8855446074954330406990) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 81000834017446539126980612) (lf 113643749955258445950943320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1908873) (lf 3195245) (lf 1908873) (lf 1908873)) (node (lf 106115691421857) (lf 9150503889449974857772) (lf 106115691421857) (lf 106115691421857)) (lf 1843421)) (node (node (lf 88520417992845) (lf 8658083959) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289920813158069854226) (lf 1080966176089964602) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 972891882211819656) (lf 9150422829054728552500) (lf 972891882211819656) (lf 972891882211819656)) (lf 1990887)) (node (node (lf 14563942537) (lf 9482770506747171569856) (lf 14563942537) (lf 14563942537)) (node (lf 1515701) (lf 8855364976076177129488) (lf 1515701) (lf 1515701)) (node (lf 62128917192783) (lf 9150666026733141884986) (lf 62128917192783) (lf 62128917192783)) (lf 132507057823917))) (node (node (node (lf 1597587) (lf 16980549861) (lf 1597587) (lf 1597587)) (node (lf 10805829789) (lf 3178821) (lf 10805829789) (lf 10805829789)) (node (lf 34638576148511) (lf 7527091324072197799966) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108007568553951430) (lf 9298276029010826690656) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 6346382602072256233604) (lf 141303956185305) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7315234829) (lf 3195253) (lf 7315234829) (lf 7315234829)) (node (lf 9445602264933327044768) (lf 9297978763947629002798) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15101321423)) (node (node (lf 7674638256168252833928) (lf 1153061708849987774) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325524299797) (lf 1117015863829921888) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436448781) (lf 7379535399074901999670) (lf 5436448781) (lf 5436448781)) (lf 1099008067021611172)) (node (node (lf 10671579275) (lf 3416479) (lf 10671579275) (lf 10671579275)) (node (lf 138001394393267) (lf 7379472334386467536924) (lf 138001394393267) (lf 138001394393267)) (node (lf 101553901350691461298487312) (lf 9298086860234290741312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523751471))) (node (node (node (lf 581639) (lf 113039213253971786519461942) (lf 581639) (lf 581639)) (node (lf 1368227) (lf 3178833) (lf 1368227) (lf 1368227)) (node (lf 106115691372719) (lf 9371909846634584522782) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272265) (lf 1933420) (lf 15101272265) (lf 15101272265))) (node (node (lf 81605370723245044522893318) (lf 9372081034555501134010) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228243471) (lf 3391869) (lf 4228243471) (lf 4228243471)) (node (lf 12027664488512367419398) (lf 9371810776238875213870) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 106390194929471084095537232)) (node (node (lf 1243008891726479364) (lf 70926889525345) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 134702859460757) (lf 7527046280379342618640) (lf 134702859460757) (lf 134702859460757)) (node (lf 1062970472298815628) (lf 8265060179407863906358) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 15638257865)) (node (node (lf 103914386186381) (lf 3195157) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 8855274910680699322396) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506252353741) (lf 8855355999663247949896) (lf 132506252353741) (lf 132506252353741)) (lf 111225898279994892218925104))) (node (node (node (lf 1812045835) (lf 140204310323383) (lf 1812045835) (lf 1812045835)) (node (lf 860169) (lf 3490139) (lf 860169) (lf 860169)) (node (lf 7084410014100092207262) (lf 8855256905078282829868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2056413)) (node (node (lf 6420178585566483398790) (lf 139105067180221) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 1008900885470511148) (lf 11879702673) (lf 11879702673)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (lf 141302345375905)) (node (node (lf 5838921747) (lf 141304359002305) (lf 5838921747) (lf 5838921747)) (node (lf 135802505322675) (lf 9150404794865009737744) (lf 135802505322675) (lf 135802505322675)) (node (lf 113813078204559) (lf 9372026953419035902006) (lf 113813078204559) (lf 113813078204559)) (lf 68726792429645)) (node (node (lf 2214846479) (lf 3244321) (lf 2214846479) (lf 2214846479)) (node (lf 95509714816837451367415836) (lf 9150503880653881835548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1728659) (lf 9298167929425630068808) (lf 1728659) (lf 1728659)) (lf 7852679219)))) (node (node (node (node (lf 1106053) (lf 13724936101522781798452) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 3195197) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401632412) (lf 7084333437505344225310) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7986667591) (lf 9372026966613175435342) (lf 7986667591) (lf 7986667591))) (node (node (lf 112709673787531) (lf 141303956300021) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959791627) (lf 3342701) (lf 3959791627) (lf 3959791627)) (node (lf 106115691323553) (lf 9371954890327439704108) (lf 106115691323553) (lf 106115691323553)) (lf 1810637)) (node (node (lf 114908697059465) (lf 115457138711704186634616894) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617462112403) (lf 927851485340483656) (lf 100617462112403) (lf 100617462112403)) (node (lf 1044953874766045320) (lf 7896107282434980642868) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1925283)) (node (node (lf 118759605141652) (lf 3162371) (lf 118759605141652) (lf 118759605141652)) (node (lf 2039993) (lf 9150593946049359642640) (lf 2039993) (lf 2039993)) (node (lf 62127843418185) (lf 7896107289032050409536) (lf 62127843418185) (lf 62127843418185)) (lf 139104127590605))) (node (node (node (lf 1409392645) (lf 2023543) (lf 1409392645) (lf 1409392645)) (node (lf 12953329823) (lf 3293509) (lf 12953329823) (lf 12953329823)) (node (lf 69823216672815) (lf 7600923336363444011038) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882121) (lf 9372063014101892137072) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 7527046286980775231620) (lf 9187586568371679461560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812916909) (lf 3342709) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 7896044228741662457902) (lf 1728707) (lf 1728707)) (lf 17114587351)) (node (node (lf 221203) (lf 70927023841393) (lf 221203) (lf 221203)) (node (lf 134702591025331) (lf 1144046257687216240) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306155323595) (lf 9371783759039157452854) (lf 130306155323595) (lf 130306155323595)) (lf 843815)) (node (node (lf 6862900449933387776138) (lf 3260685) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 7084333436405832597532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709085573325) (lf 8855446067257749012544) (lf 123709085573325) (lf 123709085573325)) (lf 1648386740367179854))) (node (node (node (lf 13355835527) (lf 140204444672243) (lf 13355835527) (lf 13355835527)) (node (lf 12148121765) (lf 3293521) (lf 12148121765) (lf 12148121765)) (node (lf 140200686117039) (lf 6862972516317008347180) (lf 140200686117039) (lf 140200686117039)) (lf 1777865)) (node (node (lf 87420906365063) (lf 70926889558125) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155279) (lf 3408255) (lf 105015240155279) (lf 105015240155279)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (lf 106390194929471083827036192)) (node (node (lf 1243022086335799300) (lf 70926621089857) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9002839869819446395028) (lf 7600842263873569800208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376005711) (lf 8855364996966898057270) (lf 6376005711) (lf 6376005711)) (lf 16712081641)) (node (node (lf 121506840682637) (lf 3326229) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 8855301932278463594524) (lf 35738221977629) (lf 35738221977629)) (node (lf 132505178546321) (lf 7896134315027861192776) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347121))) (node (node (node (lf 10403029131) (lf 9372063017957968232630) (lf 10403029131) (lf 10403029131)) (node (lf 1515687) (lf 3440993) (lf 1515687) (lf 1515687)) (node (lf 9371810785588483047582) (lf 7379562415175108132908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2056415)) (node (node (lf 7600842271574581174406) (lf 141304224653533) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686381) (lf 900815593925050414) (lf 16174686381) (lf 16174686381)) (node (lf 5973352521) (lf 9150593962542034059310) (lf 5973352521) (lf 5973352521)) (lf 9445746397716005126304)) (node (node (lf 5838921735) (lf 141304358904033) (lf 5838921735) (lf 5838921735)) (node (lf 1107989974287311026) (lf 8855301925681393827856) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 936862535504150670) (lf 7379562422871689527354) (lf 936862535504150670) (lf 936862535504150670)) (lf 13429734148748914294828)) (node (node (lf 86441664369572614550798350) (lf 3457321) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115557187741) (lf 8265069172313467502620) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443400341) (lf 8855365009061525962828) (lf 16443400341) (lf 16443400341)) (lf 16846332147)))) (node (node (node (node (lf 1597573) (lf 16980549875) (lf 1597573) (lf 1597573)) (node (lf 53328528777233) (lf 3211583) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 7895990176750040891422) (lf 35738356244535) (lf 35738356244535)) (node (lf 135804653084887) (lf 9298167937122211463254) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 112709673787525) (lf 141303956300009) (lf 112709673787525) (lf 112709673787525)) (node (lf 163830319906826) (lf 3260783) (lf 163830319906826) (lf 163830319906826)) (node (lf 106115557105825) (lf 7084360467899201519662) (lf 106115557105825) (lf 106115557105825)) (lf 14832738461)) (node (node (lf 97317584773261) (lf 141304358953151) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929043885775664726162) (lf 1008916278633300040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15772262603) (lf 9150503893848021368884) (lf 15772262603) (lf 15772262603)) (lf 7852630117)) (node (node (lf 2080612379) (lf 3227907) (lf 2080612379) (lf 2080612379)) (node (lf 4094124083) (lf 9372026932528314974224) (lf 4094124083) (lf 4094124083)) (node (lf 62127843418129) (lf 9371846814931498893376) (lf 62127843418129) (lf 62127843418129)) (lf 9298240007368016167084))) (node (node (node (lf 10000343173) (lf 69827109511255) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 3227975) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608856891438) (lf 9298023791147809767454) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1549304248956297302) (lf 1212436) (lf 1549304248956297302) (lf 1549304248956297302))) (node (node (lf 43432789811215) (lf 8523833459) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 3252619) (lf 130303739076749) (lf 130303739076749)) (node (lf 178125984563204) (lf 9371783754641110941742) (lf 178125984563204) (lf 178125984563204)) (lf 17114587295)) (node (node (lf 14161191059) (lf 70927023808609) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 6420178585559972954128) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510062301325) (lf 8855301946572114755638) (lf 121510062301325) (lf 121510062301325)) (lf 16577781959)) (node (node (lf 33537319477261) (lf 3211535) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126004372998078618) (lf 9297942725255005323292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132505178595529) (lf 9298239982621621616704) (lf 132505178595529) (lf 132505178595529)) (lf 1648386739695894574))) (node (node (node (lf 4899086345) (lf 140204444672183) (lf 4899086345) (lf 4899086345)) (node (lf 12282355879) (lf 3178841) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866551) (lf 7895990184446622285868) (lf 140200551866551) (lf 140200551866551)) (lf 778333)) (node (node (lf 113811198713999) (lf 68727329366077) (lf 113811198713999) (lf 113811198713999)) (node (lf 96768768655502) (lf 3244417) (lf 96768768655502) (lf 96768768655502)) (node (lf 118211393151111) (lf 9298077843139431333934) (lf 118211393151111) (lf 118211393151111)) (lf 123710025113761)) (node (node (lf 10537312389) (lf 116061638510497148659695680) (lf 10537312389) (lf 10537312389)) (node (lf 65425170161715) (lf 9371729694952907980816) (lf 65425170161715) (lf 65425170161715)) (node (lf 5302181903) (lf 9298122883533751631926) (lf 5302181903) (lf 5302181903)) (lf 16846266603)) (node (node (lf 121508719730837) (lf 3277079) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 7600959364060951412764) (lf 33538661785629) (lf 33538661785629)) (node (lf 8855378520966094717072) (lf 9298086864632337252424) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153054011597586640))) (node (node (node (lf 1155085) (lf 2039929) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 3539297) (lf 1515685) (lf 1515685)) (node (lf 70922862583869) (lf 8265006130714777223212) (lf 70922862583869) (lf 70922862583869)) (lf 1728667)) (node (node (lf 44531361898509) (lf 139104664527037) (lf 44531361898509) (lf 44531361898509)) (node (lf 8855301943827497320592) (lf 1008905283517022260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311039013063) (lf 9372026949020989390894) (lf 119311039013063) (lf 119311039013063)) (lf 942181)) (node (node (lf 1252047979033018374) (lf 141304224751809) (lf 1252047979033018374) (lf 1252047979033018374)) (node (lf 8120639543) (lf 7600959357463881646096) (lf 8120639543) (lf 8120639543)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (lf 139104396091627)) (node (node (lf 122606352326799) (lf 3260715) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399599773) (lf 9298122869240100470812) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443482261) (lf 9150593979034708475980) (lf 16443482261) (lf 16443482261)) (lf 16577880275)))) (node (node (node (node (lf 1597575) (lf 16980582645) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652048) (lf 3350935) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356211743) (lf 9297942726354516951070) (lf 35738356211743) (lf 35738356211743)) (node (lf 999917878962176198) (lf 9372062999808240975958) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 95118293049477) (lf 136905775325369) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702989) (lf 3457393) (lf 3288702989) (lf 3288702989)) (node (lf 7121298999747529801888) (lf 7896026214343152943150) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523620447)) (node (node (lf 114910844690577) (lf 1153061709118619870) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325255864371) (lf 1144024267454660680) (lf 64325255864371) (lf 64325255864371)) (node (lf 8634004080183119200394) (lf 9150666023434607001652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443580645)) (node (node (lf 10671595675) (lf 3293443) (lf 10671595675) (lf 10671595675)) (node (lf 105016045559987) (lf 8855148809891132719132) (lf 105016045559987) (lf 105016045559987)) (node (lf 62128917192721) (lf 7896134310629814681664) (lf 62128917192721) (lf 62128917192721)) (lf 9298240007367613317292))) (node (node (node (lf 738671712145571973) (lf 69826975260727) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15100813457) (lf 3375433) (lf 15100813457) (lf 15100813457)) (node (lf 96114251522628260181950494) (lf 8855337962174994251806) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272279) (lf 1556542) (lf 15101272279) (lf 15101272279))) (node (node (lf 81605370651179753903570950) (lf 16980598971) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1062946280693858444) (lf 3424633) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (lf 70925010280529)) (node (node (lf 1220629) (lf 70927023611969) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 8264852992934283558928) (lf 134702859493557) (lf 134702859493557)) (node (lf 990906280989769868) (lf 7896107283534492270646) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121098345)) (node (node (lf 88521223397517) (lf 3326223) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026781) (lf 7896026204447548293148) (lf 35738222026781) (lf 35738222026781)) (node (lf 132505178595473) (lf 9372081002112122585152) (lf 132505178595473) (lf 132505178595473)) (lf 8657969257))) (node (node (node (lf 13490069641) (lf 140204310421719) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 3293529) (lf 15503646887) (lf 15503646887)) (node (lf 105015642808479) (lf 6862999537914772619308) (lf 105015642808479) (lf 105015642808479)) (lf 104576584825608356753915930)) (node (node (lf 96217938911367) (lf 141304224768237) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719377) (lf 1080953530431176720) (lf 3288719377) (lf 3288719377)) (node (lf 7896134315035445444742) (lf 9150512897748741242926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 141302345474209)) (node (node (lf 12147990677) (lf 116061638501487749844697152) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091763) (lf 7527091316375616405520) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858300559) (lf 9298167919530025418806) (lf 114912858300559) (lf 114912858300559)) (lf 62129722662989)) (node (node (lf 8117414157133615939732) (lf 3359007) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95507501207548606221221916) (lf 9150485866255372320796) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7718232147) (lf 9298122893429356281928) (lf 7718232147) (lf 7718232147)) (lf 1153054011328954544))) (node (node (node (lf 42333143965709) (lf 70926621122649) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450121) (lf 3260771) (lf 1450121) (lf 1450121)) (node (lf 96718788228421268288241696) (lf 9371810775139363586092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9224371956932425629850)) (node (node (lf 82209907429028706310520840) (lf 9445872513899808129212) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 63225878454323) (lf 1080963977066709046) (lf 63225878454323) (lf 63225878454323)) (node (lf 119310502125705) (lf 8264961099116549947444) (lf 119310502125705) (lf 119310502125705)) (lf 1925349)) (node (node (lf 12416458901) (lf 141303956119745) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 8855355968876922372112) (lf 12953526455) (lf 12953526455)) (node (lf 44535523155985) (lf 9371864826031473524794) (lf 44535523155985) (lf 44535523155985)) (lf 139104127639725)) (node (node (lf 855771900802187406) (lf 3162419) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139101174472885) (lf 9150666010240467468316) (lf 139101174472885) (lf 139101174472885)) (node (lf 134154915823764) (lf 9372026965513663807564) (lf 134154915823764) (lf 134154915823764)) (lf 2007157))))))
set_option maxRecDepth 524288 in
private def p529136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d43fc831710da0c7419988771e9140a671d9027849204d43fc8333062d409618e83910611408e3f6888f10d9408646b901f8646203a7c1c1f307423e0a80ec99114f23e9a80dc4ab000a000480d81771c6a181402784e2a0370014000901983ce05c280bc8d71021405609a824906660c641d283a70cfd404e1b38f2907520eac33f5011895601b4807c04f1d5d40360f68ffca0171c5c002876b0ede232446b829d1c7a126c209840f063a0ccc1c88e3b06063d1c804ca05153229fa803c991200b27440bb5003800a05da800ca791e8d3ffe0f681709e933d244084ffd858e031a7fdca7b1e8d3fe6002800103ce03e40b885ab148e3fde56189d09feb041c71a4ff38d121ba27f8c905122e38fc2a58e689fdf234c7f6c2a50ee53fae361863a9fd31c6c25a4fe78fca21ec4214fe58e2e2a143b94fe38fca3bf479ccf3915653b8677089d09dfb1f9477e4fe1800a3f7e00081769fbb1cb42a587c11dbd396e3de87ae80f703cc015829d00f638cc0368e5a9fb70e441ca83991c7a38ec0e5833308213b26001829681df001476440ed81da006407749b194d226c27ecc2a71fa13f5e00280011fab07a40b94fd385460a5a7e8c003052e3f3e3b78fcd93e22b0c5424f5d9eba02fa7e5c6bf1f931f142d04fc78e5a1ef43d94fc59f8a391a52fc9a114bd3f163ab87129f87064c1b1838f10d93f060bb884d1f7f27645348aba9f7b0b2471f4fbb86aa3a327dcc9891c993ede4c58e4c9e9f3d3c51b4f199e3238fa7dac06d020e07240544fb39d8a29ea7d8cedd09913ebe5618a329f5b256c7d5c9e914d22b6a7d4ca9914993e9e38b86fa9f4b3b742d14fa3826e04cc33f4eaf84923aba7d0c9d5156e28627cfced313ad224e4498e449f3b27cc56289d29f372b0c4da4f99859603027cbc6391f2b28cc7c9cac314ad3e4651d86fb13422a027c7c6fb14f23e364c88aa5100d3e2e36086349f1338f47c3c3331c753e1639684c89f0701bc0e181ae9ecf3d9c14d4f8190ee18e27bfc5bf02493df63a885b70a193dee4dc8f79956e28da7bbc8431eeb3d443db4f7381823dc63da89bd937a29a454d4f6f83ca05ca7b6c8c910153dae3fc8e3a9ed31dbc3b5829d1192104a7b3c3971c793d961cb8f029e53092409a8f289ec7000c14d4f6187220a6a7afc36710e93d764dc8f5b956e27527acc6c10c793d5e55e81771eab26944ed4f5390ea392a781c0051e05122e552880e88df0d8c245846e9ea32ad47a7cab715293d365038f2d02ed3c0e3f38f029e97056471b4f4991ae38f27a3c7171ccd3d1671d8f43826a0ccc1cf83189e8314843b54f3f8b7e390a79ec61b0c3a19fa789c0031e253cee3f28f398e2e3cde4ca8a7b0df53cd643f88069e6700143f4830a9e63274c797cac514010c4e09a824906660e7c1894f2d93422762795c15f1c6d3ca63fc831a9e4f0a64792c9a91e472b0c4f84f218596314278ecf1d13f13c7e1cb8ed89e3b030478dc9a113793c6637a8905122e1ebc3e08e4c9e2f0b2c3d94f1582620c840a54f13853a0a62788c77d0e253c3e1638f0c9ce304ac738442d8dea10b421887b69e1b01ac0634f0b87260c12784c12b0c1205da783c01d00360d4c1ae83170ff2392a782c35d02f53c0e19183089e0327cc77fcac5136d3bf643d88489df713b42a684c89df30a7414b4ef78d7e21f43194ef59d8e0a5a779cac513e53bc63fc83169ddf0e8c473840e9ddb1bdc0a7c397061105260a7800502913bae2498e389dd326444e281468ae72264725456f8ade19b42b94ee790f22122772c9a513453b8e35486ee9dc32b0c4d44edf8992168476ecedd1465048e17a81229dbb2b0c5234e0b9c163b74704894f1b413b764a689531b49382e7058e0712a2368a76dc3131c753b6615182989daf04ac0a64ed595723b4e54c8a389da311bc71f4ecf859638d2766c6e51c712e165c2859d0b3e37425c2cb850b322dda765c9890ca626120c0c1811c6d3af60988ebc9d930d541854ec793e63b165628a349d8703dc0604ec1865e0ce41444ebf853a0ae414c80691c653af61aa8ebb87320c2a75cc4e70a9218142608e410956013c26f4eb780623a042968eb59462022c4d9c9a513653ace018812b1d6306cc0a34eaf826a00a2756c7cd1c8d3aae3fc87129d53242c23b843c9d4f14e43e685d89d4b139c39b84ab00623a047238ea11c923a8e38d8e5e9d431fb439087129d3f00cc0a34e9d944e12d274dc02b09753a6637a84ba9d2f00cc25d4e958f721ec2749c007001605ea748c4ab0c0a182c26f84f71c893a3e19081449d1b10fc50c8e8b933227540bac175001205e2423c8470df2212a744c8c9100e202c38b83271d0f391c4788e3c9d0b1cc42a68e83808a1322740c0310a5a1c6425c4e7f8dea1dca73ec6f70ee539ee1a9835b1c7609243f98e79867604d418b4e778e3639d629384b49ce70b241ca82a3052939c630481729cdf1ef47274e6d82161762735c31d06460c9c71d8e370ff204d43898867062d39a616487b69ccf1f9c37d4e6589ce12d2731c04100021cdc2558e5f09c2158c730c0431c69397e27384ba9cbb013c2b180ea9cb707240534e5988ea07ac21d4e57854a0236164839505290226044800301193956079810b023238d471c82cd1ca707ac061c0c3000e0312728c10b1c65393e38c85250ed5) (q (ReplayFast.packedGroup 6 0x39147268e4b10fa376c6a88e131c2a1d441c188b09e8709243f98f42a14b21f430587e910922ac48248991090e295c7f58e389f273e4c4e847758eea4172851ce4d1c86391c3e28e450d7e19b428b8ff30e261f5c59250a18d2a150c33c88f88fbb1d3c45947759c8e390c72290a11c921fb43ba824906ce39e23bac36f0fba1dd430e8ff3213e1a5447f86790a79427e7238e451c8639343e286bf0fae427a850c521202d1f761b78e4d1c86391c3e28e450d7e40e43ba861d1fe613bc3eb8d5b1bc6389442e84cf1c42381c49c87ad1b5e111c67647d78fba0a043eb509f9ab6388c712885d125a388284ec71310ba2bf284dc68f0a794266389801d09c942264c889fe9ebf1fe47af47758e6e0dbc7268e431c8e1f1472286bf1c761dd471e88d3211239243f6886b1122379c29e866d0cf23fcc47f87d71c45379e7228e4309de393472387c50d7e1a2434a8de71c46143c13f87e0a113234c38b903f064621fc3f38f49941220244d28aae8eeb1cdc1b78e4d1c86391c3e28e450d7e000c29081d30eea39243f6834710d622442778719203a38e42438f491ed20e445428a87132226544f88a4905320a6c2d582cb00f638d280ece451c8613bc39b8e4d0d7e12ac2908ff91c6a013c2718fa780c2143a7a4c34703a6207c20647758e2e3e9c800887f119e1f9c4c88a85154a2b4c3ba880912be0a7418e847308110dbe7218e451e924074844905d1c9638fc1ae8e450c1600ac002800106de404471a81ed02f627544cc89b920650dbe7258e3f06ba39143058e3b0fd20dbc71e83931e6628044ca8ab320f72434426436f9c763914725860b1c7e0d74277907b093612541b7890d1a8601840c950899c8a390c7a48e4b0c1640748448e7b1c92425e43d909683e707cc71c50978a4213bc7f49095945242464ca8a590c71422630590891c76424482e5093800a00047ab5091826a09240158521202238d427790911c921c84474833b0fe60c64416839110ee0b2c7b189f113e626444ca8a27156612d437b8848a1233bf47f4908f956242365618a26a1172adc50150898c16422471e800500020e5c7a68f32a113148424488f120f638ec1248333073e3d0c20687f30396074c7248e391c663bf407d8abd136640b283dc8f10a421fa48248efd1092392443b8347130a1e34209803120db074c71950498fd200145588ab3132226544d48a0120920c1c7998e33063a0e440e9840ca03b392c723901d1c7e0d748368e3d20f238ec83d90811c91421e166903303da10fc842c9bb21072a6450d50819c8e417419d813504921fcc18c83911c9638fc1ae860b0056001400090111c6a07b40bd89d3132a27cc83fc00320fb0a9414c507b8c161f9443d8efd0e2e235c7c68ab0a0f30d74833506d9c9638fc1ae860b0056000c8368e3b049204d41998fe113a627644ca89a113e62aec77e8e490fe60c641c8907785320a6c15382c71c6641d68088e34a0db392c71f905f8c161fa41ae8005000600041cc8f331402280c4ca899913a62acc4fa817b109a10cc14d501d9c8e148482f8e3d20da38ec8388e7b1c921f947f2d01d11ae0a947f25071a0e2391a839c99d151541c6305903520de392281ac13504920014001800106761fcc18c8391054a0a6481a89f2a0df182c7f1506d9c8e417c71e835b20cd41ae3f48005060e3ccc1e383c30ee1419e00182a5072e419a834cf2f1565417e82e860b000a000482f8e3b04920c4c7a183530fe639240bb8fbf1df9417e0e984890c16000c1ad905f1c920d1c476840d08260e4414e90679e6641965029063853241864ce89f6a0bf3bf47fd8ac515653d267a4905d806238ca82dca03156e27d282cc877100d407e46b87170fce407a82bd04d03f619fa82ac7f50eae231a829d04d1c6941461538296a09f1fe480a504d809e1cdc255861d0ad21392825c2c91ec54126002830b060e0e4418e902d081a03ec823c1cb1c713aae1248eaaa08b0e5c14c4f478f7a1c5c7a38e3d05521dbc542899113e227fc81f8e3b208a39cc71f503380060004819504580060d9c794904387220a627a3c7170006410c4c889f114f23d1c37d8e3b0fc6092409a833306320e4481e50438e2e2a14820c2a70edd40de24d903703d238e2804d009060d40fe00287e706460c1a81ec2a7053140ee71d903986ce0c4a816d02d081940de239849b1c721b041115035932a40be4e981769f4f1f9c0028391061628247d389a5150540b620581b1053a02227a4c7370056000c0008e431c8a1484277902d06a6408c724871b1fd2289c5168991133a26d453c8aab1e92391c299853b205e38fc1aa8e3b202238d4819c551201940be79e8e671c753d261a98f491e8e38ea816ce451c8614848168e470a6614ec8178e490fda223c39088e902ba20b2818c2c9053540be277802b0006000438d8fe9144e26444da8a791cce38ec8088e350aa23cf48068e3e9e7b1fe439b83671e5221d41d483ab1e7940b672187370a42405c72487ed111e21ac3028e4309de00140008521200e3a7638c8e9ca02f1c642778fe9144e28b44c8899d1556405a815c7370fda223c4358605000a000480387191c8a390c27785211d39405e4e887370056400471d8249026a1fe48088e35205607b471f836706260c5c4368e3d063a21dc80b502b800a00040b84f498492) (ReplayFast.packedGroup 6 0x1c8c38e878f0f0a41c44c6803106fe1274719836d051214cc808804b0ae213927a3ceab125e38ea79cc4ab000a000429081e902e227444ea89911332289c4dc90331c6a013c27184e71fd1386e71f870b0e1e1df43bc8871131a0b2449784731c760da470d8e3d072a412c70fc43713e62b1450b4e1b826a38fc164849b09320ccc71c82d506321b040f483a50406306270bc90510ae2caa70ac391210e38d2595ce3f095600ac4978e3b204e3ca41c883b3210e06b48078e34925f1f9c1cc80ef125b416c8254813920a204c725860b0fca21ec40acf391085204e38b89171c7e1ef4409835306aa38ec8138f291c7a0e4446b876b150a26444f8907e90271ef438b802b000a00047a38e33102a2644542876b11ae38f40e9900b1c7207a40b889d313aa26544cc8ffb1372204a40ac02b136a4004409d0330eeb41d471d436f9c8639141b78e4d0eea42cc3908e191c7a218c725860b10fa39ec409892d0d4e1a944978815120e387a40acb2b102a2bda595ce4b1c9a1cd44588383120e356257bc4ab213124be3bc87c1120e386a496ce451c9a392c43e87210d7e24b45958e451c9a392c43e90b5095624bc57b871296571f8c3f988491c762acc4ca8a0116470e5c7994af79c96393439a88b10706241c6b0492f848e092457e838306e124b63bc87c1120e3892409ce451c9a390c35f8ff31026178c31048139c8a3934725887d0e4212ac70a8d511646385c1c1877d102622c439a871290c7386471e87211c8a390c72686bf09561cdc3f6892f10da21ac30e8ff3125a23243be878910c63a845928935165524b63f68721165220b40af8e271d422c9c4968b2a925f1fb439b8e190e4239147218e4d0d7e12ac44a889115ee187430d885d1fe624bc594877d0f123a843e08b24925f1fb47f28e3b1c7a39346358ea1048a091c595892f12662c9458482f3051205f42544c6b8eae1d64713869718d619fc0e1c1c31c652bde44887371c323934255901d15ee1a9c788c4dd214a139257bc6710cde1cdc71e87211c8a390c35f84ab1e221e4c3be88211d423aac57b8ae707860ed45824f11a09a38d433686610fda1cdc43a83531c7a1c847228e430d7e12ac2908b291e2214fc27781c91c721f047fc50a79c7619c43378e3d0ef20ed43e083971b01407640f8ff30fda1cdc43a83531122386471e87211c8a390c72686bf09562ca40188e331e22072471c87c120393c467228e4311221afc71390a71d41389e3c087790f822fe41ee8c8c98d71d5c3c087790cfe1f041518397034631aa70cce451c86393435f8e271c9621f470c8f11216b241c7144f119c8a389c725860b1c9a39ec70c834711ee390c35f8e170bc61884330866d0a7e13bc0e982b90822104c1c688b104e61d4c6a0844106e538661a388f70d121ba4379866d039614fc15c82410825385e7268e191aa2385c49783831c261d3c4584e27868e23dc3908e451c86393435f84ab0a421cdc3f6882d10ee2254448803109de38cc0e982b9082610441c88e270c0a18743198ff314ae296c853899113323a844f88a4b0ef21f047b18e250f5a1682713c391006238cc39b802b1c8621d41a99071088238fc1b690111c6a242c84348ad86a60d741ad83139c7e0c4c71d48a991520a144564b2996521c4c3bc87c11c45218e431885d164e3c4471350b386de428e8518e42a1630e8c4739054a14739147268e4910fe428635f85210fbb13bc7f48a29132a296431e477586de12ac3ba87dd1cf6392c39b8f029fcb092473c4de79c9a391c71e88d30e6e1fb443a861d1fe621b44488e430f8a391435f8de70a7a19e447f87d71c453c0e73d8e4b06a61fb443687ed0bee208c851853c9bb703a471a495f8fda208c85147dd8eea0d4c1b78e4d1c86391c3e28e450d7e00ac6ed895f1c7e0d741aa8e4b1c761cdc3fc90111e5221d44368e350c3a1f740f68ff3189206a4104495f86de3924723877506a614844af8e4b06b61f9471d83131fca38f24afce4d1c8e39244678e4510fe0d4c72187c50d7e148439b90a11c7a257c71d87f91ebe3ca4436861d07561f747f988fb1c45257e46787170fce0c8c4048aa5154e2aa44c88995133227fc56a8a891e06257c1de8772a14339347238e49119e391443f87171c86148481c8e3b0fce42ba6edce4d1c8e39244678e4510fe390c3e286bf2142376c71387dd1c4542be2778fe9100e42b65168a9915551f763a787e104fa22ca3bac36f1c9a39143ba8e3f0fba392c305887d1212424c42550ab826a38ea3eec77506de42743ee50a58096143a84ec7ed0e6e39147218e4d0d7e12ac852861d1fe6427c34a853d0a2e427443690a904e60a1438f8eab06d942a625590a7104e1c4a853ce451c8613bc7d38b16a13b1fb440e909ca14b1fb439b84ab10ea21ac44a889120e20db42fb88230a7a145c7555071895609c412e90178a1e138a3eec36f1c86391c72285211c92405c7268e471c92233c72187c51c8a1afc85087dd1bb71a24374866d0a851f767228e4d1c9221fc7138e231abe0e0c3ee477586de393472287751c9641c46ed8e3ca0e321f43058e431c8e1f1435f800511a641c471d87e910922ac45598991132a2b4c500895f060e0eec7994ddb8a4239147268e430d7e391c3e28e4b0c163f8c72484ef1e8638ec85286950a7a19b43398ff30c42))) (q (ReplayFast.packedGroup 6 0x1dac542899113a227fc183830b063a0e4420482ef0fb609ec3a8901b1c72389c04e82be9c4f0014000824303ca05c2635d0391c761be437a8e27063a31aa709c8c91c8e390c29081cb03a638e471980fb0f7a1ca437a876b150a2a1c4c8899513a2292480d84e70b5531ae6358e129c4f1be437a80051e920c1a709c52116121dca635d0391c76001414e840907220c2c7c689fe93132c243b548978912391c1268e431c8a26244c38897113631ac0e587db04fe064a635c489207238ec37c80050a42269c4edc31d13b30c1c4ff8991144e3f6a442ce470dea001400088851c7a235c4ec8a8518d62644316900493b3235c2908fec910b390c3608e391c8e14840e5849b13b622142908e471c861b0471c849b13b61ae437c86f513b1221618e8333110a38ea635c6f90dea2c265448af793322aa440349db8d721bd4002800110ee18b44c5898702ee1ee446489db0ed6269454749d9934e232485749a793121ee424e48858df21bd4002877d860e27fc4c88aa51019127637a8003082610347b4829d07222a3c14c836f934a27ea126c005000239141b78905093a39344ec89a713b22214390836f093a2be47228e431c9a1afc25587370fda27ac1a98fe51c760d5471f87c1049a38f40af8ea1164a1e343c4839715ce2ca458283d3088a2c220afc7ed0e421e043be8779191a2ca41ec8e2702be3462126ce43093a39341b784ab1c8a1afc57c89d9110a1cdc4f587ed06a63f9471d83551c7e1f041268a0b0ef21d3c42a8ea10fbe007413f901693d71fb43908e4d13d6282c71e8af71c7e11dc6358ea11d56091c57e8b0906fe0db2635ca0b0e423934461877d124a20b419d90a695ef1fb44f58a0b1c7a400448e8e3b15ee3a8457e8457072e2c1257bca0b1c7a1c843be8b290bde31aa505c72111ee0d1c41649eb90ee215c74e8ea10ef21f046ad488593b20dbc24e8e451c9a24140028001110a269e725860b10fa39ec7ab8846910b27641b7849d15f212ac72287370fda0ca61948e3f1c2e39347218e470f8a2be472286bf120a14844d38e3d11a611dc4ad8ad5132a2a1c44287150ed5269e7268e431c8e1f1457c8e450d7e221437f871f006213bc71989a71f4e378a4d3c1d3068e1fb439b8e451c86393435f87e1055a0bcc8548412910b1fb439b84ab0d1e14f428b85150e262bdc4348afc86b33ccc6ad43299c9a390c72387c50d7e246c3eb900b1ab6093471e88d31c461a5447f424da00238ec1ac87ff027e00b41dc83471a3209341ba82fb06523604505845b08ba269c6768c4913d60b140b682691c26221442a8e20a017390c35f8e470f8a2c943f68857089638846d789451c4617dc413853d0a2e1c4a7edc4ef1fd13f061a9835520513cce42b8e209d3b2c9c42b8afc925b39147268e4910fe390c35f890512592be63548ff293b3127485149a190fe4284721492d8a42391c3e28717119e255456a8995150e1daa24ec36f120a391424e8af90e4223a474e8e3f125a392c3058e7b134238f40778e3b06761fcc7f2882d114a22842f783730e7641c4357862081df1fa41c9884d20d203ba4d0ce7b0c1623a439083471e6638ec3f98fe1105a276443b89a11576212a799c3471cf6182c47487e9006221347198ab30572074c4ca841114020e44799492d91d21c8400287ed111e21844168e3d063a0cec71d8355072624b41814e9d920a00140008e45122e40047258e3b0c1639ec3f48fc095f312741b78e431c8a14847238af91c96182c73d8e9d1c7e3f6c3f9905f1c753f6e2908e431c8e392c3058e7b1d3a38fc7ed8e3d20f2420471d4fdb9cf6182c0158003068e417c71d8249026a0c647f0839113a626544f990769d3b24143de8e9d1c7a3f6c71d90018fe60cec09a82491cf23fee22b83189fb71fa44268ab1156626444ca8a85140241aa74ec4891e8623b471d87e92092213257cc49d06de1fb448b8e3f15f2385e1a983551fca38ea57cce4706de390c3de89171c7e244424e87ed0e6e2414255802b1c8a148470b8e9d0c0a21a47f28e3b00f638f41e583931c72421c71a804f15f21c4c38f80311c660724083806d014e00a409983b11a5a3d1e17787da95f338fc71d8e3d07260ebc57c407b9c8e390c3de8521068e21842fb87150a8e074c27784b5144e28a45158991132a26644da89d113ca2a248198fd70ede3da471a8e3900f640da74ec36f122e38fc39b8e47120a12ac7218e450a4213bc74e8991136a2a448198e5b1c6a152402784e49e7327cc788cac51525386e39b84ab10c217dc38f853d0a2a3c4270bc51721350f2e00280010d8211d40f4817113a227544c8899913c62a1450c822108720f2c1e4877090c3223c3f6834711da20b224ece431c8a392424e88139c96182c84b4775849238ea24ec5211c8a390c1b78e490056245c71f849d0e470d5471d803109de38cc7f49011144e38d44c889b5206512761b789171c7e244439b85211c8a390c72488131c8e241425587231e72127471c896510c23d1c0158715006213bc7198fe9144e26444da8a792066399c3ba4b2ba02238ea430c4ab0f023f6c825908713e638d44ca804f152613943c7c5491cd11c8e724890510d22caa24ece4306de148472288131c8e245c48a89111c2e38fc39b89051c363ce471c849d10c22caa24ece3f0e6e12ac01588711e8e) (q (ReplayFast.packedGroup 6 0x2f323fcce4509de1be437a8521131223a439080050fda223c416831d067612d471d8a27093b0e5c4c889ff06110f2e7228e43026a13bc126872909560f2c7268e190d7e241457c849d1c96182c73d887d108e1c8e558899114ae18ca24ec34711ee1fb44f583531fca00c471d8e3306aa0ae40e98e3f0826111420843cb8e4221844c441359c8a390c724813510250ca606081cb936e26544f98296826b391472481351342393209ac24d0df200ac7218e450a4204d448b8e3f039638f4391849c83973f040e54135849a1ca47218e450a420ca41a983cb1c7a262c71f83551c76092409a87f9062e3d5c436498b9c86148482e85330a763cf42778fe91c763ccc51343cb86520d4c12686f91c86391447890271c760d5471f848920ba001429082b903a6104c20784ef1fd20c741c88a31043e0c22194ce431c8a0ca471e83cb1c7e127682e802b000a000429084ef1fd2289c4c889d113fe40fc71d90111ffe38d21e5ce4320ba1484299853b1e7a13bc7f48e3b1462087c81f4329849a1be47218e45079638fc0e5d05d039623c429082b909de3fa4513899113a2384c71c849b06523e1c20943cb91e2093437c8e431c8a122481c8e3b20ba0ca600285210572074c4ed8412843f2694504407b9c82087c1268989093a093439484ab1c8a1fb403d8af9065101ee3f6849d120a391c1268e431c8a148448b8e3f00f638f470b87bd079638e482e802b0392262c71d8249026a0cec8088e150631262e3de86f90dea00ac00283930616421c4ff8e351322041c0368a85014e21d614e876e80f7127448b8e3f1c8a386c302807a893b39147218e47049a1bd400280010a42127471e898b1c9a1f14469876b150a26444e888751c96182c73d817690eb390c723898b1c9a1f1472284ef0a421afc12686f5093a38f4469876b150e265452c87290fda2c241a9887510da181443b863a961342742908e431c8e39343e286f51c7a234c3b58a85132227fc37c80051bce0d9c71d89d9872e0c2a4c5c98b1c96391424e8e3d1c8e39ec3059067206a38ea4c5ce47049a1ca48118353205512761268729095612741a98e7b1c96408c781495f945224b65628a58893b09344c4849d213a1a3c7238e43093a39343e28e4509de093437a84ab0a4224b4464876b150e26545248fcb12be1ba4336853c92bf391c7218e4d0f8a1afc3eb87ab1c4924b649681d30a8d24b681c8e3b0fda0d1c394898b090e1bcc29e895f213e21aa24ed02b1c8d0cce2448e3e843f391c720824d0dea390c72285211c921274496821f1c7a235c4ec8989122e0ccc71f83551c75276646b86f90dea276471d83331c9621ec58443338056245c71f87bd0ed62a144c889b513e240cc71a90111ce638ca10fc9051c92391410f8e4b0c1621ec4569093108d087e49689171c7e3f047238e43125a245c71f8905049a1bd42908333043e38ea199c7bd0056092409a87f906660c641c890871c6a0b247ec90111c65087e4968e49122e24bc71f41cb8396087c3608e389c4f4224513449d9c8212747134b0996123fb2713c24d13131cac725449d9c8212742908e451c8639247238e4d119e093437c86f510fe1f144c4449d9c92391c720824d1c86391424e8e3d11ae148471386f51fd93cce4c889ff1ec91f76544877d956e2aa224ec77d1c92391c720824d0dea390c72285211ff2127446487bd1e6512763448e45049a0d4c8138e3b06aa38fc7d384891c8e1be437a80051c861484802866d0dd6072c27787dd1fd221dc513898513221ee44ff849d204a3f82805c9a5137d4016344853c9ff33904724877d1ff21a5480286730bf1401634a853c9ff339141268353204e38ec1aa8e3f1f4e12247218521130e21dc3ee4fe1881e11a414e82c31fa13e9e7238e430f7a390c72386f50a423e9c4648f329f4f390c3608e3903961ae42448e470a4212744c38f57863a21dc7ab4f8d940a0a9c8314f578df21bd42778fe9112f42b4406477d9c9239043be889693b31be437a8323207e122e4ff89910915225e7248e3d049a391c72187bd1c8e235c37a85210ed62a144c889ff207e38ec3fc86f50ed62a244cc8aa9150a26444e887290df2201c43b886b0c0a3f82442c99d13751df67228e41049a221472387291c8614843be8689112e3d5c7238e430f7a126c0e586f9000a148424e831d0666276471d4f5791921ef472386f51c861484799c76b1c4f2a244cc8a2b1fb5262e37c80050006104c206829d0722419418548978956390c71c86eb0c3a41343538e3509ba139c3de8ff88efb391c126802b1c86391429088971c7e087c3be898b0936100471c8e1313a226444f1903701e603ec07c89a79c6638d403680a6931714847218e471c7e087c3be88c90df21bd44d38e131c72389c0798f330f72262c2908e4310ee42ba799c7290dea12ac00280010ed62a1c4ca8a490b56169c273854909ba3a763028176934f1be437a89d113222a14552876b0f7241644c5421f8362072c0e98e391c6607a470980fb13aa087c4cc89e68efb1be401580050efa126c71c8e1313a2274c4c8899513c6280481b80fb01f238cc71a90111d7638ea3bec6f90dea00144c389a710ee0c74199877d1c75384e002800118d707a40b848979c8e093439486f90dea00142908489207238ec44b88c91c2631ac43b898b0f72) (ReplayFast.packedGroup 6 0x264454889f1131e1c0471b801500260c6471d812d082213947208deb1c6a39b43dc872d0f6137ae022806b0019104601c85e30c82361c2fd8e6d0d2638d4208806b1ecd34460078017006a00e437e874d1a2e379c38a802b09ce12ec514899514b2289c4c88a79002a004c6888deb0c0a19045ff8d871c8a143c41385d9130604647268e390d8618d26f5c7150e021bf4272886b1c82392c3988deb10560c6471d8df78fd21bea6f5c7151c921f9437d4de78d0e191c2fd850b0bc61392688cd1717f61d3438086fd006a3444725886b10da19046c3825708a6143c2ec8e6d05ce0b6a688cd111a2e1d3401c8035002e003c6f38bff1b0e209c4c189071c99379e3a686fd1a25361e01c80350022178c32085fb0a1e1a4c2e780ac9a232fec3a687010dfa00e401a80111a22392c435886d0bc6190412b84530bf6143c34980ad05ce042c16d4d119a2e2fec16187150056139c25d8a2713222a443a686fd007200d4008872b1a22178c3208bff0bf6143c39088270d26391c05685cf0f62260c3dd8e4c88b3116471f4d838aae3a0a692c473086d110e2218e3e9a2f00d43a68cd70a922fec16187150056139c25d8a2713222a4453c87010dfa00e468b8e4b1a4a24143db872d1c82193c2ff850f1046158c438846104ae0b72692c74d19ae1c0437e8d1f0c9a21aa68bc5490e2a1cac3db87b30df6241448387b90fca347c7268e490c9a191c413898297f700d401c87150056139c25d8a2713222a445fd8d170c9e347a691c72b0f7a3c5a68fc74d19ae152438086fd0a1617fc28788271046158c2db85b510d638d44c18e4b05963934483872b0f6d345e5fd80110e9a00e401a8d170bc619045ff85fb1c8a143c390882710461a4c3438e47015a173c0858119130638d471c8e4d05961eec3618cec9a2f1d3437e8d11806a005c0078d1297f71d3437e8035002e003c5fd8d111a271394327850a9a231d3401d8cdf0e4e20ac41380111c8e1c5401584e70976289c4c889f1007200d42f186410bf6143c34980ad021638d403582cb05360a5c1c882a51a0f104471e4cd7899e19042854bfb8a921d3401d8cdf0e4e209c72389050e2a00ac27384bb144e26445488a3313e200d45fd864f0a1e158c71a82cb00d61ed414b87630eca335a5fdc4e717f6390248dce4b123638fa66fc0390e42309632785fe984700e471b812b005630160d88146980704ac301c043001917fe30186630bfd2ffe2f186410bfd2fee2a4872d17cf011c26445e7808a01ac095800c83a7179c7d18600815f00ac01980af03a638da5efca7914fa26444cc8a2713ea3b2425d4bcd8c32178c2fc4bc989561acc35784dc8f3f01ac1658f7283c738f415c8e3283b7078c33481da8f371e7c37f879a8903004c01080a688ff11fc1318480861b0c341b640df81be03640144bc786a60d548558248974718245d18e4090e71c14385886a90df21bc3838872977b158c2704bbb89fe140c7208baf8a96390a5d1c4ab0c0a182c27287378e6e392a5cfc7190a5a41025cec54917371cb4262424986aa0d7471d8e4b04923bc25c4c2490bce1ff418b4b558a2a1acc33f4b538cce19844924b2d8fe620b2582cb05165a2ee42108ba2965b108c2128b9a960b2f4c5d7843317392b9e03783b493b70d9c18a49a184f60a0415e427984f209fc15e493d87020642258c6f70dea0d6c098884908af41a418543bf849204e40d1831882b31c6438d8e471c9223d43c5879311d223dc7268e3d08ee38fc5aa84b1077e268449e893f12a620a440f881702b238bc5968deb1a3e38dc32783bb064217ec22b8d86927b39341df89a108f638e411a84771c7e276c49e8829103e205c0ac8d1b1c522c9c6f28e370776193c1908d830bf6115e71d84570bce0c5a4edc81f1c41268623d8e39046a11dc71f8951129e2c146f18b251052205c0ac864f1a3238dc2fd83210bce24e65a98e3a877f393423d8e39134221dc4a8894f12722e24118823f1052393423b8e3f077e2eec5ee8ae7173e276c4f543bf9c9a11dc71f83cf077e34446918c231a0a276e354845b13b602d25c4cbf910520f3c68c49a19c9a2e244a989a11052207c5fd83cf1a352e26414881f17fe0f3c68f49a19c9a24f44148e4d08f638e411f823108ee38fc40f8b89177a30145d08bdf07761aa44ed89a117912e2672684771c7e0f3c1df8d251a26309468386a913b626825aac7191c8e1c6c72488e91c9a23dc71e847b1c722d5411a8b89129e207c5f383cf1052345a5c4c8291711268622d89a0971334541e78be496ab1c64723871b1c9223a4726881f16512d4e7fd831696532ca46fd89511be92ca64a789531bed2c265828e2f127e3882582c95112723892573cc0312722ffa4f5c3bb079e2f1a05ac1e501da38d405a8b5301762e1a05ac0b7016a33724edc6470b6a1ba24d0c1e501da38d44d08b8901762d524d0c0b5016e337a4c5cacd13bd26260578e328e7b010c80c425b84b61cf2431c0690531204e17584a88ff33ae471a43cb85e212a2126c139027619fa09ac391209501ee720807b049a04d44c4415f84921fcc38941359c8a390c1268135079638f43fc8e4d0d7e1c84277872909561fb44318af913d60d4c7f28e3b06aa38fc48d87c102be3a8458b8b250f1a1e243a8839715ce2ca43ef8b0507ba0f4c17983b50346)))) (q (q (ReplayFast.packedGroup 6 0x39142758b82891300ac38a8411002e1bf400784e11c820b4c5d38be1144e264454880110f721cb424480eb1c6a155c78b44898e2a104400b86fd001e13847208ba70e5a00ac1698be1144e264453c86fb0faa1ee43b18a910eca090400882c30f661ec42ab89051c6a03a424485c7130e113471f82d5121a095c5f1d0231c951226482802b0e2a104400b86fd001e138472082d3174e2f84514899514b21d8c3908e4704821c0401c85d509121ae4370886b17ee391472584eb106218ea5f0c4bd0976148427585d50dc239125d3c7630e42391c415871f0eca0b4c0a084110e2a00ac7268ba70bb6175429080a1097a28ac4cc8a890fb20bcc5eec41317573fbc71e4ba9882638f25d3c411002e1bf400784e11c821c5435c864b1c8a13ac74d8a29132a29645c1cba30c692d66095804703d21f360b8824986a609223b1c2d308221d8c01d85db0baa1d2429c87268ec700e43b147698f761daa3b2c2d3082200e401d8691104e13942ff86010bae176c37086750a7223e2169c1410822005c37e800f09c2390401c803b006a024c04b811b021604643e685d105a6209c3b1c64b0bfd1256561898e85a738e471a8e370f360b4c3b18e3d0eca1b8424a81948ecb1e6c7238e351c9a155c3dd8def19161da470647638f36391c0da87631c9a234c6008bab0eca2fa23b1c6e11c8a13ac2ab8bd685a7391c71b82d3082638f40da8b591c9a1b8472284eb174e2f843b18bdc96b3234c23d8bd085a7391c71a882b1c9217fc39386e104e60a147268351069e233c207839f05a638fc163847919891f3620880170dfa003c2708e41021638d402281191c72025c04980f30482050401c8e370076174c3dc84e516b206d471e8ba90e421f3472685571706104c2078be31c7e11e46d08da7128636925f1c7010dfa0e7c1a7879f06fa2414483886d90da392a5c1c119007200d45c14ba9823238e401c8e370076104400b86fd001e138472081410482024c04b810b1c6a2d640da8e3d0ba613943a480350e4e20ac2098b838716062a5acc5d309ca155c5ac4445888a38fa5accbf317de2f8c5d48bf50ed2250c72387cd1c9913963a488270f061c9a120c039104619442ff41418822005c37e800f09c2390438a803b00560a7404a80a31a3e391c6f38e430bae1d2439388230822347c01d80950146003c0158715002e1bf42708e41053a391c6f38e430bae1d2439388270baa00e4272809f02822d6412089810dce2fdc6cf8e3917da08545c14241812a028c2ea80391c9a1a1c3258e450bf613ac3358dd50dda25141208d8c96b32d646eb4bf78e021bf44b786e110d639143038e4a97b32fdc72284eb1a1e2f641ed8dde97ef1b8c3708e391c9a06d44698bf68283104468f803b012a028c007802b0e2a005c37e84e11c820a747238de71c86175c3a487271056209c17785d5013e0af40a08b5989d62cd63258e44828300e471b802b0976289c4c8898f13e2386471a8deb1c2e2d640a08b349c33004400780eb05861f6414a89810722103270bc06b01720a5a6f3c4e90a4a12ec6e08b751456162c4cc8d8395121dba68fc0a3012a005c37e800f09c239043c385d71c8613a42a58dc116ee165c6e944e58912391c39087870bfe175c31f8e4309d2335c2728b7b0b16378a66bcb851ba513962c3857b1b8d12262f184e50c7e175472184e90911139672285fb09d61a1c2ea8e43091314946e28dc10b122dd2208c7150dfa00e401a802b002e003c273874d0976289c4c889d11522360c2088095014612243208bff19ae143c39088271056379c27285d899bf21f431c44e5812a00e401d80350026004400784e5058603ac76744e585de1f643dc86051c6e13944c389050f621cac7258869122e38fc095824902ee05d40218c2583ca376a272c2ef0fb21ee471b897109ca392c39587b1121a38fc249848d0329139630287010dfa21b41a9837f051204ac12b817701d63982244c4110146025401c8d830e2a00ac27384bb144e26445488a330e9a1c0437e803b006a005c008800f0912379c61285d909ca1ee43c382ef1c821c9c3ec8d110e5a209c71a80eb01d20b0c3d8890510d6261c725844d121a38fa244c411053a00e46c187150056139c25d8a2b13322a245138991152227c43a68701007600d400a801319be391c3938827105638647418e171a3e39344c683ed09120c6471f8e3b05920e6414a4d1f8a92360c38a87010dfa1eec3b785251c86347c27b8e410e5a1ebc48289071d9321ac7254d1f8a921d342858d1f0ac6241471a8eb985961ed270bce47053a1c5471e8e171c363932741c6470b6a143a70bc03b1c2d386e3dd88d30ed938662db8f469c2f263417582bc9b0f21c47254d138cd219dc300441180721d3437e8035002e003c208868f1b0e16b46898e158bc619042fd4e13863238ea6c3c74d006a193c2874d178e561bea208c0391b061d3437e8035002e003c68b84111849360e32688230bfd3096284850f0c821392208c03908223092688c72d1b052fee2728e40882334440078017006a00e437e874d1a2e379c5fd82c30e2a00ac27384bb144e26444f88701002210441c888c508b60a6c0358e351cda042c1748d8701d20b5435b825710e224a2208c82b104e24140078017006a00e437e874d1a2e379c5fd82c30e2a00ac27384bb144e) (q (ReplayFast.packedGroup 6 0x1c5438086fd1c921c9c3008e670e921d2c33a8e3b0bba21ac43886e106ce24926cfc39f074638ec33f8e670bd6392268fc1411c8200e471b812b0056342e6f58e349803028404981b1007238dc095810701d21524208802b0bba1ee43d98ee915212fd639686050bce13342ee8a370f722df64cc8a950f650506723810701d2152420887010dfa00e401d8017002a004c00784e30ac215742b186050bc6179c71a8b7d0a422fd471c81190282177448287b90e921c9c4158c010d2606fc0e682cb0cfe38f43da88c515260c644ca8e3b13e60a9466bc3970529300601c85e70bc6004405682ef0fb225c412186450bf61884334891704112fd601c8e37025600ac0f38b7513a2274c4ea8991132a26644e289f31372051c0d8849317e70a745f7c2cb09cb01ac14b4493802202b416580f3018505065be852101d2041c2b18e35008600e437e800f0822005c27181410bce178c302855d0ac238dc09585490e021bfc01d802b023217743dc874909ca1c9c415849303621a4c0df81cd0bf619fc71e8619118e392c3958bab05961ecc5488a95132226644e289d5029a05ec19081ed075738ec1d58e3e97db04ac0a3817717d33fdc4e24bab802a004c5d544938e921ee471a80430c0a00e471b812b1c8e1c540158011015a0a7417787d9130e126c2498e3d1c7e07b40b989d113222f764e28a850296051c5d7c3db0ed92df607481070ac638d402180390dfa003c208801709c6179c3028e370e2a00d401584bd144e28b44c8899d13a2272c5ba8e3902322df25d5c35306b62e9e18b8e3a96fb181471b812b02e6051c0f281b104860e2c322819096eb010c09586e583ce05ca083ce43020e1bf40078411002e13a472084e309de104e3228e44820f03a4169802b0e2a391c7218525097a289c4c88a9108221bf401c8017001e041c72084e30bc6179c6e281410dca2dd472285ff0bf61b0435f871f104e20ac3498e391c9a372c6858bd507b638f424d898d1e8e104a5bac9050a92186472588358e56396a372c525028237242f385e30e2a12f4513899114f2373437286191c9620d441886fa8dcb37146e68dc9126e393472285ff0bf61b04413882b0d2638e46e589871a162f5424d83db1c79050641186430bfd041e074802b0e2a391c7218525097a28a44ca8a490a92050408387bd0b41179e34385e30c7e17ea0a0c0e900561c547238e430a4a12f451489951492152407987bd0b49041e07482d31c8e390c2928411020e2dd42cf8dc6820f1ae4074802b0e2a391c7218525097a289c4c88a910a9200ec3a484e50e4e208c08381410fb50b4e34785150a7905061798987120a1cb472d41078e9200ac38a8e471c86149425e8a2b13322a2401d8e4d0fc21b1417982ef1c722e9c0e68baa81d3104437e803b002e003c2708e4105a6390c27481071c9a1b9407486b90bce2df466b814109ca1f846eb82f3129636325bece43002e1bf40078be88bcf179c2c3857b0b122dd43c28b7c8bcf1ae45bb8cd70b2a1e146e040e98e2a00ac20880170dfa003c2708e4105a6390c27484bb144e26444c780391c6e03a42f38e348ec70d8471d46498a4a3f220a0c7490e3a374c3e28e4681d3104400b86fd001e138472082d31c8613a438a802b0976289c4c88a33020e1b94008814109121d8c3248e4d01d208ac05680470a423f725d3c7151c8e1c9c413882b17b91d8e72180170dfa003c2708e41002237445bd854d0b1615fc71a8de31b8a03ac3a4878505d21f82324ce430e021bf4008800f0dde1d8c37986a50d56192443580e91c963a1471a46e5820e104400b86fd001e138472082d31c8613a404b854b0dc923c633586008ec71a1c77146e59c9a390c6e085251c8e1c7437287c11ba51b9617a87de820f1c540158411002e1bf400784e11c820b4c72184e9097628b44ce89cb145226545248a27132228cc0a080391c6e00ec3b180f30126025c5d38bd71b82149472387211c9217fc37287b909ca16a46eb872d1a22132471a8009020e38e410c8d8d029625f44028dd48dcb37046e9879b0b2623c46e88e3d0dca06d471c4ba78822005c37e800f09c239041698bae8ecb04ac023860f1fa91d8e20880170dfa003c2708e4105a6390c27487630eca152c5f74765974e392c0088141091200e42ff88230ec92e9e3b18411002e1bf400784e11c820b4c72184e900722e9c2ff8bed17df192c66b4bed801e005c5f4c4e10a9639025d3c00f0022104400b86fd09c2390438a802b05a6390c27484bb144e26445198e851c6a03ac1618a910e42391c44cc54b1f8d1d8e38a802b0822005c37e800f09c239041698e4309d212ec516899d1396289c4c88a33028200443a487631c963a1471a80eb05d2226439087da91331d2401d80110e4e1e145d3476380721d8c41188990bfd1d8e008814109121d9401d84e50e921c540158411002e1bf400784e11c820b4c72184e90976289c4c88a910e022fa43c2876310d618fc4c382f30fb52fa638a802b0822005c37e800f09c239041698e4309d212ec516899d139605040088ba7984602b23b2c7150056104400b86fd001e138472082d31c8613a425d8a2713222a4438080390bf6178c43587638e5a3fc2244c6930d1e02b2169c02b0e2a104400b86fd001e138472082d3174e2f84514899514b212242ed86b90dc2) (ReplayFast.packedGroup 6 0x14163148577097e1412287c6290aee143a26ec4dd1c81176e2ed8e428e671ccc72547398e72392a39bc7371c811cd639a8e409bd7392c7208e631c851fb672487ed1c95379e7b58e4a912739244498e4a862f390418b8e44874b38f41d28e3a865738f41958e3a86cf392c71f83671c750e7e71e8e3b073e38fa6eacf891c6d36968558e3686230c4471d47958f2a391a3cdc79b1c8d1e663cc8e468bb317647214d9f9c6a38cc7368e428baf175c72147798ef2391a3c0c7811c8d16c62d88e428b5f16bc72145b38b66390a2d6c5ad1c85171e2e38e428b9317247214091812238ca3c2c7851c8d14ee719853b1c8d14d672385351c8514be721852f1c8d02960528e328b8b1714721454380ee1d742bb85428a8f01dc3ae85770a8d025e04b8e328a67391c2998e328a6338cc2988e428a7b1d742bb853c8a73391c71985391c85170e2e18e428b83170472142c180ee1d741dc82c0924f24ac4178415124d15be0598577097e15ba029c0b3097e014a283c629097e15dc28343198fe600540098391072a0c6419a8e3c9a171cac6114cd3808e2fd2611c90d1cd130062b189a51c81274602384eb1ce2273e25d908d13a126962758607132926662ee85d909ce13dc2a48bf51c81264612f82890e660dca478c12b0912192e5f4814a8c8b04ac635461984ae0b5200bc017001e1cd4270448982561cf2208c7b90dc2334c2e985491ca90d96395890d0f610ae61b2835f0511042e38585e50f3a1a4430041078022003c14c829500d603a616180e781ce38d2004c0391c6e00ac00b8011001e1bf4380841101d2152408387210e3a39242ff800906a626642718e410c3214e4325810b0e5a0ae405681b110e238ec47884890fa2180433b864491e300ac01c8e3706a606c44388e3b007600d40238c23138a264451984cd0c1e392c1b0c36106d20a22322c5390c8a1e6a438c12d064a0fd43c8cd1f029912a656189c4857314e43908e49007238dc04f82b905621e1c3c88e3d0bba1b843718e4d1c72234423d81b517a20dfc254464b8072041c39085bf0dfa003c20880171332138c07485751bba19cc30046458072005400980110bba02b437181df080a0fe418c46198dfa003c20880171332138c72080e90a921c540158e4309d2011c3968bf48b7f198447843f5825a1f9c1928306862f186472540098072041c39085ff0c8a0022120c14b014726944e740098026005401c8e370e02041c3908e49133a03a42a484110e2a1bf40158017001e138c720800909d2390c12088711c96028c4ce83171c76183c1ad8cfc8147300418d81070a7200e439085ff01d2104401d80110c960e1c1a882b907e60fd405685bf0145300601c803b070e0d3a5cec30713fe26445bec9c50295267618e8325174d002625d8a2d133a2aac4e5800917ea1be4398880d1c9621dc43840098012052a4ccc1070e4200e432285fe8147028c3cd499589762f645ce49839832306c4a68c1c8147025405185dc90d7289c25e480389762f6426246ff93063932249c2cb00d60a6a0a0ccd31c89041e723803b0e96041c074854908221c5438086fd00560504720872d008e2fd42758e450dfe26445138493097a264c2908995146a2a4c26686050c1e392c43589050f5e1edc669810b1d9d1bfe023872d007238dc0958011001e26d44e88a3315221334302860f1c9621ac438890506a61ebc3db87bb0586393448b8e3f1caa0b340b88e3503ca039a249c1411c8200ac38a80e90a921cb40238bf509d63914325803b0072104408381411c821cb4015871501d215240238bf509d6391451384bd0a42124c26686050c1e392c60086ff0e021bf43a5886b0d66391c66989050f5e2a4c4ca8a7b10061c7c4388011015a00d42ee82ef07020a240c5825716f9200e3938da50e921a1c2ee474b90461d2c39346ff807238dc095802b0216342a249c02b0e2a289c25e85211802041c0748549146e26644dc86ff012a042c08c8e351c72079c24946ff947226744eb8a3713322a5451a899514f600ac38a8a27097a148454289c51802050472080e90a921cb40238bf509d6391401c8e370256391c08384110e021bfc0098011001e02b414e8cd30f661ebc3b682c3120a23245be8e39028e052c0da831d1c7a2d6471f8deb0df638d440185650abe039c72481fb0be217ac33f8d9f118d334e3dc87bb0bba1b847264bf5897613245eccfaf144d2df601d80390822041c5ec8011180202b40a08e41008e38dc07485490056003c6ea8bf5025615246f58e350aca157c07381f116f92f662ff87270dc61d242ee4b7d808e1cb472387010dfa209c415882317b2379c66984cd19d228dc3b08b7c9bcf18243078e451c9617c42f5886b045e19fc462840c97b3391c71e82bd05de17743718bd90c1239126eac1411c8200e471b812b005637546854ddd8cc219942ba4dd58022003c6ea4dcb934a28f268fd089138930060a08e41020e03a42a48411007200ec01580130022003c0d886930126028468f85651b9638e460082c31bab039c0fa8fbc9803028404980470e5a391c08380e90a92104401c8bf5180216ec37386e31c9a39143dd84eb0c1237726e5c0470e5a38dc09587010dfa051c4e2899113a228cc53c84c9099a13ac302860f1c8a392c6d2882b10462d6443588711c7e118423180e69b4b))) (q (ReplayFast.packedGroup 6 0x25f64be8e4c92ff25fc72643ff87fe38f21f5c3eb1c7911462288e3e894324ac20a83b9094108be1178e388897112c71f448d9c7e123472644839c7a120c71f496d92da39321f8c3f11c79127e10584150772127a251c92b041610541dc84a2894b24ac20a83b904161292201c4031c7908ee11d8e38890f38f471c84871c7d0fbe1f78e3c92e325c4726444d889a38fa4b3c9671c9926064c08e4c92ef25dc726444f889e38fa121c2431c7117762ee8e428ba7174c72145d58baa390a4c6c98d1c9923ce72688f31c7923be72388ef1c9925a64b48e4c9d1339347668e4492e725cc726449b9c9a38e424d8e3c8fa739343e98e428f9339343e48e46911f3934725888f1c9123a67268e4711d23922451ce4d1c8a228c72448eb9c9a23ac72448a79c9a229c72249179c7e393448b8e4a8ae739342b98e449d0f39347758e3e866739341998e3c9d0b3a1c7264e839c86391c7198ea71c9939b67268ead1c851b867268e450dc2390a233c4671c7d03c60788e348c2f392c30b8e448c3b390430e8e4a922b393448a8e4a923b38fc48e8e4a83fb38fc0fe8e34923338fc48c8e4c8daf38e436b8e4283ef38e40fb8e348c2b390430a8e448dab393436a8e428da739143698e428a8301dc2bb875d0a81188e4178629097e188a481c92b0ffe0ee43ae890291ff24ac3ae83b911fd17f6314813f0ffe17f2480c75d07721ffc480454580ee1d742a2453f80ee15dc29f4237846e38e211cc2391c71034e0698e34819f033c71a422d845a38e211ec23d1c7108fe11f8e38824b082c2bb80b30249049e03b85770416049a090c0b30aee01dc1058120824702cc03b8577024516f62de8e42821b38e40868e34823b390c08e8e388b7316e4721409d813a38ca2e8c5d11c8503260648e348b9f173c72141199c72390c08c8e329ca338d47288e42811f023c71940cd819a38d2087ce43021e38d2731ce4d1d963912235c46b1c7d11c62388e3e83c301dc1dc820b03c10ece1dc841507650ede20a82f9076d0eb617c841507720eb20efc3b9027e082c0ef43b1882a0ee417c83b08eb71d743ad44d189a23902072c0e51c6915b605984bf0aee15b22bac4bf016615d22b8c0b30aee15c2070c0e11c6915ae25f85770ad5035606a8e3481a3034471a40db81b638d226cc4d91c81035e06b8e3481c7038c71a44d789ae3902267c4cf1c81134e2698e408abf38d42af8e428abb39042ae8e428ac7390472185631c69158672085611c8515a672085691c69159672185651c6903ae0758e3486370c6c71d4315862a38ea236c46d1c7d03b60768e349cab390c72a8e328c9b1934722481f903e39222fdc629027e17ea0adc15b1c6d054e0a98e36902f205c7244827904e3922411c8231c9117c672485f11c8917de71b85f71c9105860b08e36905720ac72445ff8c521ffc09f85fe8bdf38dc2f78e488bdb38dc2f68e448be738dc2f98e448c0304fc3ff86008bf31ffc31485f88beb38dc72485f51c8917ae72485eb1c8920a64148e4890df21bc72544e389c63902434c8691c95215e42b8e4a90cf219c725485b90b6392a231c4631c7d1d8e3b18e4a86e320bc17c83708883110471f435f9c7e0d7c71d43639c960d8c71f445588aa38fa1b4ce4b06d238ea1b5ce4b06d638fa22fc45f1c7d114e2298e3e88c3118471f4447888e38fa4c2c9851c9939867448e4c820b38d40828e3283eb38fc71c81f51c69159e72085671c6901360268e348093012471a404f9c6a013c72044df89be39021b9c415105e0dca0c9c6290416064a1b6c41505f20db21a5c2f9077204fc1a5434f827e1ffc17c834e8317082c09f818a832b082c314813f0329063e1058629027e063a0c8c13f0c52064215dc07707720aea01fc13f00ee00fa248ce4d092238fa3eace4d0faa390a3e7ce4d0f9e391a247ce39091e38fa24bce3d092e38e2088ce39022238d2242ce3d090a38fa3e8ce470fa2390a08bce39022e38ca08fce39023e390a08ace43022a38d2084ce33021238d224cce4d093238f208dce330236390a167ce3f059e38d24c3c9871c9920b64168e48881f103c71e440d881a38f2205c40b1c791e5e3cb8e468f3b1e74723477f8efe391a3bdc77b1c8d1e2e3c58e468f271e4c723478d8f1a391a04cc0991c650ab671e82ad1c650ad671e82b51c8d0abe72382af1c790ac672382b11c650ace71e82b31c650ade71982b71c8d078e0f18e46857b1d741dc82bc9037206c724481990323922198ce3b066238f219bce3b066e38da19dce3b1c6e0cec72443359c7a392419a8e3a9c3339247608e3a865b38dc1968e3a869b0be43ff83b9069905760ae8e36904b20947244405880a38f21fec3fd1c790d461dc813f0ffe0d421f9c3f31c790d1e7248e3d068e38da19ece37067a38f21a1ce3d068638da1fdc3fb1c790c3e1878e3a82ab055471b417f9c6e05fc71c4227844e38e211ac2351c7107e671f81f91c7107ce0f98e3e831339140c48e38839338e471b81c91c65385e71c8ff51c6508a61148e38846708cc71c41cd9c7a38cc0e68e389c1b38f48238e36830338e40c08e448dbb390c36e8e388dcf393471c86e71c851b8e71c8e430dc63912089ce391c6a044c72148af8c521ffc41788ae8a1b18a42bb84bf0a19142625f85770a111c9e3ff875d0e4d142e31484bf0a15) (q (ReplayFast.packedGroup 6 0x24f672087ff179a392a240c4811c6515de7268be11c850b4e3ae857705a518a6314813f1279179e09f85e69c2b04fc70a4bff8ffe04fc5ff4f7fa05a38f21acc3591c95057e71d815f1c913aae71d8eab1c953df67d18e3697c739245f18e4c915b38f44568e369ee738dc71d8e4b202638fa7b5ce371c7a405471d4f3d9c7638fc7208e4b1e7a38da7b4ce371c9638ec8278e3c9ecf38ec71b8fe51c913d7e71e8e371c7e40ec7254f579c6e38ec72590271c793d0e71b8e3d1c7639247a18e3e9e8f39047258e3520ae38fa595ce351c6e38cc5958e409e8b392c8298e409e6738fc7238e3d2162392a794ce4b20aa391a78cce3b1c6e39248008e3e95f324ac314857715f109361268e3a9e0f18a449585771fe538e671c8e3d1c7e38cc7c18e369e07392c71f8f5f1c75282e71b8e3d1c92282c7234ef18aee18a48388e4090c338f47248e4b1c6e2184726407b9c6e18a42bb807a9ddf082c0598f7e88df392c71f846f1c713bae25f86291ef93ba671b8e3b1e52392a771cf191c953abe71b8eaf1c753b3e1058e4b1c7e18a47e14ecd9c7238dc7198fb51c693b2e7b48e3c9d8338f471b8f451c7d0c4e71e83131c6d1bce314820b125615dc3794231846238e2115c22b1c711bbe495857704161bba374c629125615dc37446ed9256082c31486ec8de3082c314892b0aee1bc2491c92b105e105449142038416105410146eb8c52082c2bb86ea8413105405982088403082c0598200840f082c20a80b3040d1b6e72186db1c991b7e72686df1c711b6672286d91c7125be4b78e4c92cb25947264921925610544178920925310544178928924b24ac20a8924923f24ac417891e88bb117471f41fb9c7e07ec71a41f19c7207c471a49139c9a244c71f49119c9624447264e799c8e38fc7778e3c80df01bc719407580ea38d2039c0731c6901c60388e32874f38f41d38e3a875338fc1d48e3a874338fc1d08e3c874738fc1d18e3c88cb119471f445b88b638fa06cc0d91c69037606e8e348197032c71a486590ca392a309ce450c26392a42fc85f1c95215642a8e4a8c4f12fc41786268c7f18fc7224621905e18a4310461f8c5212fc30f46258c5212fc41786248c37390430d8e4a88d311a471f48b38c521ffc49588b2915724ac41787ff115522c6495882f0c5222c24b5c96b1c9925d64ba8e4c92f725ec726485990b2392a42ec85d1c95214e4298e4a915318a43ff882f125622a2428c8511c95213e4278e4a8ca7194c72246438c8639124bcce3b1c6e39e472447ef8fde39223f8c7f11c9120864108e48913f391444f8e4a9137392c44d8e4c868338dc1a08e48867f38f419f8e48865f39241978e3a914b39244528e4c912b392c44a8e48868b39241a28e3c869339241a48e36867338ec19c8e48807b00f471b403b807638ca16ac41505a91f7e49585770fbd0b6e059841505b50b5e05982d685b3105405982d8837f38e40df8e328387070c71b41c59c6e071471e41d59c6e075471941c19c7a070471c43f787ee38f20e8ce3d03a238e20e7ce39039e38ca0ecce3d03b238ca0ebce3703ae38f20e3ce3d038e38ca0abc1571c6d25864b08e4c92c725e472648fd92c63932470ce3d11c2393246fce4d11be391a47bc92b0ffe0ee447e48e59c7a239472448dd9c9a237472448e39c92238c72348f59c8e23d472443f987f238f2476ce3d1c9a23b47244407880e38f2473ce3d1c8e23dc72444099c7a239c72340b1816238ca056c0ad1c65029e0538e32815702ac719413b827638ea09cc1391c7504ce0998e36826f04dc71b4205881238f20ffc20b0166105410241dd841602cc20a81fe80ef04fc03b820b03b9076e09f80770772082c0ed46558caa39120c2ce37030a3912328c6511c8905460a88e36831b04fc105862903192276722889d1c95228672688a11c91224672488911c9505f671b817d1c71061e71c81871c8900d601a8e32830738dc0c18e44806f00dc71b44f99c8213e4721464f8c9e39122dac5b51c85191e3238e448c83190472245cd8b9a390a281ce450a06390a27ece4109fa3912280ce450a02390a2e5c5cb1c853a867238e491d42392a3fbc7f71c951fd63fa8e4a8ff71fec71d47fd8ffa38ea3f9ce490fe638ea3bbc7771c8d1e263c48e468fb324ac3ae87d88faf24ac3ae85770fad1f8649585770eba1f822dbc5b71c8516ee2dd8e428f97391c3e58e42903b207472447838f06391a38fc71f1c911c963928e488e4339243908e468f0f1e1c723471d8e3a391a735ce6b1c9502a60548e329d7f38dc8368e3c8137026c71945379c8614dc7194093812638ca050c0a11c65027e04f8e32807338dc01c8e32812b0254719406d9c6a01b471944d589aa390226dc4db1c811cee39d8e4089ff391427f8e4089f7390c27d8e4080a30144720404b80963902270c4e11c8113de7208e4509ee390a255c4ab1c810b7620a80b305b90ed617c83b907690ebe17c83b9082a0eba168ce3f05a238d2756cf071c7539ee71b8e7b1c9104f617c813f027939767208e351cba390a748ce411d22390a3edc75d0aee1f6a15fc0770eba0afa47cc92b0eba1ffc47c48fb92560ee43ff875d11f51d663ac8e468eaf1d5c7234ea79c7a3afc7234ea59c963a947204449889238fa200c4011c790fb61f68e3c894f24ac1058415094d) (ReplayFast.packedGroup 6 0x1b2c09187f9011e31cc777809682471b2c63b823f00ba03cc09281e700860bd41738c07044631e462886ab0402278c2c181a9158631a44da8291017d023e5718ae50ff23e2463940538c9e141c63a86cb00ba2b8c5728c6f0b3216043478c7918e60bd428a89ab1f120494091822d046606040478c0702da00a4631825d00a6136429e87850f121de444687130bca180440d4f8981a2033401449ab8d1e14fc04b47e18d9626ac34a8f8918ee3e8c3268c6f0b3231e417a874f12e61f843c44fa38a0e31d43158f8718dd3e2611f86550de625d24d5c9ab1f1222324d5c6cb00ba03cc29081b10466026c044812713560bd45628c7913ca089436085990c9a31ba7c4c651071e141c63a86cb00ba3e1c637862b18ee08fc0ca815c9f0f1d4c5e345078d9601742838c731f0e31dc2c0858718de31e43a8850f0c81223663e888d17493e1e31f86890d4a1bac11f46cb968a1b2c2838c730b1216142c58c7718de31e44f0863e8d972d143658c770b36167c6378c790ea22f1c3274f838a2a15ac63d851518ee1984359854318fe1e2449b8986978f018428746cb968a1a2459a86cb01f603dc1188bc71ddf145429f4bc798ea2d145728c7301da16142c58c6f18f201843a882e90a1a06ec5fd87370fbe2f1a365cb35168a1b2c63985850b1631bc4f08c788d972cd434486a70a2a1bac11a86cb0072029c2b8806c8d972d143448b350a2a1a9c78386cb18f2167463780610dd608c46038c750c5205b46314e3b8fe238ea365c6a718ea1b2c5e3856b0e6d39360078019014d392e0fa80e69c931acc2b8459798e2278463c85930b2e31dc5a2858f047d391e02e850e93c301844f0488d911a31824f0c7510a1d1b2e63a86e9178e258c4bd896f18fa31ec76485e50fda17f4402815d18c1141e36584ef18de133c282c505050e141a365c6cb0c7e31da365c6cb168a166c3208c6e8d971ab436589e10d8231dc722c6870dd52786365805d0c8218fc6378c770b1a16646388c7905ea3bbc09380d50136301c1078ba48d97391420946a18d421cac03482c9010e07bc4d489e1158628945488a770f5e241c3654e459c8a13bc6374e4580be133c11f86411dd6390e63b8c790b3e2d142cc8c6f00be390c28785070ea6133c63d862d18e9390e63c8c770b3239063278c6e9c7f29a45464e3d811e146429f49db98de31cc57289db18e938ee3f7867e9c6f0c740a64e35945612e2719c5fd103d377602683728d1724c463e458f98f231c426d857d0b1e1a2c6398c6f0d4e1bac3234d139326003234ec69d001930064458a6f17ef2b0455f4ae78e8624dc27a86cf14822b04537469d9d8a264a26dcc7918e231f43b0879a837706ec027804b0d3a31ec26d8c750c1618bc39b8c6f0d0e2b9c2698c731802079c5fb86ab180d136e0dd804f0096135c26d86a518e61a1c2f1862115ce2fdc600c231047e301c05b8b4497ef079c0c986ed180e0e041c382070402318448b8ecf03522f8c6f3832304092b9e11a818d1e951a760dd804f00960064007838f032608c411f8235180e2d140538ba5016e03dc03f8c730b5e31c20ddc04b18ee06ec63a862b0c5a31bc63d8753071e06447a5815d174a318434e88b3103e31f4446c3db17511a7663b81bb18ea012c3168c7b071e06447a58ba50d0a05740c9860b111a31cc34e804f00a215443668a6b159a2b2c5738c7f10ae245c49c8c6295cf154444787a50f5a31e462889730faa39b416d8c7d1196243a0ddcc77111a31cc34e804b09b6135463785810c6231ec1c785e3032606447a5815d174a31843428bf70c42198457386b118fe301c0cb8c010d9a29b456489dd03760f6c63e85f9103d300649888a9103e31f25fbcc7709aa31bc025863118f60e3c0c8815d00362b8c42a885d10a231fc5d38bf7126224ec63e8c79103e1d3c4594bf798ee012c3188c7b071e06440ae8c611e962234639888f0f4a0c8c63c89731751223626b84d30b9331d43158c6e80ab1cec39b85510b922fdc5a285d118ee015463e88fd1176248448f86b70d5e301c63a80bb18a205b42308c628b93154439d873718fe241c3d687d505ae314202ac6831192156439d87450e0a1bf45fb8b450b920bd42e78c710f3a1f64637896918f618c43a186c714de2b045208abf09ea0154132852d111a04644028c61070e062c0ae4bf7817202dc6288c0705d20b6c2324be183460fe434c81de979b1b043274bc98dd61bcc35386a518e631d42be8c79178f25bc4bd8c7f106e31ea5c4c2f51ddd276e26084dc93332a0425c899194d228ba3ffc7ed1d9104fe3ff813f1a250c6672483191c751d7671a8c011c851d2e72289991c85105620a899086c3392c1b08e3a8c33105430c4017802e3902208ce4d1c8a390c2088e32857338fc15c8e3a82171ffc723813f021500260048e328b7f1ffc09f85be897f1d743a541418282390a059c4bf016637721dfc3bf1c7524e65e38e36861b1054186492b971238ea1e5c9391c7d0ee67258e3f13b638ea105c92b0772082c1e5487390e6392a5ddcbbb1c892d4e495841516a52ef67268bf71c852b9e5e48e4085f30be41dc8ae71c65204e495820b0772204a057ce3d015e38ca4d0c75d0772268213cc3b90eba09e20e9c7ff03a5037e06f8e34905f390c71a8bbd1c81096e25f882f04b52cb67248b2d1c75))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab439fc5e30c41136e32b8c6f04ca023c02984db0c4e16bc3478c770c5631d42f185fa8caf023c02985ad09b6099c132865718f60e3c3a988af103d195e02985b518ee099c132808f10ee18b47db8c750d661894267426784ca099c35685e30cae187c26746578cae31ec365826704ca31bc31886cf8bce31da365c26500a63d2c0ad8ba50d9e31bc3188c770b5e16f436546cf974a014c2d685b90d9731c45a2807f0161195e133888f10aa195a345cf570fce201a32bc265011e014c32b85af1f721a542f185f88caf099404784db0bc60b8634885f884cf0994047805318ea0ddc63d826718de18ac32b426784ca31d41bb8c7b071e023c63c80530b6a16b42dc806118ee31c45a2869b0d020b8436586cd14e22a844e08a9f0d16014c133810300fe2e940c88f4a8d97085c0ca8f4b17491a2e3e3859780c206447a5815b0a5a02c21bbc0530c5e18b43454265811e31e402986e118ee165c2d685b90c82193427b8c71168a31d463d8fb70d020b8434d873f0d661b1c5378a7115822a8455f89c1153e1f1c296837718c61b2c081860f04ca16021bbc3771076222a2cbc0530dc231dc04785970ca23edc35986cf122e07a46038207040603540cf8b45042e2e92367c6cf0da3104c63a46cf80a61b8404786511f6e263445d8c7b0b2e20ec63186b300a6183c2b181e71252118c60346cb842e084c5d28c07033e080c23145978ca2060463780530dc2023c63c8fb7131a1acc2cb8c710bba044c08c822d046601940178c07174a300c0f681b91346245c4768e85143e1cac3f2875f0d432a0c37d459780a61b8463b85e5011e31e42d98515168a015c2cb468b98ee16d4637465798ee16bc4ba84da8bcb1b4432b86ce8b2f0b843a08a6f14e22b045508a41138213d42ba8100811f023c2cb897300a616ec2d885b71e7e19442f286279e96057444645e5968a31dc1c78c6f0c5631d42cc85e30bca090c34985fa8bcb31c45a28227174a064403f80350161166610b8ba5031e3d2a2cbc0530b6e16ec0478c6f18ee1d3c328858f8c5631d41c788b11166215440f868b18fd05e61c7810b9166207a047cc7b011e05e40858c748b0f0c94630458198021b1a085c58100a616ec63b869b0b6e31bc3a186310b6231c43408f3f168a015c307810b1cda1b1c5378a7115822a8455f89c1111612cc296826306f60ddc07f810318c223c40ae410b8b02183c02985bb18ee16dc63786310b622b8c5728937128631fc63e86b311761a4449288f711f21ddc3c185870302180408586730e2615d443381f518c605b460345878f061a4445d86b300a616ec63b8f3f168a16c4571821704262e94603819f1e961014231820118c2157c19281d302162e9a2c0c0530b7631dc34d85b718de1d0c31885b118e21a0479f8b4500ae13d42b1856114822b0453786c9042e084c5d28c070adb067c1004179811e014c2dd8c770b6e31bc63d86310b6231c43408f3f168a015c2a486050b0215b418b887902f115b630285490e5a15b426c458198f61d0c63b863100a6241434f893703421b1c5428a6f15862b045198a4109ea15e639684d88adb1cb404780530b761ee42a48a33146e2b0c55b8a85152a0684283c9050f5d068663d8c770f72014c63f89371cda261c38b812391921db2047c0530b6e31bc63d87430b7631dc31885b118e21a0479f8b4500ae1ee42a4808f0d5a048c0d081790d3e1b1c5378ac1148213d42f1862682f31cac0298e6d0c0a16dc63787430b7631dc31885b118e21a0479f8b4500ae1ee42a48c7f0f5e23f454a8c7d156e1d9c51b89d514fa1bec41984d909ea158c5208043158229bc368821302f1136602384cc8343181418b8887008e1cb455f84cd158228dc5378ab70d8e2a5434f87ae8247181449b894318fe31f445d891f062e011c39684cd146e2adc54a87ae811f014c2dd8c770b6e31bc63d86310b6231c43408f3f168a015c5718c750bea023c10b8213174a301c35a8123126e250c63f8c7d117620a440b8be1123e24946308c690772118c17d8c6282471a6c3a1863100a61b1c5378ac114822afc27a860f110d023e34d87430c62014c3648a6f1582290455f84f50c1e221c444894306f631f44148c6080a7014c0478c6f0b2e193a047c08f00a631c42c6859118ee08fc5a2408f80a631c40918c770b1e023c33086a718e615e42bf8c6f168a0184323875105ea2f2428681251e89048e0298c710d821634720408f9c8a2cd2029c08f00a6048659a8c7680a7023c328808f00a61b2c091812103422e941078c0701aa13620d0c6970136068403b81508243014c365805d0242049404d82f5174a31e41078587180e31cc0d286b50401048e63d808f00a6006c2838c750d9608b40c08c0702da318c2c085150b3207b4091864f18ea2b942718f210e6e118441b8c7e8247183c2b6812306cd166635c85811c861ee42a486cb045a301c1198ba5032e1a14047818100a6006c28380f30a422b9470b80d71f0600bc628859909c61a8439b4599811e193a2c0c08f09b331cc2c08e40824719ac338813c811f141c63a808f18ee3e8c3168c7a811f014c00d850718ea1b2c344823f0dd61a9c5d140538a0e31d4365805d15ca1f8463d80530c5a18bc63b8c6f0d1208fc37585050a1e1a9c0dd874717f5014e0298c770c8e31bc344850718ea) (q (ReplayFast.packedGroup 6 0x1c04385858f1a89066e0d084cf033606ec2ad87c109b6354c17485878596327a0ddc4cf0342161c0cd84d1037616646a886bd0d761afc48b8e871e063d4c3fa85fd0ae219c435a8ed108d6189c6a9859f0b91189e48b8d5912e60ba46ab87db116a243c5678ac9158e0ed446d45fd833614546a285950b93391c5b0459983761a9c2b886650a3614543748d45122e25d44bd8f531aae354c380858f8ec21e522c3c58708e31b046a886a70dd619942b841a189a2133c2388587034206ea2c3c55b0d8a14463238d5088e3133c0cd856709a2134c238855b0f82136c6a982cf02220bbc2888b6118ca01b40408d4500fa14fc34b8bbe8ab715cc48b886e88e3156c0fa851100e603340368b6108e2245c35f87c109b635446a98af905de35140408c6488e33c0c7a98ed108e21fd41da84868ab706ec0fa82c3059e136c48b888f1d0e3c0c23587e702620e441858a01140a2b1454c89d313ee0a6c0038176834301840d0451183ea039c08884db122e3a1c76844db8f821f7c6a941bb9b0e21bc6aa87ed10fe245a0cdc7530ea221bc6a987c1122d04be1648399053504863048b9a81b33d4c76483830ea622ca05dc75712490156024819280a7048463b8c7f00a624ec0978c7880a70364637812118ee014c63d863100aa104c26d405598fe048402980d918de31dc63d8631106e1b42029cc7f011e31cc2e480d918de023c639897300a631d44ed84c100aa1fe2029c38f00a6048463b86430b32189c5a2805d0329014e06c812118fe023c639805315ca02ec11685db0f5a31440cd890d08be07d463185571072210402a84e118f631d40dd86428337014c0908c77011e31cc63f86a30176089c5d2868501b208b42ed812f0d9a29ac5668acb18de175426d819b18f618c4209419b81b2136c0298e6d011e31cc63f86a312e615cc447885d18fa232c63188d7121e0d547ab868f0bf904be06c8c6f024231dc63f89370ab631ec28884da81770364637812118ee31fc09784db0176066c49d893718f231ec288c74f0a2102ee603808f18e6014c62880bb0857044c076419b98fe023c63985c9058610ac09780d90242023c02987b91cda066c2ea82430a42161c2358391052a27ec50f8a8f0ede1dc438b88c9111e261a2c3c0d909b631bc0908c7710ba0d9c2298c7b130e31a43188397030223b420285868857036409784db180e048463f80530862318c42e898703da044c2158242825f31fc4868c07011e31cc0cd8b45016e03b40cd812f1689066e029819b0225156e4838c7e8a23163c32143778cd618920cdc0d918fe023c6398ae50f4a155c63c805513b613840dd8412825f301c06c8c6f024231dc0478c7318fe1a8c02980f3016e175412187f90d2e31d4483812f0bca1b34318868318f631f47a585e31c6504be029808f01b231fc63980b718de015c16186a314d629c45668aa113be29144e081ef01fa196c097819b0ab60a5c26189f5156e265c006802f1e9503660908c77011e31cc63f86a300a6139c3d287ad0f5631e42e185cf18e22d141bb86810a22195c06c890d0d961b341138a6b180e2b3405b89df148a156c0f780470c1e132c0cd8ef48e830dbc14b46cb98fe0364486806100a6023c63987a518f2173c5a287ad18a2048463b8213180e117c631883918f619340d0c38f032503660308657024231dc029808f18e631fc3d28c790b8631c434085cf06ee2d143d68c510d462b8c57280d90342084c603819f08b231a445c890f15a229d453986c70cba155c02a81bb17f61ac4100465d831a055c0a880de8343036432b812118ee014c0478c7318fe1e9463c85c318e21a042e78377168a1a8c366822714d6301c56680b713be2b2c0f7865d121d03660308053011e31cc63f87a518f2195c73685c30b9e0ddc5a287ad18a20ba40908c7701b225cc2b9889b111e31f446b81a1044e301c218861918c506865718ae504260654603815702a23afc07a80de81b3014c0478c7318fe1e9463c86570b86173c1bb87ad18a20ba409089870d3210ac0cf822703421b2c16c80d88343048432b898718f6014c0478c7318fe1e9463c8e6d0b86173c1bb87ab11da10140d0871718c22a1440086cf958629e437d46cb83c2077c0ab80aa885710ac60345fd8bc617f232bc08f18e631fc3d28c790ea2048463b8931126e31f463d81790c9910ae2158c69117e0fe42e8c1a3076504860478c7318fe014c09085cb0b931e9463c412180a604843708c7f011e31cc63787a518f225ec4b18c7b0c5e31d42f38626824331fc029812118f2172c2e489070c7e136a2e4c053024231e42e385d106ee1a342e58c7f120e136c35286ed0469136e637808f18e631d44ed84c10e6d0dde5a2837718e1099e1c788b284cb3afc0564121811e31cc3d28c7e811f099c090826704ca023c63c894d0ca231ea133c265011e31e41338c7b09b631dc4a3893b071e31f463f881f115222cc42a87530b91136e13280530b5e16f435386870dda31c45a2823506ef2e9403f80ad815a0044058426784ca023c63c805315c62b944a08377126a253443e887f18fa31d463f8c770fda1a4441386ad0bc6219445d85af0b7a1bb43898c71168a08d428d8ba50cfe01fc03780ac84cb099432b8c6f04ce31ec31786cb0c621b3c63a42678cae31bc133826509b625d463b862b18ea) (ReplayFast.packedGroup 6 0x1d1c4a98d1d05f636123a3c9eb1a411c0e27c87e711a221fc4598d870e161c0438883590f7623ec716434d899e134423484ab0a1e1afc13d82850ea61d443a686bb1b0e1c2c38887ed0f8239ac1a68d188da302641aa84690d6a1b3426884cf03ea05fc35d846508ba057436882fb059632aa368c2cb192d1b3626884cf0d8611ec366806103260e3c6c38db110fe1fb2366c6f10b691aee4378f530ea622cc3f644698132133c23483550ab511a626784d1047a026435d887711360d5448b8f530e2211a2365c2c307220a7414a446982620c8c3f384d309561524273806103263a1c2348391061228045048ac5143e2a4c52c8aaf0c7a203440586b90dea23247dc87b90f660b0c76882cb03e911a619187e708d611a40f281f50586010c0ad86cb02a600a2365c54900c6031c4dc8ab70e362aa440646bb899e02644378355122d099e0c98e86813313442678267013208f2351c1a700511a0e0d683b28caf14943de8d488b2714547778f7d007200a211ec7ed111e361a04cc26709a2133c2738099047a15cc2fe8de71b0d08f62ff80988337052c062ca691399026604c8593033603145e681810c5a199433080610ae208f4347815b1a96149c766423d83361d4c28740c5899e13441338683047a066c26985490d46379c3fb86bb0bf2156c2b9818110de195c09881e90d661b2c39e8043059a03e44eb888501891b2e25585671efa00a401c85270a7e03ec61380d516bd1af64cd800c8d77139c2fe45938b26139c35185fd1bcd1a8e030819b09a2133c6c387530a1e1932341c9110fea3d4a32dc51d0ad201cc33f46578a3a361c43787f50d6619fc329c57100e5164e030823d0336134426984cf0956193c0a9815b0a1e00a43a9851d1b0e21bc3fb86b30bf215c4343868f0b2601b2133c2670c9d189e17a87de8bfb1c6c01983f51c4e12ea2c9c5271a8d099e2c9819b09a2133c1338d870ea61afc3e08d5b0fbe172613f850e8b330a0c287426783361afc2c987ed10fe35743a982668b271a9c0cd81a10c8d163e54c8a2c8b0f073405644258a221f5c212879c8a231e5429287c5119e37f2212c2ef0fbd10760f1879c87ab0bd417480e684a30084054423d8336134426787111ea6361c359823d04a22bf40d0865284a31afc326423d848e1c0c387891712d625a44b082c915fa2bfc57487bd0b3e0b543cb82ed15b9066e04c84d109a6133c25585490b6a16b42dc85b70ac615842ae84f7033608f41288711048e0b2c7a98ae905ba245a128c4f704a2379c2ff8da502ba2e9a128c4f7047a0f5427382510bfe1074191815d19fd10765b18d470e36107475f80ad053a0ab41658bdf1942399c16c87a1122e358220ec07f01ea38345e0425189ee13e427d84ab09ce18b4210831d064a10741918917059a0944742879b055e0ad416c8261194a226c1444251922210946c3896112da094426dc75b0e25094639382511e962ea2212c7f7109e352c3b085f911e635a220ec7e70e3613dc2738f530e161c043fb8359083a10943d08e67150229e45348ac3145e2a947328761100d10966a685f90ec223cc6b644218fce1c6c4068aa515562b0c54c89ff145a0c1c00284ba883b1f9c38d832311ae202c5528aab15862a644ff8a2d207e12ea1eacd491ab62d9434d86810bfe05747a58d011786085c03f86cd015a0b2c5368ca315920b8c4ee82d9037a245c1918f02847b13dc27c823d04ce21ba1acc71b09ce1e543cc88c9100e2a945558ac3153227fc5168ea509763d940f1423d847a21fc1ac82671ab90d6643f894704ce361c6b487f705c108f643f83591ac61b0c2ff817f1165066e3f68f531b0e223c0cd89251176230c1dd87bb04790eee3908794847b2bfc41187128337223c43b819b0f760d64361881f1aca252c46984871a6d066e447823d1d422bf403582cb033508f6447887700d60b2c0cd8ca106b2113c22d8d351a5625246af88e710421dfc1de83bb18b9066e482881f0f360a7414b89f3158a2a4c3da8953128e34e42278ca68133133c04c819b0b6a16dc2b185611aa2354c49d8953128e35646998d5711762494227858683370264267819b0d7e35440ddc6a703431a1c374419b8336026426784d1037606840e9c64d1b0d06ee326886e83431fd435989248133134426984cf095610746c3886f1aaa1c2c38087f50fda1fdc48b81bb034202642888d530f7a1acc21085930b3e34cc6a28b6112ce14543cb809d0d1e14fa04cc6b315f625c44b788fd1a6635446ab880519fa026428a868f0a7e15c40e9860100da058401440999aae35142ca85270a4a2d843ce809903c60f545df41a193c21acc6a9823d1aa225940d086890bf108f636084210b3e34cc11e8b60837706ec27b441d899e1074359891712d625844b689691aa2355c6998d53084216b42b18d45059a1d8464f879b05c60b62210c5930b3e35145b085150ae2035c06a8c9f084230a220ec89b111e15cc26884cf1ea6356438587010fea379c3fb81bb0336136c353897f12ea25ec69981a1083a109428a86891a5230a40d4867e89b735646a886c109b6163c4be8d330846109464f8c2905d20b64072458f9aae3ee424d832311ae33f43cb824f0699136e4bb89731a66354c20e84250b2634a46148d450d6a06a428a86950cfd06ee26785ad0b6e0b840d0cd531aae))) (q (ReplayFast.packedGroup 6 0xc2c1838391063a0c8c41185a510421f0419941798e3613f427f84f701320d4c26884cf0a92139c0bc8039007a149c73a8a27145228ac5618ac5156e27fc52489ad07121f9c40d836b06c604c4144830b060e0e4418e8323090a2084411c0fb030120862d28f7f0f821ef4742460380ca180a40dc03906a604c43fbce75144e2b0c4ff8eba8f8f03ec7064389807239d45138ac3142a005400983531bce0d9c764838902c2384a1c4c90507121e0e0f4818087130e44164843e82f30054009802b0e3613dc04c835309a2133c2a484e70bfa379c1b384bb1d92289c3598ac3152228540bc831d064e384c1c888c5120a2494164843f0f6a10dc0f487b90f7a11cc7448e85131905e6273812b0d0502660bc84d1099e0e246c38de701321fb40968013002a1d842738682871302640bc8389112a1fdc44943898c9a1e0c3e38099002600540bc8ba707121fde02d81908f0705e404c8013002a1d8443b84e70fce1e0a3e3c1790132004c00a876110ee139c3f187828ec30c946f3899c813305e426884cf09ce1fdc04c864d0256361c3b08de682df15cc2ad87c71b0d02660bc803309ce1fdc38d84bb14522b1452c8a271586263c095809909a2133c34183251bce361c43b87530c7205bc006806b178e158a3fbc1790256134426785490fda08f46c388770ea6225444987f7102f13ec0c847f78066139c28786bf00be18f452b8a5d14b22b0c54c8ac513e2293451689c70c9212dc0a581470a42149c0d880b101520a740f180630fc30f1414c47c786aa379a3d6c92d138d1e8603582c70535066e0cd8aac8f0700cc38d889709751dfe55b8a2a8eef199c2fd476785961eda3b0c3250d0700cc38d86538296189e25d84258b1e272a1acc0010295061646283b682f302640c28f5706aa05e20d3c6b501b6069c0ff41d38fea24920bcc17909a2133c1ac8d870ea62f1c26784d103a60d6626784d10ec205e40c284d309561524273870b0e021c443f687f706b2213c48b87c1084a13f40c0871b0d8a1a0c31388cf0a4a1da43248511150d189e313853b0ca51a0e73a85270ac315845144511958a2922212c9170f821acc43f86bf084a1ba471087510fbe0ba467782cb0d05109634784250ea21a4428844258d221092341c5670cb63df434146279d7e078c3cc86270159194e359851516aa194c2c94359899e21bc1ac864c8d073d1c33f83a1038a06ba2b0cac5149216821e9cf01018d0d66267886f0ea62f1c0bc41ad81e6090a0bcc1851eae026426884cf0b6a16b42db85610aba13dc23487610d06008c0bc87f706b20f4c1998fb911e619fc0d381ad08d50f4e1e9886e86b313dc3f687f70fc61c04385884f122e21fc1ac87bb119e0b847164179899e13442558099030a16b42dc84f708d21d8434180230aba13e47ab8f531b0e245c3b381791d7e02b415981e3097e136a3b0c7f512363d4a341c4cf09a6134404c81850b5a16e42b1856109ee11a42ae84f90d063d4c6c389170ec21d9e1a3833d11651d8626784d309a202640c285ad0b72158c2b084690aba1a0c7a989171b0e3d5c0ad81790ebf3afc054417989ee13e42b185b90b6a1d7c3b08e0d090e05e4206476181ea1b0c5b482fb16b51d7e27b85630b7216d4222845d08b60b2c3a380f50d862d42341c15b0d051c0e1c886d185960a6a341c7110e1612ac01481291efa010c0eb80a900623a94032849d801a125624a8a2688d30d547ab418589a2134c26784ab030a1dd46f389791b4a3ba47a98d87174e23143a9838908d222cc48b868302c23aba234c185099e13446f381d2869b3c8c51342f9895600e45958eaf0a3a15c20c2c09909a2134c26784ab09ce11a40988355069a13dc24e891b030a0e5c3688d870e161c0438887e30fda39ac18488d10e3628045028ac515322a4c5168a8b1cea39bc01c870305f200a409983b48e0700e43fb87c1123624142a487b505860b2c03684670ace03547a381d50a7602a2368c87711261f9c19188d10e363d24184418588d20d3427b809906aa133c2688131093a1f0427e844f088a1aec0c281810c8e204c3628c8d19da0a2c6c0449d90de3d4c43b88930fc60c8c468871b1012127455246cd92ae2a9c5628ad48d770bcc3ef434d81320d5423484d1099e12ac2a4834d1b0e21bc38587010e221f8c3fa87ed1cd6234435d85ad0b6e1c0c1c584cf09a211a42a4809906aa0d344378d870fc61fb4385871109561c0473588d10d7616b43fa85b70e061acc366817e8d7721fc48286bf0f8225545698ad715862adc5488aa91dc620221a6c46909a2133c1a683d3871e1aea1a6c6d110ee0d3404c8355026211a4269854909ce2414359891b0d9a1d1c35f87c1072e1d7c4ae895507a20f4c3b38a99140a0c2437c87af15362a4c5348ac5149e27cc2d4876105291d9e54b8a4d13ee1ed42d4876185320b0c16580f300c6039a3afcad315b22b0c54c8a91149a1ed42d482c3059603cc23380e7035a0ed23a3c5b50b723d2c12146d1869a02641aa846909a2133c1c686bb089e11147c38563072e0b2c657816d18190d3604c835508d21344267834d08a221bc1c686ba869b1ad4234834d034216d21a6c09906aa11a435a86cd09a2133c368806102fe089c35d891b08ba0d342d685b70e061fb46c3815d0ebe207c3a3475f929625241e88d188e8f) (q (ReplayFast.packedGroup 6 0x2aa655484ab09a202c43f6809906d6133c35f8abf0d4e1acc76487530b921f0416587df05ae33b255fc6bf0f820b2c2b886650a361ba47508af3164a2abe17482d6955312ac26880b10fda0264021836306d6133c2a484ff09fa224c4458ec9120a1acc48b85710f82146c28a851d0f3e3a84079801501551c9e7648753178e224a182c0b101320d4c26884cf0a92139c393864906092a7e3da8a9315172b144f98a6a8c931ef416687ed0a92149438c8649111e3b2448287b510422a52324c6bf126a1924541ca9b14e729a452743058fda1c840358399025e27cc4fa8ac5156e2a4c5018935111e23a4764882d120a0c7473486f9060929b638c88230c9129ae1cc87a093b7223c764472781621fb426884cf0956152427388931d92241435982cd0ae219e433d851b0a2a147449287270a4a1c643de87b5152a2a6c5488ab714d22b0c5158a4f150a12e42d2876f005603cc4b1c29d01551c9e166872111d23a841cc83b70f3a091c5228aea82f3239c3cd40b18132134c255854909ce05e405885ad0b72158c27d871b0e4e379c1b3804303da0b344ed803100ca258c25d49db83da010c314803913b5293615982ad06c1291617182da8e4f1c6c27d84e70e4e29141a985fd12ee0722393c71b09ce1c9c522c0310976289c561898f0c0704c430149fb8fce0c8c78549f791923cd474247278fce139c1a985fd0e3613e427d8039015a02a414e806300460b2c14b89f5156e280c5158e5f000a40fc18581e305660e64393836b06c625aa4f8c0431ffd27ae0b889bb93ae2a644dd8f0e93bf018c7fe49db8eea36947578063058e031c4db8ac513e61e841c883951baa384a4eac7e7060e0c2c18e83230722121c20649cd87223e34185496b917225aa4dac0691e3d26ae56289a3936e03024cec9f521160c2a4bfc26d04fa0db2012c0251efa1fd47e2497d92363cca4bbc381032525d602180651eba1cf24b9c1b1131125be03680aa92db2624053852101e6168a4b5c2ad05110ad615782b50511122e38b87e70726235c245830492cb1a24375442180d204ba06cce85130902c64b287510ea60a14139828701b21c6c0bc809906a6139c0c984210fce04c41b689171d0e26147db88c9046a08fc058830706160c7419183911d0a0814292829d1fd225a65158ab712cf2a243b940b18fce1c6c5028a091532287c5168aaf1fd239dc40785210a4a3a6c058832303c510864b2828702f20a140c887530132134426984cf09ce379c1b38ec90d660be41c48a27158627c42104965978e05e24b1c0c71f36289a210c7751b4a0b240348e73053637541c88e1281b305e404c84d1099e10846f3836701b21acc49286670cea17e24b0c6b31d56230e4618924884305e435f887f0e3602641a9854909ce1f9c210832300c218f42878a5d14b21d4454c8ac5149a28b455386491fd239dc403852103c623243cd41798c9a05e2288c0f7145214442d2483b807220ea4a0c8cf0ed10e2638d8388927711dc21a4935859a1f0448587b491e700e475743899cea3a5c17c41798e3613dc04c835309a2134c267854909ce05e41c48de706ce3b2448286b311e2159c16488f31cea01a45138ac3152227c43da8e73052e1ee43e087bd1d0a0a743cd892d8d1e3bba479c2c9120a1dd438d84ab165601b40198029097604e409d8a2715862a444f887b50f721f043de89110cfe14ec477879b053a02340f148f18eea010c0f6806b058e031c4dc89bb156e2a644cb8a1b087e0e441ca87f71c263754465c03318051fde0948da5006600321c4c1790e3613dc04c835309a2134c26784ab09ce17f43f383891196159c2b4813111e600843fb81310fce17f438d8399125e0b24478830b120a28147648a990fea27dc5168887052a12e414e8521131123ce098839911e20c2c4828a051d922a6438889f70052018c09748f182620e64164830b14022b1450b8783087d06160c28aea91971f9c1a985491195236e1c0836c919707b40218131073201ac163830b018e3bfc50048b986860acc12a48b5958a225e4db888d818e206e0f38180892b00c473a84950c050e2626784d11066026409887e709ce0d4c2fe817909fa13fc27b85490712206c021888d1d7e072419180f903ce0c1c5008ac5136e01ac05f488d86c60dac44685710cf6145428e80a913120bb414482b3056e093c1cb8323076a1ef43ed8d04911b1a9c35a86b3111a060409281e705ea0bc47db87c10d8a3122446c8390302079c59f8b330d8a086459d844106660e5c59c483981f2060240dc54901320d4c27b8389099e1344419813106c60dac27385fd02f213f427f84d30956159c2b4806d103603cc41c8887014e222e15882b70511221e0e181d5109f17b433f4839899e1344419817909ee134c255852510723afc0ea890111ae3df429e8b21005120e616980a8903701b43f385fd103614842928ecd107220dc5238ac313fe0c2c1cb883b9d7e078c4c448399066245c7648711005217cc7be48378f821b142d448338fea246c764481b8fce17f440d8323060e28045628a490b4a168c3dc87c10f7a1ae448b8ec90dfe1c443fa88ef1efa00a240dc71b1036208e5258821956e28ac25a481b8b4a168c3dc87c10d72245c1998fb6871304c43f384e70bfa1c6c2938e75144e28a45158ac3158a2adc4ff8a49135a) (ReplayFast.packedGroup 6 0x2a747344b3b82ba20b257ac2cb0df6030c77f8a7a830b0b241cc818515e92ce601984bb144e2b0c4c789328e231c4471d806f00512cce18e8b21853a341a583c399133a1e8257ec6c10dd63542575c7f30eea1e841c88395066a384a574c7750fe625e2572c0f91ca52b8e00084b895bb03e4567c1e7017d0656030850f050a0652565c39711cd2b1e39088f50a761e7254fc8e7105928b671d871293c3239c3cb499b80ca1fa4098804306b6180c4c9898f13362b145618a99136e26a450280c1010e0a2c185497f92fe143c778828306e125fe139828506e125862fb867e927f0c7410247ef8fde231a0e1c1c303aa19fa499c06b119524c63ba831d064e0e7c76d484f8be6213a457c77507561fec18d43db8e36149c01880f700ca39d45148a2b145a2b1455b8a99149226b455585a3010a021c40688070d7e1b040d8829d063a0f6c464849b1751207612b82db0eb709f41b94727839a2ea22ccc1b301090dae0f68f0e860b21ec3058d550ea6166445740b186663a14731409989a2133c255854901320d4c05887ed060a16d42d685b90b6e158c27d84f90aba13dc1b58960891f3bfc063436b89ce0dac1a98727157e20cc247459791da126c4c6448f859a01ac1cc812f13e627d45628ab71526285c5018a2b1cd210dc21f8e810df211cc0f281eb0616090c09681c886d71c9c4bf87bb0e321fb4165848f10ae0dac29689e0891f3b242308cf319ce18b4676436b859601ac1b1836b0f761fb442b89e10b2e1d6c392881d051224cc3618931127e123c6db493399da388c22389331b5d165e1658cf705ae0b8c2cb475b8f761d6c361893110460a74152858690470a5c7e6876c8eb71eec6768b25088e1c4c6d7875b1266208a4f0cdff1bea335449f84471b3125fe3dd82cd10662a7a393c7ed06a61c9c4b0c367106623c2393c2cb00d60d4c4b08833073204bc39389f3111e23a4562898d142e34924b0c06b06d60d8c098804312c200c40068997156e27d44da82b502f1258602182cb00d6222c0bc80ad072e1b444f989f5158a2adc4db8997018e232c0f381c88e4f20cc1cc812f13e627d45628ab71526285c50187b7086e10fc37c847308ee11e40f2830b048604b4706430589ce1c9c3de83051d0219265158ab715122e7a182c7270e3214943de84cf09a202c404c830506ce20cc3f684d30a92139c324888f1d921acc17c80330972289c5618a9105921ed2324c7270e32149404c830506ce02c426884d3099e152427389610c923f2c2b48a4b05f22adc0198e3492c31c9c3eb85250f7a133c26880b101320c141b388330fda152427388931d921acc49286670cf222ec29e8dfb1bfa0b244a18ace8e4f026418283670162134426784ab09ce1c8416487270a4e00c44b0888f11d22cb419a8e73069a12da4b0c8330fda15243e08961159e3b2435f88928e4f152404c8353060a02c43f684cf09a20d9c41984ab11e215a43ba872109a60be40368727111e23a4596830f0052016c314864e8e4f026418280b10fda133c268836709561c844b0872687ab0f543ef4305860a00c429384cf09a202c44bf8abf0f821524273864f0d7e16845258ab7145612da4bfc30501621344267854909ce20cc4bf49db80d20b240978f390f6925fe034812f13e627d45628ab7152628ac73486f51ce920ce3f689051216276a2c9ca2709b72b0c54843058162026426884d3099e152418285670b2625fc26d4823917a388a26dcabf09ce149438c84db10463f2a26dc36306d601b43f684ab09fe13f44498ec91066118c23080e702120a24122872509b525fe4f084cf0162223c4bf83050b261ef42b3854909ce149438c85c9158e37ec6f8862d0ac3158425a45c98ea217243ed49e192fe0c142c985690ace1afc3eb890b0f7a14944f08dff1e0e38924bfc3050b26159c4bf8ac78d1e14f2554c29d014d25fe267809901620c142b385690b2613f444987ed09a23b244f0891112fe14943de8aa90d720b241cc8cd51afa186417283af11da2632554c6471be925fe4bf87da949f17c44ffc5eb0cfd278629287bd0fae249433388c50a7a0e646be4593860a02c404c84d109a6133c2a4859313c2133c26880b101320d8c03687ed09a63e1c764846308c2039c02f81931c2d27860988abf06c60dac390806d0fda0d4c27384ff09fa224c4458ec908c6118407380f31c2e042441b8289148e091401d825515860c741a289ff072e0c0a2c9c09901621c84273854906a60c1425584d10fda0b241cc84cf0ad22aa4527888f11d220b41be831d1d922444036856709a6278456385210a762b2c140861915ba1c3c2c98033025a12dc713830295bb0e643908ea10f2e2bac1d781e2959f1ed454185a09597026426884cf1de20db2563c72107761e6c38782b703c60d2c01c85f7004a00a2527c90b0f821afc3da8a9b15262a5c5348ac51532293c4f98a1b0b4216a414a843f086e14840798211053a11dc2c34aa989561fb41cc872109ce13f44498ec9120a2aa4474882d0bea0c74019812d060628045028ac515322a4c5168e991cd12aa63e080bb124a3a844628b0715d629b617487de860b02c426884cf0a92139c1828abf15522b1c35f852514d92b1e26784d101622afc55487d70f821fb404c88930a4a3b2435984610ae214541658cd4957f1fb444789171d91)))) (q (q (ReplayFast.packedGroup 6 0x280c2d08e6f120a228c35c88c90dfe261c17987da89a31f94247c71b07b724343958d1716c239a213dc0f915e9065613d848f032a026443d87e50162134c2a484e707b617fc17c86610cd617e20cac099091e182c13d80b109a2133c255872102be146c2b886b50d66266c13d84ab0e4202c4268815f0a3615c435986a705960264247860b099e15243fb88df032a294246fc7f30eea0cec4bc8f431c26114c2208ce5193632f435f83d111d233a2247c27b0162026426884ab09ce123c38d8b39116b1c6c3f280430a9201ac1658d17116a29ea247c5490e421fcc0af851b0ae21a9c359848f121a0d74478448f859601ac02185f50066123c60147f7859601ac0218da50fee123e528899303ce123a3fdc9b7018d1f3e5498069158a27cc14d47118eae1fec1d588df0713244c463427b8ad2159c058809909a2134c273827b15fa0d7473d871107111bbe18e8b2c89ff0cbc0c8438989561c840af875709fe13f41c485f114590e262f8806d0e42057c3ab89ff0dde09340fd81bf075206ba13dc0990e56139c3e783890c1609ec73b908f1df91d6e5618ab084f702641c4860b0f9e149c05884cf0eb62f1c347827a8eb702c404c83890c161f3c29384cf1dde2f1c13dc721050209ec3a987511be621f44748b2d0f360aec19a43898f9e15a42b380b101321cac26884d30956139c27f83890a4e1c840af87570be23bbc516890d059224a466c8d4d0c32095c3ad4b5f9362022a516c775049a27fc516807306760ce401f80288f9f15a42b380b101321344269854909ce0be45af87110f9d2d8e14281908f9f12ac27f84fd0f9d2d7e2b48afd8e560e263f2871b07122bee3678a268f9f01b4395872102be1d5c3e78e1715f624341648e69152e2a6450d85f11c2e01b43ba824d13fe00a40f881bf063206bc21b83a508e611dc744824295f707d407382d1059e38642f88a2d8fe61dd412689ff0752384a3e7c72102be1d5c03687750e561f3c12686ef0052243416481e91cd20c6450ac43f1357420c54b47cf8cd23192377c72102be1d5c3f9806d0eea09344ff802903f60ea401d86ef063606bc15c8093013e0b3c3e740b18132139c098835b12fe02c24cdc90d03da311a4ccce171c9525fe3de87e90e56149438c89991bee00c40198a7914fe2b0c54c8a85140a39bc3b783070616232414e83d9063a0e4475f8d0692eb079c4ba492d81ee149c018899a903300344c982cb13551b6624381c1074210322fec32103720512058c0b101320d6c26884cf0a4e193c305897f125a3512238c6d903a2090a182c9b5072e26720d5cac3142902c604c835b09a2134c26784ab0162159c2b481ab0c1625fc57d830508e217f4388c06103220a1428745fd9c2e1c84036803903923b3401480a70a761e040998a2c88e31b0457e86871aa106ae058806d01322d7c1ad81310fd21cac26984e709fe13f40d58e1703ea039c16182d1059e1c442fe871b0072072423880a68e23385c03687e90bea2064388803b16c51c4601987e90156029c29081cd06421c4240cc29d03c60c841cb830720b60a520d5c0b10ad2159c04c8b5f06b604c43f484d10956152427388190e422e6c019879103c606ac009801512da31945638a2c98cb1d5c527496d80da07ec0e38647874206ba1eac27d031506ae04c87e902620d6c27384ab09a62d7c05885670ad22e6c019879103c6152440c88e70e4201b41ea88a30666191c290853b035620b418e8711860e389c25b41ab9c761c440d581c7081d191e0f188e70e4226243ce81d9038e1d5c4ff43d58e4213f403685690132134426984ab09ce25b432383d492db078c036854901aa02ac290896d18c7291c5618a9114051e4619081b50f220c1a5cdc549103217d2501c72b0f8226fe48387ae8ddf1bbc1ea496d8f821b142d0481980da1fa439585fd0e3611c468b803914f629fc5628a9914922814183830b063a0c8c1c88ebf040a25b4362833288e3078c19190090df502c604c8b5f06b604c43f484d1099e2c8c058860b12fe0c145e384cf08e21c8404c87530ea235545cd887d0d4e23a42b8851b0f2d02c604c87e902620d6c5918b5f09a212ac2a484fd016226fc50180150072206435386b314a12d8e0c4828894a30b2c4998c071e22264a40cc7210ae20b2c33c851b0a2a1e643ce871311d2239c40c89070fbe247c19082e91939280e3f4813106b62c8c2a48a5116c6280a591c1e300d60e5c185905b0da129462a4851d140715c416586a70d66301c54a8ab7132e24cc2fa49bf8a9202c41ad84e70bfa0602058c04306b604c439584e701f201ac16580c1137226fc55b8a1f132e280c54e8a51001a1edc3d98837164624143dc80b096bf04c45af4c61890e11b262ec02101cd1d063a08a9c98530c840a74c27815602a414e8cd70399303644580aa980f1cac3db87b3120e1ee44748c019d0e3ee25f0c2cb052d2f7e1cb8bc993ea422c1844bc195862a446914bbf87320edc16c8cb6974b0c740a54b9b97363a1c474898c97371f0443e86bf1c41266639585250e3226646fb47cf89221f3c17b43d58f821b1448383d5164a389448f875711821c4a5b4ce871f6d2d8e390851b0a2a02ac3cc879d022e1f7c4744b61952a29f655b8a7c96bf15245adc3570fd2342c54a8ab714063aea5aad08b14312d164df8a1f167f) (q (ReplayFast.packedGroup 6 0xa7482241618fd2183c1ad884c804b026432780250a0a16b2012c161004a193c1a480990e5a1d34312854909ce026430284c514662b0c513850516722bd438c8e810b6a16e42db8e9b116a00cc40148b5911e1fcc7b3875f1d9a21a41b3849f1f6d1d763ba8ba706360c741c883e68e9b0584012864f06921fcc04c872d0a92139c28287190b7215942af874d119223ac46e88ed12d222d43ae85ee916b01b412682bb006628e23a6c64f013214142af85650b6e16d40b0871915ea2ce40128625111e0d24396854909ce1bfc48b874d0ebb00cc611474d8fe60cec7b385ef0bee20b41b48f690e9a1c94304828905aa09e415282c918ad18960b0864f06920264396854909ce181c2628a33146a2b0c5628a2713e6026427385050e323a042dc8c770ebe1fcc38c8c771b4a1dd419d8e13072241fc3ae430f9c2e02a20b0c02511d21c8432783490fe60264396854909ce14142da85ad0b7216dc2b2855f07761e6c0b08705053a00cc1878605098a28d456289f30c4a223c41686ff066a023448b430f91d21c843f988b5111e08f4416830f14732d8409048b58e5a181c2628a33158627140958b61192e051c009802100d2301a203ca391532275c5198ac3138a1dd4023812b1e12101c0a240258132009432788b50aca178c30f4b6194722a644eb8a33158627143ba804702563c240a5840786a60c745d340258c9e22d42db85b90b5a16d404c872d0a92139c20380990c9e0d2463d88b50abe15942db85b90b5a2d840124c9782562e6a012caf516721fcc7b3802506ce239c4718609121611dc63fc4a1124a36b263dc64f01321cb42a484e70c0e13145198ac314ae337a63bc0330eb931d61a9864491971dd44654c7386ce156a603c1b101512d6e39088e70c9a20b2543cee5001929f65628a8691bf2414485836710dd0d2e3a8834a91970d9c1d4831a8e1b2a54329ca7d0df50d2e46f87de8693301c1a4870d11da0c8427385490132232c2da85ad0b6e193c1a5812d09ce00cc38c86529523272c0a5470d89ce152404c88cb0b6a16b42db864f0692301c1a5872d00661c6438684bb111e289c37f8ac3120a245c5488e68869704b4396872111d21e543cd870b16b60c841cb8c73111e26344168385069531ce3f4860706121314500cec514012d6e5ad888f131a0fec4164b5b8e5a1fa43038b5b098a0ccc51c898d1f722a6443b89051572210a603c3490c9e232c2af85650b6e16e42d6809909ce058460388c911ba23b44b4806d0bde0aea4b4c7191d0214b41548968980f0d24273854901321cb432788cb0b5a16e42db85650abe058438c870d111e16d437f89110bde17dc33f8073057600c4387c60913291c363038df71f6613120b0cb390e4223a43ca879b0e161c3438787570bde17dc33f8f7d02c10d2632788cb0b6e16e42d685b501321cb42a484e70692101e3dd8c07080d31c60f8824298df071c0544c65829612a62548a32980f1cb401987191845101e04c854909ce2bd438c8407180e234c3af803118471824401475f80da00e43af4407919228bc036803912de02a46118406945f1c64740852d145e38fc3b54c23807225bc76688130d8611ec6d74c079bfa388c29686c3180700e476643498692193c5b0c09915ea2d825e0c0610a152e6e023869d02412d8603081908697093c1a54af585060a14285434989ce152404c864f15ea232c2af85650b6e16e42d685ef0bee009447188e70cfe01cc15d8549024228d456289f313690aee01c81c30151009659c85f70bde1c843f687950f361c14386870f0eae009433f816180e605843a9850b00b2016c01441618e42282c4168f2b0692058415d80a8967309fc140850a95fb00cc78a4af58e5a1fa443e89070c0e210c76a84c495630e4c53dc355060529e61a5824f04a625ba443c039110e02a2528c1b51d1d28265048dcb099128b648387190f7637dc5b087ae8f2304b43c84a2b8d4e15ac50ac6650dd1266e26d8a8492f31d34399871291e315ac33c892491bf09fc28445fd805e17f2465c64f116b141404c4747920a261a0cac8e911461bfa058c1e302f102662738099016213dc0ca871b10f61f943058d17212229ea301c38f0321144637b84ba84cb01ac165829b052e0e5c14e8264832b02c427b85630b6e16b42da80990a92139c3058195099e1c6459c80b10a9202642b184f70b5a16dc0ca87f30eea1cac73d8da5067625e470983910a2224340f682cd142a1eda288c0b109ee13ec220845512ee1d1a267c72b00d60b2c26788cb13262b1454989d318461edc5ba890514a1133e165806b0fe61dd4021872b1b4a0cec70983910da227cc5628a93136e308c0638f1903ce301a0cac72b0fd204c41ad8195158a264c5008a7b06160be426787191bed133e591839702f10be60188602832b0d6c098860b008640ba058c1950132133c05882f90c161442335c1e508d514463de85250b9237c427ec5150a7a19842b842f98162065404c854909ce13f4292871905f222d401984b91782289a269c5250a223a0217cc7190a4a19ac25a40b18162026430581950f7a133c29285c905a637c2058c569032a02c404c84d30a92139c27e871905f2289c33587f795861f9453c8d1685f31c642928e81097200cc17c466b8a4a1ef43958a27145228ac5618ac5156e2a445248a891cb6) (ReplayFast.packedGroup 6 0x234423d895714be2b6a731c0f31c8d394e298851e9c973fdc0ba4e4785963cdc03589b70179390e3298e4193ea0a5a71fcf37156509ee0f3872b0aa209ea71dc5251fb52c462a584e9162138e652a8a189c6b01b46ed4e3389d61ef42a585250d823b7a716c2c303ca03b2713cf910999384e46b87e50e62183c70988790f76241c23d884312ae295456b4e138dc237f62ea85db0a421ee43b58dfb8d9e2a12481ce6d0dc2174a47dc9030cce23ea6e0c6e10bb51a562928dc111ae375c34a853d0cf224026fbc2a50ed937ce1c083729b973e740ba49a586c22e9a0a7c7e70646053a2dcc0250132139c2dc89a5008e372a2ccc0fb0b31372e01880691a8b1c6c540c4bb1502289a05fc06501ea02fa567c5f108aa2e9a561c06501ea2b3a4d2c09909ce15243968ac31a8a26942dc8db19de636b66f38da500d2354c7af8dd505923d842f84d5380d20a8c6a94d858e5a27ba6b4c0650182359607a81809ac7020414b4ac98fce0c8c5644d5995f63a026a8ca35144a12ea692c13106b60c1a387ca0d07bd16e6012871b0132139c32785b900661c3a54ccd1320fd16e654c8d450072026432785050b5a16e401284e70a921cb44d28d510002132451a8ef3141e35646928d5f9d7e0be26acc03900da25bc3af80a9053a235c5814cd78e62181c43d8cd69533026432785051532351401c85ad0b72139c2a4872d134a35440008003099228d47798d5512de355e68984929aab0a746a9cd130531354604c864f004a1c6c273870e934b026432780250e36139c2a487e5134a00045624d478fce40826a2c0250fce026438d84e70a9234d60238ac495333afc0f18a989a671824398835b1df934ae3e28e4e9a5304ac6024d25804a235c01c809909ce15bc68885b90b5a28d41528ef3141e0be4581cda51bce06c458181c89a473c3c780829296071d7453f847506cd2b8624f847503d22c0c57081a904052a8655084c89a270e441ca8acd86ce3ba2564c8d110112b163968f9109912b0e51a8be695831bec5024a098262011c5048308956f243455a40bf83d602fa4c9c0450c1e264a55ac35d10992a9e00084ba954328d451284b4953316e42d680ac952f183c51a84d8950304ac4c74a7f87ca0fa453ac391063a17c2534c527096d299e1c887a1073d287e0f68cfe943b287c50e4a13943e284a006ca69001927a653489e8947729a451d46fb95321bea35eca990d79299654c8a96932f2adc4cb4a5b956e296a4e4cab71391295655b8ab494a72b146894a29958a2a9a512cac51451283e5628a0e938f2b144e3498f9586263a289cac30a25270e51289c28cbf29d432f4269954209a24e0caa11381267e560899e94832b0452049dd95922772521cacd14a91bee53f86fa93df2a0437d465f94ce197a4f6ca650cbd178652985e08a27290c289426993de09a24cfc9ed04d100364cf800c932f265c006498f931e0032690c29d03c601a414b4d1d8e6e098626f809904c125ae01c896a8cbb197411344118f7610424e6c9cd073d2b9e3188ae681df0d74077497581ea25d25cec12d17392ef63028bbc93a300cc4e84d198256051a64ecc9d131928de51b889284cb1cac13243498692078a0b7c35302dd2bae5358aea93bf277c03641418f7a050268bc5511a4532960238ca499431c846504aa38fe62a8a499c72b12650586398816091bf241c46f4c6f80de31ba682c131156122e601e88b892630c9449849358aa224d24a0c717128120ce4868832830b06143ba43b98eea0ee21e5c775079502be01880ae9a0304cc71c437d8c1e3a42186c37d061920be255882e826b04d41cf4cff808e39c267ec4ef1ced33ce0228efa919704e4465431b8eea0c6a677c7751db50c563ba8314974f1dd45d34b2b80722caa674ceeb01312fee1aa8eac86330e6418c44e38eea3b0226fc4ab09c509862558bfa84ab12ac26f4245848a0952123c24704c1147e256851e89c312ac27045f18eea384a26ec4ab09b917ae19a87f30eea20b42f885eb11ca19fc12683a51c2533963ba8e13174e0e441a9843699bf149438c80330971335e7cb84c8997b148425b4caf8cc2150a653c7b90dfd3296098835b1947183c0bb4ca191ce107264fc2a500d6411264ecdb71b6625346dd4c9b88ee10da63dc67f00de0aea62bc29d036202b2614c6ad0d663b22611c7531161301e07a808296c304b46144aa3866a2d6a531c909108923d647188f50cfd2946023812b0d3a132251cc5050c9d28de43b88a31212211a519c12b1edd26be54c89ae93e706dc07d8088916b011c78444cfa0fe12e2058c2a5039900962738099004a01143968549099e1c6445a80b08fd7197c3f58a6315822a8a4c9c1ed1e0924ce3dd89be8163139c04c80251a2202c451a8ac513e6212e3f98da50eea0cec7098391092516de0f38174899f139c04c80251a2228d45628993126602c43f98f6709ce02640128d11146e2adc4dc856f0b6a01142a4806b0bea133c8068366899f181c267426590fa241c42540b181320094022872d0a92139c0588719116a009404c856f0b5a16e42738d11146a2b144f980b114662b0c5138e8104c90be605480ad00c60a745f040b1813200942b785ad0b6e139c6888a35158a264c4f982f900d602c41cb86d0916b00cc5fa4803825a29423a6c7bb0f5d18960d881488693))) (q (q (ReplayFast.packedGroup 6 0x15459581ed10260dcc39b84dd0c0a05d44eb906114cd204e12f805109c11a5639b84e085c3418414d427b9b4a04d43f9833b0be20e44574835300aa2cac13d869506cd09ee1708da5026a0cec0e4805516561fcc2f883910bea2ba430582cb04f6204c0f281ed09de110408c8493048627d435c86e714b621f431b48139b4a1fcc19d85f115d209ec0f6844108a632e45d883cf193109ee6d287f3067617c41c88ae906a609ec0ba42e180aa04d457485f505c21cdc270804b12ed0b8602a8b2b026a17d43058da50fe60cec2f8839115d20d4c2db827b9cce275a02ac13515d20d4c2fa84eb0e5a01543048047099628d451e8ef3144a3d540bb8005096e14844258c0280ab1cb409a85f509d62ba41a9805506ce182402381e909963e7c0ba4055826a17d42758ae906a6182c3988055008a132c51e8f550b6d015609a85f50c1613ac2f78ae900da188c58a88f30702015209acda50e3609ec09a8de705c23d5c6ea8f5f06a617c41648391093e2cac34ac73709ba18fe0f6806b0da218146e5449f89d61cb43048047099628d47798a251ec612ea170c1350ec609ec01c82e116561cdc26e84e1127a187430d80190096014433386650d1e1a4c4c482bb05da064c08c84ef0aa20b2c16b8cca85c309ec38d84eb0e5a0b8424f88d70d2a13ac60185210c12011c762449f85c2072413d84eb007218fc1658d11093e28d429c81191de60be231fc71b00da300c290853916221b4c02088f285c309ec27581350ec618fc46b82e10d2b155c6eb86910bf219d4480463f84f613ac09a863f1a2228d47798d568c7f04d43b1827b05c22344396827b09d604d438d8609008e3b146aa85211ca21a52257c99115190b8627582e100da015447942e1895e0b8458e413584f61c6c3f2887b0c161cac09a88fb039218fc5958aa710252a8629085d490271c6c55088130a72237e08c80ac902713bc2a88dcf17ae32042f183dd0bf21a446eb463f84f6182c09a872b10f61f9438d84eb11be18fc40988d7100d04d639587e50e3636946ea81351e6e33bc55983531df92b6e31c804714ae3ebc26541358e561c6c3f286a106de1b3c5138f3715660e441cf8135092624341ed84bb165613047f348fb8e5609ec43d87e50e3623ec553c8d71f1d23ee13d88130c162b6a46fc4eb0aae011466b48138e5609ec43d87e50e362cac27586070c7e201c4688edb1ca214e434ace6d0bad18fe5528aab1f5e163c55384ca84f709ec0c0449f8aae1cb4022871b09d21b4c6888bf50a4228d451e80031de6402c17c841581e6030213dc41504f63a3c2ab849f1eae3d7c1b482cd11bd127e31f841504f63a3c2ab87630e361a5446b849f11f611ec6d384a31c39127e74785570ec617b42f98e630236204c0f58475093e081c61748138ae6379c1b38813122e14c4038886d0e0a147a731c6e11d1e155c39685ed0be617542ed85210a621ee43b58813150a0b346d4c4db0f6518fe20a827b1d1e155c165863f1eae3d7c1b488df83d6081c16e8c148c7f1054165827b1d1e155c3b185ed0be6398c29c890311a211ec31f820b1b4e23dc337867911763dcc4858da88c7f17542eb86b90c7e19543dc88df0f6a256c56cca6515b1398e02281e71d491b3637185d4840f081c33881dc84f70604395827b0fca105438d86cd166a010c0f388ad1e6e391c36789d301e6289c39e85d5000a256629084bc8d9b25643f2871b11ae398c43c89070f7611ec36688069cc71c6c20a827b12b21cac3f281e70086235c3708e631bf90cb6196833705112566395827b0fca105438d85391542240c43c890712b23afc056804303ce398a4acc8d108f6201c5148ad512ae25643dc86b90ba53b9679b89d29c2737ec7f6427b84f60602550c2cb053a01ac721427b8fca105438d827a8f9b104c26e4415882a0602369c72d0a9613a455044159c261d8c59580471bce01b42f685f30e3600e46aa8e510da63afc7ab8f5f0ebe029c1b484130306194429882ad056610547b482d51d921adc07646d38e36384c59580471aaa39443b186d311ae1f3423d88fb1c3a07a448584a3186e36fc35b82031cd719f44924e1d9bce36941b38ee9174e0e4418e82a51c362b861f08a13151d1f3602385ed0be6369437085db0baa1ee429085310ed62a145448ff70efe15dc002881303d205743e6481386ce156c30b8f728da71c6c7098b2b008e3554728876300da17b42f980390eea14e4481896f015217542eb88d108f6204c3bd82b11e5618fc32a86d30f161e1c684851f1a26237c7b98ae11cd636fa6aacde716561cb403680391b4a152c2748b1109922fd44798a3500063bcc51284b50a42149441d8d5512de26240678f2b18762e9c0f483669c2706043f28b2b0e5a01b438d80391db639447098ebf0ebe029c59a85210a720a742ed87b90ca6360a709c71b16561f9476d8e510c1e00e47098539120625bc2ea85d710f2234431f86550f16387276dc54b09d234d2766c58f15561dfc54488d71cfa203a3b1cde71b4a0cb43b18ba69d8b12d4760cbd909953aee29c883a9d5b14847f44e8f8e6e3a3a752c55709d23c3474ccf7b1a213a463e487549d1f0c5c26e469589d2153434a4e718a72175a733d0610925399608c8e8295b7010c43d87e50e361cac13d81e70a72398c2ea85d70d721ee47368637120e) (ReplayFast.packedGroup 6 0x15415380690e2e390c3e688fb09c51f3642587070f99390e39582c91c8529d67788a8515123c8c3be829914ea202249dc29300aa0a9c034871710961d8c747873709c20104025804f12760b1c0f6829713f23c8c0c98f1b150a3c3c05e8f730aa203cc37385db0baa1ee4290876e9277212c747829306ce3c447af45d38f722ec21ddcab90b1e12da149c93b05261cac6d2833b0fe617c41c8805500622ba41a9872100d23e343058f971e860ea41d582a3053227d452a877f04ca23a441688770bde17dc42486f7097a14842938e6d0776174c3ac86d50cfd3e5e390890d05920a6c4fa8a5504ca211c474887710593e3614985f492773694149833b0fe617c41c88ae906a6212c02a87371e420d9c26e84e11b5a0b2442e804f1de6282c0f68a1712753e1e0ae85f09df3021c6e5cf25052d302e743824290c73e6c4d4431390ee211a149c2930fca1c6c189805500d20a8c431887b0e561b3c3298aa513ea203440383c7878e0a62431c31300aa0a8c03482930fca1c6c018884b1b4a1cac79b86cf0ca62acc51389f505320a5c1c882cb009e138412a87070c0a0c6c1a9884910f2218c480c5270979218e4808cb9036e044a149c05510961cdc270804f00ca010426e8e8f1bce1c6c01883131b4a0a8c68982931b5a0b2c4fa89f91e461dfc4cb8f1b141a33f425e852110c6058c05e80f300fe175c3ae88d11cd9218e38d884b1d1e015401883130e6e13840258051009e36946f384dd1a260a4c5d38dad13ea1dfc25e852119fa3d6c30d86050b6e17e434385d50ba6047c3e5832c85270a8c032860506a60d9c16381ed1b960a4a3d5c36f15790c4e431871b0f56182c3f2872b1e6e2acc77e8fe706a6243418947ab8e3636944258dd500aa379c39b8f571ebe0da42f884dd09c20e9430e886910ba013c10482c703da36b416e89f51842305460e8c0b10021eac32948638e36212c74787e5115a37546d288630c0a137412a87070e52013c27185f11e6e0b2c0f6890d072233be50b843e90c7212c43187290f99218e02a80690e36212c74787e5115a37544bb8f370ca6138c1cf8ab313ea1c1c42484e110f2013c742833305963be4205485b83ce03d405e484b80aa36944318dd510961fcc2f8885b1e8e27d43bf8f670be9216e02a886310961fcc0188ae906a63d0c50588770bea13ac42d87310c1633bc5138a57097612dc31986f70a42149c35c88490ba62ae47c1c7b91e6b29946f0c2c906c933be3ad890d108d216e42e885b10ae18244198de0909701544258f351b4a218c6ea8cef144e3d9a7bfc71710fe233c4034f7b8226090a7b9c717119e1eec3b64f6789d63a02677cf230eb63d1c67785f106a6379c3988f618c163bf27a3c39100d240f279acf470fca1cc44258f3500a93d7684788449e6b1c5c36789a9144e3cd27a3c84b10c6375402a8da51bce17c41c88069054e0a644fa89f91e461dfc4d88f35950a0a9c0348717006214b47098b9f010e1dcc3dc80f3119e3702425c05510963d1c018871b09d63cd425d4f4780aa218c6d28dd51096379c2f880691eae011c1c883531ebe00c438d8f471eba36b416489f51de6265c50b8165087e10d448584730ae63a143708e6d13193d7602a8f5706a63d7c6d689f51eb63d260c081e902e93d1e02a84e91cea3cd65138f231b592d7e2a583da909701545af884a9e672ea4793c4730869212e38d87e50e62218c456860f109621e471f88489df707a423c843c9dcf07a423c84389097015443188ad109613a430780690e3600c43f2873112063a147368cb90a4203cc773870b0e021e5c14e80870d9e26a2773c71b0fca138c4bbce3f156d218e4bb8ee700aa379c19d85f509d618246d285f10722011c01882a31df6289c25d86f510c63b1c2654f218e42223c78fc8e916593c563be88109e231c5c02a82a911ae36946f38ba7063a354c4fa8f230efa2834542875d1fda1db40db85210a521ee42e986e710fe2042785c6e30bb5147e297851e9e13389c4d64f05944e12ea77fc1ed01793b9e4bb80551dce00c438d84eb09763bec5134ee792ee015438d8ee71deb235c2968fed1f9a354a773c0551dce25dc6898eeb1de93bee7918d529deb1c6c01882a300d23bec2748ef49df70a8c034808d13f23c8c4d88a0d0116148448188d108ee0f9277ac0310a4e3ad473a4ee780aa25dc6a98f23150a1c6c77388d71de314b47f64ee780aa1c6c4bb8d5313ea1dfc70980311b4a379c1b38ee71dd706dc0c04ee7854601a44fc8f2313622834045875d0a4223444814edb8cde19c41d949779b4a25dc19d87f30be20e4402a8731008e183c76d84eb099628d477980691db13b6e4bb85f49cc701a4793808a92ef01545af89770301389e3bf84bc9c3b0b343da4e1389d239d26abc71b097a42b44074d55920e210a47dc71b11f5335e2ab8e2696bf182c5af4cb98dc2326673685da985f0dbc3504bb18a42175a4bbc0550c1e25dc5afc87b00621c6c2758b1da12a12ea4bbc60f00aa06dc3f2873100621c6c76d897712023cdc43c89071566210a4bbc7310fca1c6c02a88fb91ae23ea480c90300d20a8c2908b5f13dd23ee2968e12909700c430780470fca1cc42658a351da6289455c8ee70e363a0473a84b904f7148448141358e363cda02acda5026a2ba419d87f306a617c413d8f430702)) (q (ReplayFast.packedGroup 6 0x3cc14e8328882b03642f08123067a1cdc270804f0aa20b2c03580550262010400c8e8f04d23afc01c852100f613cc4cb829d1372105405348838e1a1eca19ec0d90bc21c5c02a87e70e560cf443ac70d1a2d0cf639580d90bc21ef438b8269024601543f385250d9e0cf454288748bc3048c02a87e70e361784134871b01b2048c02a87e711061cdc26e84e1003220ec29d893c9107078c75f80550e563cdc3508a9306de0cf42a8849314d6280c1c88e850666103a19ec0550e561bec5028ebf007212ac027806d09c2095405386fd0e121cec39a86050212041445c8029051204a419e835b12ee0c2c2418391040913ce38b80d9024601543f387bd0ede2a1479182970596013c27087290d9d09a606c812300aa09a44418e8f026213ca441c0d900aa154449642698246013c270872901b201543f3871b0062149c134452383e606ba279c71b09de125206cc12300aa1f9c06c803909e61c5c2918323072e0a94295872b110630bc64f48838956013c728806d09c239746ed87090586037c14a81291791148e02a812301b200e42798ebf139a1cac38b87e706b6148c44149ed82320be2441c0550246036401c84f31d7e27344f687e71106010c165806b0e561c5c3678f370ca61a8454289b713ea087c7e68703052e0be4692829d0a420c744a08333040927b602a812301b200e42798ebf139a1cac38b84ab0fce013c7288f0b00da269c27082551cba376c29085310a6e0ab438287070e121cec30a80df05aa3df4367846508b2231c542894111c1273639b84dd09c2181400c8041009e04c403582cb134602a429b893c934704647e681e7137223ee7ad8172910704c41aa8b0689e7036409180550fce1c6c27985e186460e5c295872b0ab31a8410f8d248a571cdc270804f026201ac5e486d089e714e40f1883b1e16006427086fd0e0a1ca439b87991e6e0b2c3dc8e6d15260e6e48387b081b3015406c87171a8e036402a87e709e61cac1cd438987460e221cdc7170735148e71f8f6089e703641538069024601543f3873709ba1384302804100a2013c09882cb052e27d44fc8f231eb6422c78d8a851d7a3dcc48b833309e60d4c42d88fb05ae3dbc76844f386660a9c03482cb052e27d47ad89cd0b6e05ec47d81e505ae11b2278c52d00622a1c51884bc873b00c44cb439b8a5a00c4134c6cf10d5036603480550fce1c6c018826901b20c7e098835b060903663f3813106b60a843958f3713de2acc006804106fa2124426887710f22414736833301b10a8675e829f940a4184097426980621c6c034812300aa1f9c747873709ba13843028041009e04c4529898f132e1af400689b7144e2a944fa8a050bc212f425d8ebd0a56148c27884f3136a0b2c249870313de0a5c1ce839b0e5e0a74150829f0102030405e855903ce27b4706848704d2103c18f88831ed9048e02a87e71f1a1c5c09187310d9e289c4d1871709d22aa629284b493473e3402a87e70e2e048c39886fb140a268c1918d24934701543f38f8d0e2e048c3988f37156634cc5f080550fce3e3438b81230e623cdc5598a930d9e2a1455486e11a6a01ac16589a30aae03cc3d98dc18f72176a69acebf0072394478589a70bb6148414e87b90edd2aa639887e710f20d6c30788488247048c7c6871700aa1f9c27485250e5a152c7cb414f86663f22091cf8d0e2e015409182a51f820e5c0a7412397c23e3438b80550fce048c275872d1a6a1b3c2ab8a271d5a3c2a091cdc115523e3438b80550fce1cb43678a851ee6245c19986e10ae63edc4c387b9024537065f08ebf00723e3438b80550fce0a744d3804500d60b2c2ab872d1e6e2b144d18a9309d603cc3d987b90f7637024d3ce51134d3f36079811903ce02f26a3c9b513ea1df46a34fc98ae6261a7e3c72d0d9d3f16302817a9e1739443af4aa980aa3e3438b87e71e162aa27e1c7b9130934ae4678d2a9c8720845444aa99c8600e402a83991f1a1c5c3f3872d059236147d386a100c601ac191836f1ca23afc55482949f832a946a3414f9e46422414c800b029d201640286389f7b03cc0764f8d9f7a01547c6839706461f9c274872d0a9628227dec0551f1a0c8c3f3871b072e1cb437d86a1140a0dbc18489b50926002c01c85391ca20d244b74fb583d602f27d9c34d09753e9e3968d850df6002c50283089f47148407980ac9347011479b82cb0aae268a7cec55715893e365f0871b00aa1f9c7c684e91f3a01142a68ac49f3b13a4036883b0e5a152c2908f978d9e2b145138ae29f1b3afc0f1872d0a7220ec0568f3700c601b407989b7008a0b2c2ab80c09e23281476984ca9e1713a46c2854b000e2b120ebc1c503ae19fa77ec0f301ea3c2a531c87914c53bc627584ba9c871c6c03480550fce36163968c2f025d2f8602a8af7808e04c403487e70f5700c438d800d1b090a4e37385da80ab0a4c02a87ab14eb36943f9833b0be214b438c80311e8e24ee71389f491f7047c37387d50bb5212e15488d70e2e00c429687730f9b389c54447ab8f5624ec3e6887b10961f941498055054e01a438b8da511ae23ec270870714e923ee43d87e5009e0b2c14b8af713e91eae02a806905260a9c49d87cd1096182c3d5872b09c622b43838efd09c22ae4027906117c11eae395890d05923f9c3d582968f9b24ec39587e50526) (ReplayFast.packedGroup 6 0x152409c34100aa04c406c81371fca00e410f84ab0e6e138426e8019003a181430e861b10262c3c1a98e331a1a2c4438c88d312e6072408c80a90a421da45428f23092525ce3dd88d30086079c361847b0dca275c7fb907313c6386c3b58221053a14844b94d0d826e3f9401c80d909de15443e086bf1ba637443eb86e91e0e3a840ea877b13112c3e40981370e6e137430d861d0c0a1384025801d003212ac1a08055026203643f68fe50072087c5878b110e32343444789171d9e07243738e870232261c054824311d6237429881f30cfd343602181310072234c68681c9023202a42908769200e2a12686c1310b6e079c361847b13ae274c7fb90731e5e278c70d830307ae0882588c043059614e4750806b0eae1d644d182ba961f204c1a084ef0aa234f46bc82cb08a6332a409c055072e087a1a0c055026204dc7f28039043e0eec275872d0c12011c2798a35147a3bcc5128f551ede0e5c5cd88130dee0bf41a08e5101da0b0c7b1829509720a74290896e86833f9409b83bb0e5a036427584f3146a3bcc03680391622152c6bc8b0f1a1a0d047958155005201240c98e1701da1b2c053481380aa3f9409b83bb0c12011c39684eb09e628d47978a3d1eaa087c1cb81311ede3bcc01c8309063a204c72880ed05863cdc14a8719053a14e44b748138e5a036427584f31f5e295c51a8a250c1204dc3f68639133a18d443b87210d7e23a44164301860205da09bc0d9026e17d219ec90d06ae1cac3f48131067a0c2c0278f2f04aa2acc302884c826f015409b8357043e0e4c30587e90e5641ec02a8ab31e5e04c418541378c16015410f8813026d373e1cb84929027010c1ad81310fd23d344ec41378e56015410f813709d60e5c6e7413790263f94728806d007212ac7da804f0e12376c12a802903fa04dc3104dcf86b63c42409c0d90bde3bdc2a884ef0c16373c02a835b0c4634f4409838106e13bde7f2806d0e560364277860b00aa1fa401c821f02620d6c4bf8721072e0c2c7888a071e5e12ac7da804f14be2acc38387091dee212401488e910ee05544164fe581b23f942fa4fff899a3ff676a88429e231fa409880470c1e3c441854ffb83ea03b27fcc4e90a962f9a7fac34d1d013fce35486ec9fcb3f9439684eb043e01544da89f51ef213ca7f2c031043e01547f283bb0262010c032800d13f226d27f8c03109de29a2603c065036e301a18fc7e9063d355643e8d549fcb01543f4831f043f036410f85f4937b01ac16587b3137a031a7f0c4e90a4a3f427ecc4e91fa31b147ee4fcb8f761ec27e4c8c90ed223b27e0c1311ecf010c5434aa9933a2aa425a4ea79d02289c518877f1e4626cc544871900d20a9c2968031173e04bc14c808b0ee61eec1c881b111920ccc206472390fa099436187229c8310345d483911d4d335e1618fbc973704c40bb4aa98a423c2a24ec069006212747b3499d8e3213bc55442a18722103210fc055026203641a382a10e32087c4ce806b0596010c5908ebf17361cb427586090aae335c2798d0d05fe28d477984929737015406c813100d60b2c0218b2100721c6439b84dd09c2181400c80511736268c05480a70a420a7414b89f51eb6265c49681771fa20d4c3dd8e33922e2f8a5cdc2cb09de1ef42a88dd3155e332a590c2a7073a39024cec0d90e320d1c1dd872d09d6011c30484f3146a3ebc5128a7d148e3d9c75f899d1e161484762499d89d61cb438c87bd0a4a152c7198ecb1f96126a10fc0d905421c6402a8131068e1fa4395860b06b625dc79b86cf0d422acc542821f10920994426830b10ee23b419989050722261420687b9173e3afa150c055026203641a388e7054226745908ebf03c6341c5d48391092627d47ad8b9b0c0a182469ac73709b92e6e0218131125a1b942434b2180860b2c035839d137227d442d8493052e383456dc3911641267606c82a10fda282c43b83bb0e5a168e275860915b50eee39b8fb485430364473805502620d1c3f4835b05420eec75f81e31a0e0e44258c99d09250eee02182cb00d60e744dc89f510b6124c6908e0d0722341a150c72b07760a8429c8f0a85430154098806900620a8427580470d3a13ca150c0d900d201541ad860b0fd2013c1508fb504aa1c1c39d87350bc6188450581fd0d5e21dc4248ab90df612c41c885a306e222c469a45a389060e0c23543bb80aa0d6c305872b0fd203644738131068e13bc1dd80391d7e078c03680a71312341c0798e170a420e44360830b140a3cbc7d48ab30b4616ac3d2884c87770364277805506b6182c39587e9026201a4018852707761c1c7da854b17353ed602784e08777282c43b83bb10913e5e00184bc9f1b289c844830a9edb019407a8fb49d5b3414798892d826224b26a3c52d006212f269ac33308d534ce4a087dd1efd327e1c284a0993703cc08c8be183ce030a583ce5112dd28062798a011a0927360f6843e927b181455b492d83da0d540bd48b9958606022f0c90b193514ae30986170cfd13ce02386090995115e38d84eb17e9105638d8ef0824313b4090433d86ae1cb4098860f08ae2ada134c8e10711048e1858307072224fa06cc0d9024601543f385e10e2e1ef41348323072e235c152852b0eda1cac6fd426984d200e406c81231d7e0cf439b84e100320104027806b0596154420a80a91312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef4036805506560c4c40a8ec11bb6006c4b6900f0f761cb4161804702563b7438c902707220e7c1d1845b08a625cc0d881d907f20fcc1fb80ab0a62409437e87011ea6127c29550258e3204ac81287e30fce20b424f8892a04f01b46ed801b204e40a61b39008a04f1c640368ddb0092403c3968047025625cc0d8902692e701b405480a70a420a743b78973150a3fdc18086cea04f00cc3968047025640945f6848382560d4c17e8145138a136c3d8890508d6120c0c550258e3200cc39686fb1ea13b76396854b1dba2262760c7bb0e5a0b0c728810501a6152c3eb8899188a2a540c58f7906c613640b68d4e902b0cac02383131f7a01b402a872b0c1e205451989d714ca3efc76080eb00361c6437d87e30fca1fa419a839f0be13b06023860f0e563b0402a4fbf8586241c7e548158656183c3958fbd00da0c4c7df8ddb0036241c7b1881520270e7c19a90118fe617c27dfc32b0c1e1cac023805506263b0672884e91d82337a7ded01300aa06cc189832b0256011c7de81e5008e04ac01782a700d2202c00689cb13ae27e40a2817105320c741a9839105f63efa7dec31300aa00bc8118fbd2021408e16182a700d24086006901d93f20a5a808c055005e4044189501b828e40664e489aca0270c4c395901900aa0cac023860f202603b4519880b13ad406616189070f76405e153901580d21d02809c32b00aa0c4c01781b30256011c0799011854e4036034898f1352020a76ecf4f09b10c4e76e81f5062601b40f18dd1839a385c80780a688cf044c2a586bf09da08fc6e8431380d201540178edd03ea121c189832b0e5a04ac023800d153640341b3839f1bce11ac233831b120a0b0c00d80210f6e376c2a58112a01b0154017832b025601a4023800d13f2202c4e58edd03ea121c803811301da0b0c14b829b053a0e44806500f801e00446ed500d95ee239c5d2840aa00f1cb42a584e914a13f660178fb18a4e166276ec31306560154023900500da078c7ec8fb112de003c01a803b1bb603ac16782d108be11948038edca013379c18d50078c0a1824437889f113a0a227d8c72d01e639442a587c10d8a13a47d885a89dbb011c8028fd90066078c036812b1dba25bc056800f0362376c0a38be914653f662908fd90a713b7639680f31ca2152c3e086c509d2136476e85a8a00b04ac01781b310163d42800c3671fcf0e7c7dfcde706293dee35f86369e571fa41ad8122901700bc0348ee086270cac40581f51ef60e7c483872b0c1e3cac42188e70e420cd43f98315165a0d4c189484390f21f944214f2b8c1e241c3958ab91576299452f8f2b022603b416187b10f72176c371887d09d618e2795c54b1405202e395880b1e56239c3908f7b066a1fcc328882c9ef7241c7b1832a9edf1ee429081789ec705847df8ca49ea3272c0a34f2b86561cac48388790fca3cac55c860f10853cae3f2872b1def1c6c37d4ee18256011c35e4d55828a271438d86ce9017241c30586c310fa22bc31b8a570eb6355413287e31015247e1cf8335062922be77b8fe6865701541dd804f0e56241c19587bb115e07d47f7802f00d20a9c3a082c301da03cc0898529010e26c45468b9e915f0cac3dd8fb5009e095430287070776241c3958055115e0e7c40a83350be20c54010835306be247c795845f1dc203aa795c31506be17c40108f119bb63b86082818a923f00bc03481b3054e1d0416180f101d6079407981751dc2020a3a0c7410f61205643c87e5102922be39587e906b6213455987191e6d202e3f4833506a60e7c18a433190fa3bda195cfb5009e095430287350e761c1c37e83bb120e1cac02a8f11090e07d47f7802f10160e7c79586150656400423583530e5621e43f28f631ea22122195c39f03ea121c48f8f6f06620cac457846101da04447bd48af83ea22bc2338021059e376c7bdc10d05113dbe2f88315004211840784f6390f2241c395846b08da0d7c16188ab0f6236f43e089530dc638a2795c39f03ea121c7b7887d1fce2aec52f80c5025618dc0a386b90d7e06c47bd480b809e0eec7da82550e0a3c440fa8fef0c0a1c1c37e89070e5601543f48f2b0fd207d42438605120e1cac43e8d551ec62ae45598a6520c23cbc514880a9fdf01b470b8dda9ec7239c39586050fd235545598f2f15760314243802f0fd204b41ad8d25028e0c2c18e82a183620a82405c12d064a0fd4405830906a623241c8846705861ec469087b90f2d3c4630287350e0e1bf47b18f111fde400647383350c862cb27f7c9070e5621e43f288431fcb04d45594f11873e3c443f28f6f91ce0cd4596831506be22c27b1c605120e1cac02a87e91e223cae1ad884d15663cbc69283f5063a239c321882c9e231cac361887d1aaa3bde55d8a5f0c6d38ce38c84cf1fdd373e29c80ac9a1b21dc31e4b9b80863f32267c719150a2a24791877f099d2c4683f84ba894713ac2fa40d9894609f4252405581b201542fa4b0f854a386a545c4e91fb925ce3b78a851fee3c8c0b981e501da0b0c14a434193421f6210fca8b146904de14e808c80ab01541a08355026e13ac3968609008e13cc51e8f55173504de02a8341043e0e4c09b83bb0e6e010c26e8605125a275c83087a09027148405443418682204c2758d11146a3bcc4b949e38e3214943de8e6f07ba1dba4b9c21f1b9e) (q (ReplayFast.packedGroup 6 0x1eec6f08a9514aa2adc1328843146e1fa430a85ea84a71ef41dd801106ba013c12a86051f6a1cd439d890d0fae094c30a892705f6383c6f68585172d0cc648688431e6a2ae217dc7c100220d7448681110fbe37cc6b342538d7e0cc4132413d854e1f12065c87b115d004602a82fb06660044065813d03ea073470b8fef01da090c02782c308e21b9a09ec05505f60044065813d11061c64019825303ca156c4eb858f07aa15da129c13d0e5a015417d80110196220c38c806d0666376c076801b0092013416182cf04a611c42c990130bd2245c3f6888f136626144c386fd0f722ef44368453204d26ce19989170fda223c4c2882d0fa60d1419f82888bd332943f48ee48b271c6402a80330aee289c36787e50fce4022238c3d50b262262129c72d0e32015401988ed04a615dc2388a270bd24022441c0471ca213a41ea8a271f5e1c26396854b0991156e023812b19fe05cc0b886050c1e0d4c2ad45e98fce1b3a129c7170a961ef43968edd11061814304860f0fce31ca09ec0cb002201b417d833300aa12ac1dd8fb5009e095439587070e121cd41298ddb01d607f422f8465059e11640198719027a11c44d985e90026027c18d840d0fd20d6c528c31d173917a601485e90c421b8432189869367103c2058d29138a1b3c3f287e9066911c638c8055119223b43f286cf1bfa2a94370887b1cc104f63de87db027a179c7dc425387761cac00880cb05f60ccc02a8e510f7a00cc38c8525027a12f4513877f0d9e2a243f287e90ede0cd41cf829d081504f638c88c911da393c3f28dfa8197004403681e3019607d46e840cb85f6004474281e30712032c199813d04a50e2629c8e6d0f35094e3968055006613a42a58d8d19022ddc5288211051a0a3c61d8ccb08b235e209ec2fb01960154008803303c63a141998e51020a13a42a58c810e5a01540238a5109920a34147818b071e3de46658d79152a116c7e187b2819700440f182fb1d0a01b4199805509563ed402782550dfa1c1438387090f3a0e2429d85330196376c07581fd03f6116433f840f0bd2028406f40cb8956025c04d813d00510046008852d0e323c240fa8055005e01a415384bd144e28c479189b3052e335c04340119e12015401782fb00d225cc8038010807f13a43968a5080230bec784897305f601a47428f0903ea015401783330a4e032c008900f058603cc08687c5007e0a741298ba9081606c41c880851e4a0a6a065c52700aa04ac7da870505f63a1402782550e121bf41dd84ab00d23c240fa802f066611c40d8900501e6032c0788e3d053a021c4d489ad1e4627245d28e409c7b1e743478e3ca00b3c240fa82fb06663ef602a85e70485032e161802f01e6032c3e28029053a04f62f4813d081d11c6293812b009e12ac0348e8503ea0ccc23880ed01e60caa238c52700d207d401782c31f7a376c03a84710a7e1e7414e86639b96022a238c6610cc618842384fbd858604ac034802f01e6032c3e2808500520a744d685e9027a102c4e48e369e133ef4296871900aa06cc0178069054e3c240454fbd80aa40147de5023a04a053280dc7e90d9d3f864058fbf939634627dec06905f63a1402a81b3005e3ed47608fb1935a3be64e48d189d8306cc0178c991f6239b264cc7050dfa1e543cb852118570a740454b6580d20a9c4c789a9010d25ce3738113193120564e5829d135e020a3e2c0691df104f61cf83a102790cae017901b01090c4e4e4814685f70bec0fa83130656015409580470f8a01b40e68e171fde03b4807801b0e5a1eec16180a9014e148414e80330e322d944b9876f20122a1426d8fbe8f8b0cac023805502560bec0fa8313005e408c07681130f8a19241ea4011801e004407846558f8a152c3eb84e91ba50f562748cde85f70bec40a80550656011c1898fbd00da1cb43dd865501da03ac0fe81fb001e006c00e8049009a3f8476086050c1240241ea8c2aa0130d9c1cf900898571c640f28055025640a41a9836308c605c44eb86fb0fc61f9c4498c2aa0570d1412250298e32015481487ed112621bc6c3891b0e661f642eb8531149d40a601987610fce052c812c0a30d413b0638c872d008e28cc4eb89d30df6271c3f18ec106ce0e7c18d4ec18e3200cc812489d855a25ba32ac7bb1ca21b142a587d71c0e374c2768b3485f7205402a8fbd06260cac16182cf05a21eec76082fb08be1164226846520521814304886f113a1f6481586550bb540ae362854b0caa381a814c3130f760cac396804700aa04ac76e8a3313ae274c7699073138e132c38c84eb0df61f8c81587e72052224c01a803b10da1ccc3ec82890bae0cfc29080a11d9540ae0198ba5077140a638c80330e5a011c812c12b1a5225ca17dc05506560c4c7de88151d821eec16882cf058601b48078ddb0036012481286050c1200cc5b281b105f6116c229886f113e062a17dc2fb20512d9638c872d0152029c290829d0ede2a1454484db0efe1ecc26084b885f71c6401986090c0a1eec39682c3008e0bec43887ed11262d941b1846118573b24399828905660d1437e824496cb21c444987bb05862d944eb886f14ca120e48287b085f71cb4095816d09061bec44189cb0982051417d8c2a96cb1eec095817110e2224c437844f16ca1fb46c387330fb12d9669b821116c921c60198870a04b) (ReplayFast.packedGroup 6 0x243417d8011019601543b289d70b1e108e198827b0e320f6e0658055006615dc25e852d1ca10bee274854b0f7a108c17d89711ba50cc6065827b0caa1eec008805507b61c64019833102261b8c6f085d5152a148471343318f760cc2261c2c9198e36e417482d486631d9479a89d685fb01a47ec427b841a1cac065805500220bf4742827b066a1c845968331114509ee02a80330e361f945af86cf144e105413d84bc85fb004410680550e560bf439088e7066a2cb41ed8650883b1d6403a851e87b7015400880cb066313ac81342fd921a00cc38d87e51e6e0f6c3678ab3144e210c3fc84ba85f713a42a58dd884a7249c337892081970834008805507763ed402782550e561bf430280cb05fa094c17d86e70226175429084c3066a23b459685e30d1e1e5a17dc605121a015429284c3066a23b420e425385fa032c7da87050dfa0eec3958011121a013c12a859300da094c72982fa85fb032c02782550c0a3ed437e83bb0e560044486820d00aa0bf474289730662130c19a841d965a178c45185fb09de1984333868f12523732198c7050dfa1484293841c85fb032c7da86fd009e09541dd820d0022015417e811306620cd44738b2d0bc6179c32185fb0a6a1752198c0cb00aa004410683bb1f6a013c12a82fd0226181439583310ba6130a17ec6050dfa1cac48687c106620cd44738b2d0bc6179c32185fb09de1afc5a98de88197013c12a86051f6a1bf41dd872b041a004402a84c505fa253c5eb8e5101960cd44768b2d0bc6179c45185fb0a6e1752065c90d098614842ea86b901961b825ebc60500aa1494261833511da2cb42f185e7114617ec27786c10d1e37124a7c4c500aa00cc008852d036637f2262c04f04aa18147da87050dfa0eec395820d0022015417e8e85098a078c3ce85210a76130c19a8b2d0bc61e5e2fd88a2898b015474287050dfa00cc0d984c51cda0b24034879719320a746e544c580aa06cc302852709860cd459685e30bce228c27786c10bf61a4c5ed44c380aa00cc38d87e5097a289c3ad8ab685fb013c12a86050776004448681e906ba05d41648f5b14323bea14fc03309d6273c45a420d8986083438c829f07763e9c0088055129e23b444784c51ca20bf437381cd093617541218c71130e14c40f281f71222274452742fd8022130c7d3829f077608344a784c51ca207a444788ed0e5a1c6402a803305920bf437085db0f722f5c48287b1152a1dfc2bb4bd785920e640f4898708e6011c1aa86451f4210d217ec3990e3204b401984eb0976289c5188f2303561b3c0518295028e052c14e81b1063a0bf479944c58e5a015427483d50a961ef42118a271ba612644b88faf0fb63764262873316ef1814419494f841a0a7c1dd84c300aa00443dd890b0caa39444a781cd16ed2ec67138a9496ef0d54396839905921ec454a8a9d1eb6287445a8437087e1b8c23981e50485253e485872d08f207a44a74ac19f4219124a7c3990592119e233843a8987083414f83bb00aa04b4261801088471cb402a84e907aa11c42a587bd144e363426d84230f5d130e03482c9008e2c82233c9ab0f6110962128146867f1eec485876f13361ec2186c33f1059083623381e300da3e9c4738721053e1fb41dd8011041a073470b80a7015a0d54007853901d60e64274854b1af234f412b836d061a0e0c416420d8022119c16481e31f4e239c14f83bb00aa0e64261820d1ca214e41c48ca1015a175448584790eae0ff41f98d770c7b1aa4492420d89d2152c6bc8ccb07e60fac5eb8d8d042a08345bb80d31875130e39688e70e421fb4019882d10ee224c44784eb0d86242c31e8a5714ba136c2c787b11ede12da233c06900220e6414f83bb00aa04b4019872d025e0b244fa8ef3211627243bf839d15263ac423386f71c26044c4b9890b0f6e1ec426187b9176212e2233c29f07761cb47d388e70e421fb402a812d00660044184831d105a224c44784eb08ce242c25b87b10a42149c3dc85d6853f015409680110e560a7c38c87e907322b04798429f853e40d43958fa70022015447383570fd204b41cc8f31140a3cbc5328ab3142e078c48682c91c9e37844228437129e0e2214fc055002204b41cc8069053e3cc281ac01106ae1fa43958055025a013c12a890d0c0a21345598f2f205b0e647984fa780aa00448168fa7077540ce35b89249f4f0c943f3871b07323e9a817c4eb0d0540b602a87e70e36004439583571c7940a637a876ea04f1cac1ae862989e63e7c45a43879fde006c024862903220e1c5d35025921221f442350238eb6295a80bc38b094d401e14c8313862627d2798c7e906ae0c2a5aacb5506150fd61aa86451e620fd2802c74f0fbd3f5648585938f76164a792cf09044a08840798c249e130c4c4f34ee58fce0c948114edd844a088407981e5201d39863dc87bb0525393e2a58d0a9c7b1bec50283f49bfb0b2403482a70cc537ee792808a9be71a343754dd1836637cc4a08f73010208746e889e69be72a246e8c9c91d651b3608986cc874b0e9418d4cff80d239a466bca87153932060e08c70977b01a41538822946f22d467f887f083e255a4d9c2c90f6122be1c3818a910700bc0d98d1917d21852218c905086215cc74489868c2b04ac7ea4431916a10c467f45e9921639a22c9c2c9202d0bee1ae8605121a))) (q (ReplayFast.packedGroup 6 0x25dc036822508e60ef40d881b503ea385c7f783870486403c0548041009e1ae4744852115150ef62188977051e1fcc02a8033077a07d470b8fef01da006c0278b5f05861cb42a58f79080e2a543d987c112750ef6112843112ee01b41478055025600cc008847b146e051c4e28faf1fee3c8c5af83bd0c2a07942ad8fb504aa1cec39a86051466001c504829a877b004423d805500da0a3c1de861503ca156c7da82550e761cd43028a33000e0a5c504c2c301d604240828e188c2b0a3c197805500da3c42112c43112ee004402a8615036a089230ac28f0fe607d430a8e1701da3fbc1c8801b009e0c6c2a584e9088e3632112cb85063a01540958033028a27147d78b5f170a0c7402a812b006605144e389e5086225dc036828f141208940f28221043a03cc2cd858901d611346c6422580da376c07880f30212041416882251c321ae436086c50f9222844c6844f0329282602a812b00660a3c50488e8970b10c44bb806d051e004402a8bd7036a2e125ebc06d051e1fcc0fa86151c2e376c1c8801b0be12e160958a370d8a2a844e289c71f5e2794112822101e607946ed8b5f8082013c5a9c4e90e112a860198d18946f00cc39088e9028e2cb44e38877114629642778f5894131b147924977851e1fcc02a812b0066004429381b9054601a404589a9135a3fdc791898f098a272414b82990082095416183910c0a220e71b87978be20c54010835301e21b4e0f2817488630154019801106420e5c21889a9138a289c40181f50da601b470b8fef201e03b4020804f05861cb42a584e90992282451a86f71de612e42908c268da7004415187968c2b07d470b8fef01da013c2a584e91af2110c6c6443180220154190812b1f5e422418486f90fd23fe41dd43e3872e0c840dc82a307c626d2147c28f002201541938431006628dc36981130e2e235c30a83bb009e1cac3f2837d1fde25dc0fa46158e2e1cb44418a270efe3ebc54483db0dc6185251bc7170a5a0aa476684bc927b0a94008493b9d122e12218c28f00aa004419386d3022625cc46880330e3610c429c812b0baa1b8c43f819b102110c614786d3002225cc02a81b902260c9c49d8477086124ee0dc81f5054603b41618069052e15de2bb89f4924f04ac0a546d3924e015438d803300220c9c49d812b146e0534369808d13ea29543bf893c8da706c41478e1700aa1c6c0198011064e0a741ee80ad0a42355c3f283bb008e1b4a51bc0550e3600cc4e289cb0eb6163c49ec93d13d313a425d493b8a4e24ec739451f8256147a49ec3bb009e095439587e5127926ce4e2814c924f0a3c02a81f500661c6c4938fef0082013c396854b129f13a45fa492780aa1c6c01980110a4e06e415184bd00d23ad23cbc01100aa06e401780690a4e022a387c68d03bd168e7288e708aef27240a444319ce60e5415183e39e461c3a147c05500661c6c0088327025606d40a289cb0b1e41cc218868309d20a3c02a8033097a00442968e51161e15da147c05500661c6c0088327025606d40a289cb0b1e12f429089c9142210c434184e9205e240c468847b07d20f8c1478ee08a3f202c241c9cb028910c602a812b002206d419383bb0e561f940198d5484f704ac692835b140e1e447968fde841b0a7c4e88bfb1849032e0198ef0802309ec21885a30a3e032c008872d041a044c1648797124223b4447849b0dce165c4c387b9090524864858fca8f2f2a543bf871900aa00cc54a8f7907b61e5a366c9590ba90f6e27584f2841b032c13d820d0862011c19a85a30e32004402a81e913a2224c36688ed165a1bf41ed8a271fee108c322860502dd1b362d180cb0e5a09ec1068431008e0cd46f3801100aa242c3dd8479059207a423387b107222a5418a8f5b18e9164e485872d0b2518562ed85d50f723d02218c5a30e32147c13d80cb0022015439686150226220c5138a250efe136c7fb8ad515121b3424d86e70bb617543dc85210ed6232421889b28d9b015448587bb119e28dc36689409107015401984150f2f12f4366c6e315411856065804700aa04ac28f80330022185409f85bf04060f6c5138a311fee028c3228d19029606cc18e806d1ca22fec6ed43db8b461c6428f83da8c2b185400881e90b46032c39680550a3e242c3dd88cf08f2374472886cd144e136c4d946cd8b461eec008890b01961cb438c851f00aa00cc25d84bd0ff214843d785d509b61ae4569895a8c2b168c065804700aa1c6428f80330022185444189d713a639442c79073138e12f42bb8f731a5217a6290829d0159168e106827b1bce032c39685e9066a239c390882d10ee168c44945e980aa1c6c28f80cb00661d9425e85210bd2105436645e980aa00cc38d80cb0a3e1d9425e8521002207a44e885e912051d965138a31098a028c0348d291ca219560f18dce8bd3004423c890b00aa00cc065851f0bd2011c095871b05921cb425d84bd0ff2148467f87b700da39440f18a9b0baa02ac05689e90d7206c476e45e9808e108c44189d31ca2078c29c89c70ba734a4056451f841a09ec065805506620042262c12b008e263a211c0470c290cc6274872d0a960bec19a80470e1228d47bc8a25152a0f542f48f2085f700cc38d8cd284f70044065827b0662243417d84c50dce044c2ed87b91bc22a543bf8422898b0044065827b0662) (q (ReplayFast.packedGroup 6 0x4400f821d00aa043c0dc81b51c2e0884730871912ee01b41a084310dc6175429083ce844308740088055021e06e40da8e1700da007c4f1827b095e0f5210ec977003e004402a810f037206d470b806d036207d47f780ed201e006c02782c3059e02a40538471054a148415e8e610e32093c3b78a851e461b3c14a86cb0fc60e5c2f841a39462028c550410f92ee043c036801f00aa068c10e8e510e320d0411083e30a421754371843187b62f6406543e38022007c0d1810f043a1c6472882211cc20f3e1528fcf01190cfe4cd89208443043c03681a3043a39441a0801f0e32004402a847503d2274419f85210baa050435c86e10442234c4858fac867f068c0f48055002211d4087806d043a39441a0801f0e3200cc19f80eb00360a941e789e7151208843b786b91b810f3e0958f5b139238dc5ac433f80aa004400f810f00da25dc0d1821d1ca21c641a081e913a200cc16182a5067e1b842ed87b90ede2a1454484db1fee1dfc3d984230ff212e21a0c01f00220eec027890d06ba376c1528395011a0b240f2833d9de633ba10ec1a3021e01b400f8055043a09ec147c3d517b2101a13bc2a5011a0b24779827684f7007c292804f1bb6079400f87bd00220a9404682c9067a3bcc1dd82779526226210ec1a3021e004470b84750439068e087806d003e00440d18521051e39442eb85d504ee07d4373900f01da02ac167834084ef015400f810f051e1c6401981a30a420044152827b079e079413b8d18879f39442ea85d700da007c0088055201e03b405480ab059e1a3438789a10cee1f642fd86e0851f068c292801e83470154008801f021e0f8c152828f0e3200cc728827b034639841e741a3854a3944095806d034603ac076801b03ca09dc40181450fe60c745674277938a272c7fb90731c36156a0d1c2a51ca20b3c0d18013007600d480782bd08b2117c22487f30635068e16782a51ca201b40d18ddb03f610c413c827683470b3c02481a304ef0af413b818a8347012400d8431134e068c22487f306360d7c0c5444986420e5c4578c5e84f73944036801f051e004402a83bb1f6a013c72e837d0e0e376c16781f503f6116422f827b06360c540098339057a10c213dc3210fd209ea218ce51134e25bc34b81de87c7007c02a87bd0e320f8c3b78a8913922a821f1c93d003d0f7621e843b06a60e4418d43cf8f9a1dba1e0c12b06422ac21dec04706ba328a1c3cf231ce5043e00f852d00d20154095810f0022007c154802f051e398c1c3808b07220e5c1dd804f135226b43f9837d1fee3c8c4e482970586220a19ec90d06ca0d745498a9d14fa28743b8843d078210fa12dc7e91a49089607980fb1ff5043e00f852900220aa402a802f00d23ec4045401f844a0a3c008805512ee007c0d881b9036a01b4728853912e6175c05487b9001e403c07581e503ea0b0c23b890b0632119a00fc977044a004400f82c9072a043c72885390bae1ee43e88e6d08ee242c23381e503d203b47f781db809a0b52087c2c900aa00bc15180691ce60ef44fc85211362020c07985d70f7239b44858740803f25dc112801f03ea044c08785391fde175402786b90dc618241ed84eb1f2a18d2087c225003e044c0fa80ed058601540198973025625dc00882a300d20a5c4fa89f91de6265c4d88a93008e022c1dd8521120e3a542eb401f844a004400f847b1cda168c008801f08f60154095802f0546043c023880b201a275c108855a821f01a4008801f08f60a3c1ee8fb4803f01540958225051e0044087806d1ca214e401985d70baa1f2c73686b903b6007c3f6825b11960d9c38780a9001e004c80780eb08b20c6a12dc06d06420e5c40189c7139227945088edd12c60f7a00fc06d02561c844838f631e12088476e81e50156376c076877b003e096c0af41db80aa013c6ed8f0903ca0882087c055067a0154008828f025600bc151806907c61fcc803839103b608941dd8fb5009e1cec39a837d021e0f7448383ce87bb01544748eb320323b021e7c04f079e0f7472e8021063611242318bd287bb11342328bd2879f376c0768021063611842238bd2821f1fcc034802f01e6043c08a80831c3226a47fb8f2305320a5c1c882c30f2d0e1e03484c5070d0cf60178fe0844b089421882c900da01540198011067a11d470b83cf07ba27121e7c01100aa04ac49d83cf029524ee68c805487bb00441ca805502563ebc7fb8f2316be101c14d8ddb0776095400381e506ba3f1219ec4310022015449d81b51c2e06c411282c900da0e5419e800f16be029c51a829d16b90cf61128011072a10c402a893b036a385c19e8977059201b414780eb1bb6079450488e9146e0cbc545854b09d2101c6eb8a3507ba2d767798294951700441ca897707763ed439d890d06ba0b541b9846705ca34c42ce8b5c946f23a43908f21165a24341ae88a30c163a3249dc22508620874036893b03ca376c076804d009e0b542a584e905ca363249dc22500220e541648055006624ec68c4a0992161f0423349778e521cb47da493b938a3ebc0d58407086a0d741dd433d802201541908393067a34141dd8615940a3b4c203421d80aa00cc0798e1703d2087477c89e68863089402a80330022149c0dc83bc880f1cb47fc43bd9ce601a41518dfa870f26a40454225851e004402a84310fe6) (ReplayFast.packedGroup 6 0x374e7d787f7080e34c23fbc71b0fed2f4e1938bd29ba31c6429284bc9b9b0c5c55f4dcb9e5e285c21c49e98e3600cc4f4442f8f5e10bc3d94d8d80721c5c3b5876f11ae0a7475f80a69af300cc0a5492d808624b2480c71b006224026aac6730c01354e3f38325025a0c2269ec29d039534d63ca879d0f720a7416490149a630c5c5ae432d9b4a0cb42f84d2580b61422377c147029204b43774d058066425425b4cef8936090a311c2a70a52398a2a3c31d04b60cea2a0c5470cca15021bbc3770c4518ee52d863a92bf1984336853c8c6718cc4af84b6999701a46d6812f08d63b441c882c3053532e62a88ca380d63c7414d4c99859a154460a434385120ad41a1824498eb14142554c718ef61e1c389422b9be608aa5e3c753178e19324fdc35513f5133e38d88d7099e3fb262fc69911f10c3e0d881b5061d06960d286b5041130fe302860b0c12347261dc1ed008605ca613cc491882163461f4c2588221eba272c2c709c9072e163806b03963c3a12ac2cb04a92fa61ad87e910912f767288dda97b71ce46c3418f8ad602620c6c18d0506063a5ebc227045a02a25e9c1b502912e1619988ed130d2d7639b8b59809e0982594c72d1a223d3c3db4acf82622a1a558cb291b312a2e2ab8d111e9e1ed251bc905030a19c4735401f802e0b7400f490380d200c427388af13ea04ba457c77f211612ec37b8ebc8e0b3a045138f230fda01a41cd8299068e0e447538da50be10e6e4da8d5285bb0b7413682d8866300442ac8045002e01541cd803309d20cc4688812d146a01ac529439b8022156400b839b00a91b8e0328ec28737155c095839b13251566008801703da010c14982cd0ab2275c4428f0c8ab3004400b81ed00860a4c16685591d1e3c342d1cf1b1536342a2acc011008601540958558873707b402189ba8527004400b82cd00aa15441cd86f50e521cac27084dd1d1e0104302812b03da0a4c4f3806b03c6268c457439b8736015401980110aa2005c166812b008607b41498e8f06ba168c65c8ea914323d6c24486e30baa1a3429c45a3802e0e6c1498e8f121a00440f685510b4614e408c8903040e11d406c82531871168e0798011002e07b4021805502560b3403285a301790a4e008801703da010c02a812b0066154416685230bae279c0b981190526274c7ad84771216271c50c843b15420f140a5439b802201ac02a80330aa2005c166812b008607b41cd853903c62a2c7478a370c0a0df426e800f00321c140558ca101e61c6c3f28e46951700440218055025600cc29189a302e602b44e989c71a510e6e008801703da010c02a812b00d600cc2a882cd13ce3a3c5298a93136e0e6c05e4a3786ba05ec504c6bd13ad279e008804300aa04ac019852302e6275c03286bc93cb1f4417b49e389d20f545ec8d10936704b40198ee4933719842fd4977931e26ca4b9d0731395258e3f38652927f04b4529493d80d60b2c15282968b0f078c2c342939cda0a4a49dcf230ba701941659050802f005c2e9801100d601540088033008604ac3b848cb8e32206414e8719006604ac5ee48af8066010c441c12b131e206601989c5144e2a8425e81b10f2f1484056477185960a9481045d7836a2dd45f48aa0802f004403580168ab71c64224c033097900fe3968430802f00442ad82cb0ba61c6402a8033007e010c095898f132e1af4529800d138a289c4dc89f513ae3f34381801708923a3c39589ef0fc61f943f49013066a0c5400d835306fa05da224c01100861cb42ab80c703ce112200bc71900aa00cc00880cb1a5212f4291852116ea175c2ea80ad05f20bbc37380170fb1174e00885d300d6004402a870f8066010c095898f132e27144fa803302562a840a583c50da1174e008806b0ab6078c01f853900220b2c02a8033008604ac4c78997138a26e47e685d28ab7004402a812b008600cc346855a8dc3379c465469585861ed2346c06503f20d021cdc72b002203cc77e8cb90f720e6a2d1c39d1371156e008805500ca00cc021812b0ab6263c24389c51d65156e0328033008604ac165839d131e27d44e28703052e2a840a5829d036224fa224c9b715261124008455982e6148e302860b1a6911c60e08522889303043d980f31cc10f8e68c89c51e460d0603282cb1fa5083639587e90ab100fe01f820d0022090616582a50681083602a8033007e004412082cb002201ac10643cf863a0c9c80843c3a0521eca1a0c7bd0aa201ac14b8f231de62a1454987b30dea14943b742bd825605145f4817284f7263c4e2425580d60302106c0110aa2010c02a812b041a03e40e6801100aa04ac0218551041a03cc12a8e4d053a408212ac011008601540958cd70022226468b8694848300fc0088055005e03dc294813d859604f20fcc00d13f100fe008806b00aa004401f8033008604ac4cb898f13ea271400882cb00aa00cc09582970da20f241e1814c83e701ac106403f80aa00cc0088551008604ac15e824103c609ec07c8487039a39e405685330a7639340f9806b00aa00cc0088551007d07ce12a8fbd03f207cc2f1867e8483004407b8240857b015401980110aa2010c09580f304f701ac40c42418022019402a80330aa2010c095881884430c9c0a6421d863a0c941cf8204841b03044cb89b8821f00cc09580cb041a28c418e82408023)))) (q (q (ReplayFast.packedGroup 6 0x15447b840b98e420cd454f40b3808e3ccc048cf25146901e629387190f7a0aa43b7405780f217d4328815d00ad01e661b8079020203245b880911b661aac0ae815b1e9634245e880b30352033c2e085b51b36369c03f80a900da02e40ff80fe819f2f440648b7100aa16bc2dd8d9b1b6e01fc05481a708ba11646df87a71989024610b80ce80f330dc1168b7100f208c40be8db30b12167c2cd8da71b6e33a46ca407996e208c4113815d02a6056c6d98bd11a1201e405981a9028602446ca80550c561ad46d585e302060382048c22717a22dc45868b0b0ea605446db809100fe366c2d68da70f4a1ea46df8cc508ba0b7406f409196e205446db817d04622c3458581570b5a024429c850b1b4e00a43dd87a900a2013c7dc8cc5148a11720abc2310bb2300c5eb86b5013201c42ba4151844e2f440be82ef19d2170c6d38d9b00fe300c05c8cc505b211620a1c1a91b6636ec64e86310c5a36546d585c30d62366c03f8c0302070b2c10480fe82031b046d986ab1c8903fe22c8cc481c31ac40fa86211272217469c40c981923b9464e805d071e064c32840cf9e962f42064cf3f0b9e0152059c31d036235d41e2840c80f304045e84057882636ac3278d95166a32746d98d0900ae0604192832701662dc42cd8078816704ac68480f3045a08cc61b8bd1175210340b58143073e07b40898e170b1a366c5b2878c80af193c59a8c9d0166015c5b8805d1712079c61b8207002d015e59a8db3042e2f4402b8f4a8167193c59a8db3002203245b880b3042e015c5e840c9966a36cc64e80c901fe0382064c2f500ba2c345858f4b17a2083c61b80d50192033c6d380110b9e049c2bd80391b3600a404e8155020331f468483d7175103fe02e818b0702193c69c801102da035461b40e1882636aa02bcb351b66084c61b819f00ae03846d380b9198a369c10081dd0d621adc22f8dab1b7e34e4420886f0c9a36542608e8e80af04ac59a8db3042630dc0cf81b10ca2193c20986931b7632746ca80111b5601dc3dc859b00ae1fe407285630b621a6c662872d1b360b7c34080ff138629dc3638033126e03f60a387af14ca272a070cb351b66084c61b86b50ad902ce59a8db3161a2c2c0c0821704262f4461b815102ae067c35a820101b603840144079966a36cc6ca8057030204ac3288dbb0e86104c6d5869b09ea011c260860f1b4e16c46cd86810d9229bc5388bf7138200cc081888900f224dc2c040799b4e16c46cd87b91b7e1acc05980fd020201e41ce82df152a1ed2059c57501663552081c12b04c60dec08081030296019426289c489eb2cd46d98dab0d3636543a184f515ce28fc5208dbf148629bc36485e50cb21a043088d9b04a616c400b4b919a7205b46d54b6d97222db45b7894716e12e465c8895312962e525c8cb8d12922e425c9cb9312a62e5a375c6eb1669411e3338669076d3dc61668f7101851606340858d0e861602822c3471751410605385c5131140fe02590068eab14043aa46918d2223da719c0550bb2139c2908e32865b379c7748369065940f66f385f0a077394c4fa503982621824023817713ae274c7698f2f06161be41ed49a192f2143a1d7c9a10a150eb61d6867d075d3d1e740834d1e8d40de1c8907d073d40d66d287f3067617c2817c6970a860722814ce0d0936409e476840ca04b182c1ae90249d13011c74444c789da1c6c2828e7500aa289c2a48faf098d40862ca8634a033006461f50158a4214e4277807b096d404601986bca01b013c71a5007862e3472149c54905253ffe395890d059a1eda0b0c7070fe605845ac4ffd8e721ccc1444ff9809e03aa7f6c7510fbd3f9e7928a930f5d318e29387c118c616827f0c12d20593f7e0238f1c9fb31cb46984fd38d4e15c227ec5250aa2335427e8cdc94db1f047078a6d19c53f3e0958e788b9b0f4c24945bd8b9a16f400b4f6b80d60b2c2ab8045018d30562e085af002d2a3e3008f6a9427155c60a48c387320cd21f4c8c310e50bfe0d888d30e322c3c5428a8f14260fa458183e505fe3f1a7e5c27f031507e61cd806903f13f162e685bd00213ef62e085af00213ed62e585bb00213ec61ff83f10be10e9609c83a49f5b23144924fa7863a0c9c1928fe69f2b11ec46883e49edf2b3c3504c5d803631727b6c8bb12493d66023860f1ffd3d06390867f11ea1d5c3ca41619e663b540b04f359ffa3cce30780470e623a2478884d89e57139c0084f2580d23c76017812b14a53186344854293ff07d463045ed8bda3daa0f8c1f113fd3c462738f098a9200426e5c3571212372c7984efd9cf227e277cc7310fd227ba778c989047202aa531c7e514c53a560198e949dcb17342de80549dbb04c41ad817a9d9b1c6c4034ec38c1e13da480c9010be93b060d482089d6b3fdc4f84e958e3612ea744c7310c1e132a73cc033001939c67b690851df511a61a984689ca704c41ce47ff91261ffa691c29d00d6078c16383951a45393e44987ed141511c61d084709c8f01ac4c74e3783da1dd41cc8f0f136e3bcc3d04e27806637426fdc0fb0a4e00c403481b7010937a63f287e7062e31ca6ebc13104b60c1c39b831702dd334e0988f2a97c31f9c1cf4bd389d2334a17ecdd301f215447cd82cb17c1087610e8dd3138908760198bd30666374c4d482fd03c604ac694821d0295) (q (ReplayFast.packedGroup 6 0x14940be8a95032e016c00885670f7a15240ab871902fa2a4c53e876f054a0a7454a877f02d600ac25e41979ef2101a0adc72d02b505f602d80110a921ef43d9889902b71cac6984157854e01a414b8f2306de2a1454e83c281b7036c073852502b6016c00886b50f7a1c645cf876f053a0a940ab856b0a2a0a3c3af415780b6004406d8d310ace055c513816b005637420b5c0a712de076429e415b81b6039c2928a850e32055c698815389d2054a0abc7191fee136c0f2805b0022152439588350d9e20f441f817481ff0a9c2948a85151a136c79189b1126620d46858299120a0e44236833313e63a1a06dc06d054e14a402d801101b6018c2a48b350f7a1c640188b9f150a2a2454684db1e461dfc4d882971c26021c04582c91a6203ec0d889331815033e3b7829d039a39347659007063a083419a405b8c9e055c27387bd02d6016c07b80f90b921c6429280cf09fa03fc737876f11920a7416e82a500d6121c0e68ecb081e0d1c381834d19bd03fe2738e42819f0b2c02d409780d60b2c14b893d053a0734053405b82d628e404c8097009e016c067815b05de03ac03680750a52089415382c918a63154630858918b1016e51c804f02d60264255809709ce1ef402d85950d8216246f7868f0e32150429e84b500da19cc5138ba30bf63fdc01c817c80b728e40278099012e1ef407f8e07032e14a46f7805b18c214646ed41979472026404b900d0a4a016a07fca39009e05ac04c84ab012e1ef42bf80ff1bea2c940cb81a700da03ac0d48061037a0e2c6d782150cba2fe20dec061032506a60b580ff0afe1ef46fa819702ae07dc0fa8bc71c4208bc6d781a90b2e25145848f6d1c4506a63de8df51472139c6d78477131a23240cf84af1cdd069e0b580ff0afe1ef42a08df4832f28e40278099012e1ef48068ddb01da03ec03a82a70a86323434b82e3057e090c160826b05aa121a07fc16b0afe28e40278099012e139c02d900d1bb603b403182c3054e3fd414b405b9472013c0b58157013212ac04b84e70f7a1aac1158719032e01b407582c3033a1a2407f853d03ea145c0cf8a270efe136c54483650ede1fb414e80a7002a016c4d0419f8e32337c03d84b8833b02b4054829d1d3612bc3b741978e321ef42a08e8117ca1dfc03e8d8282d728e404b87bd02d606742a881970a4a2e3404c804f033e376c3558b7f01fe08c20cfc06d00ea14a46308b7e832f28e40278099012e033c0ad82ef01da03ac0368529032e0a9c0fa81fd168e03fc5a4419d9472026404b87bd0b922e1a0b5ca390132025c3de819d0aa205aa0cec6c102ae28e404c84ab012e1ef4027819d1fde01b45d181f701d6056c5c38adf171615ec5bf868f0bc6018429e86210a1e145c3f68978833b1b0451c8099012e1ef40ce815b032e3fea0cec5290a822dfa0cbc097019e056c17782a705922d0a0becddb1d5e07940fa835502e905ae5c3815b05962d3a0adc2e9019d055e38b84e70a4a390c2928a39012e139c3de8e6f02ae15440ad806d1b1a00cc66f8a27146228940518a590fee139c5ae8d310c0a2014493415b8f7a2e7a0abc7bd173e055c06782e904fa09d417985c91cde235c46485251472026404b84e70f7a056c6c68cdf144e28947918a490b4a3fe438b87bd0ede0a7407c81cd1d96103c1a78a6682b7006403690071a2e1cac79d8a9282af1c5c29287bd0ede0a7473788d511ae23246958a390132025c5c38def0a82055c07c81cd09362fc4765840f1b46056c6c681bd1baa14644ee853d1446411c23f415b8bfe193459a898c82af28e404c87bd0a4a37bc2a0809709ce013c03680eb1b1a0b0c66f8a2709b62ffc3d9872916b1054e5428a891f5e1dfc571870882a32cd4451815a81371c5c46b8df6812f026c2a884e70f7a025c688872d1ef22a5478b4097813615440ab80f309ce1ef404c806b0596337417382d704ae025c29285a5148e3e6c06181690181034e3208b588137026c29080f309ce1ef40a88e1701a62a5454d877f14e616942d5854b0d82337c0a940d382d60b240a88e170136055c3de836511323d1469881e901fe1b0462480d319d905ae04d852102a205ac5238a4b0efe05f40cb804f0132385c3608a5b09ce2e0a0cbc0f309ce1ef406f417d9f5e139c66f840702a505ae0a88e17013614840ab80f309ce1ef42d285ab0a961ae436086c502a61c6466f8a270efe0bf454488a31cde1dbc46482a502b70ccc4c6415785ea033a0a8c5410135038654185a481371ef40a8852901c20bb417a809a82a3042470b80cf179a05420a9cd3116560d6c098897e82a31ef4292805f1bea2cd40a1c50f02070a140c940e181e614a415380e1058600c43e240e18a52033c3de805f024e0a9c64280e1013237bc2a78cd5020607d462082c505820afc243824f1b3234541bc847d1442262c0f7819d032e35f41fb8be482071ef41648cd4820321a45ae40e18f7a14a407984e701bf1cb42a585a5148e3ebc5f3409b854e321204bc7bd012e0bb417a8c6701360a9c084409b8aa2353c2b78098812f017c27387bd019e2bfc58080e10132353c2a880df009e049c0368657012e026c4af8029178604a407f8d5b0d8208646988d3712fe0e2c0c58eae81ff259459a40e18f7a033c2a585b91a9d037e3de81111c2e033c29485411a91033e3a887da8193) (ReplayFast.packedGroup 6 0xa1c08141578c362d720a4c1cd19dd02c61438b6281370c9c04d8973029101e60ab81bd00b614940be8549006e1ef438c84ef00f238ec512877f14922a242d085a51cde1dbc36088d70162067c6018e0d00fa2f52058c03702fa152429287bd09de01e471d8a251492168436081a90efe2a2473788d709361c643b7829d119228c4051803301622ea418e892680f300dc27787190a4a05f42a487bd00f206645128a490b4a03cc0f7806d01620b4c0ce40b183de149401b84ef0f7a05f42a48199144a29242d086c10e321dfc54480b10edd07be01b87bd0c92066203cc03709de1c6402d852503521ef40cf8dc50d82300c7408a2f0efe2324544876f00f20a7424d8e0d2089067e01b84ef0e3214940be85670f7a14f42a0869700da00e40f780a7053a1dbc0cf8a8883df00dc277852502fa15243de80f30b4a292c0cfc77f033d06f6292817d0a9200dc3de86b90e3213bc2b041a982fa15a401b81a1006e1afc3eb805b0f7a06a20d6c3350771055e0be803700b61ef40ab87d70d7e05ac0d4c4ef1bc505ae3538a151fa5055e01b815709de05f43538fd30cca1bac28e85150d7215243de87190a4a134c2d08a4b14921dfc53e8e9b0ede0a74778415783de00dc02d8157155e149427781bc82af07bc0d4817d0a2a055c2b881ff035a2abc0b541ad806e124410782870fb505ae0be86b50d6605ac76883530722010c0be85491cce275c2db8241039a06b40fe41ff82fa14542b886b30d5a07bc0d480370c1630fc39b8abf1e06012c098820f155e07fa107c48d04cd07fe3f386b50d6605ac768839106a612c20f7c17d006e016c3de852503de3f4c2b886ad12be371c6fa862b1be107f61658ca283df05f401b805b0f7a14542778dc6837b0b2c66441a985ba0b340be87bd035207b40ee8c1a83530b340be803700b606a448681a709de33420d4c7d7059a05f401b805b03da06a426b81bd03bb1ad4104867b0ae106f660b8c110c5e18ac60e897b183106a60f682cd02fa347435685710cf6145410485251825069e35989290cf215c20ccc4ef19bd05f601b805b02fa148c0088551002e0154021812b03da065e4dd817282fb016c0088017059a00dc3968cf31e9e22620b5c6b30d6a11b20abc515195e15c20a9c487019f073412140378112016c01b8055002e278c0678e8e813b406c4354037806e1c6404e872b02a6389c3f28afa82a702242b7809d019e055c2a88b3502a6136c49988350666228c476874682a700dc01980db8a4a1c6443540cf8112149438c81570aa21ef4166815303da3ffc486835d150a05ac54e8f71143a03cc07b80f9087a11cc067409d806e00cc2928719013a054c435409d811215bc803801b0e6e0c5c01b803302ae402404e8dcd1bd205bc1928b9c813b055c044856f200e006c8048737062e00dc2928b350f7a1f5c04e88930ffe1fb46c382d308962ac204ec033064a1f9c4678d56806f02242b7852502fa02240ab81970ade12ac29285510f7a036c0cc82610c0a1ab42b8851d034e3abc01b809c834f22b439580430e321fa41068131145a406c350831d06662a147aa8ecb02f6079c70640db811215bc29280da8333055c395871901121c1c27187e910e9065e044856f0a4a15442fa816b02fb40fc04e416b8e321cac7ff87e50e19055e120808882a7022416685510f7a136c7fb8f9b11320d9449a8ae5062e1cdc0c0812b02de27c207fc6f9101d036e025809d813a0602066c7dd102102760448b3500b61ef407c81e7019a15c433d851504020272066c08901f22cd402d87bd0d6a257c04ecb3d1712309a04acc290ad50226292805b012a1c64044804f002203443de809d0ede0a741528e4d051e3afa04ec7190112054c02740958112013c3de8529054e1c640a9876e8113016c0ad80110f7a036c07980d501ae14940ab82c9012a02245cf8069054e016c00885490f7a2a1454680ff09b63c8c53989b11cb60a642d38087120a0e44362802f073627fa044c09500d20a9c0ab82c900b6004406d852501ae0354079815b0a921ef404e87190ede2a1454680ff1f5e136c79186cf0a2629cc4d88e5b0532169c04484d90c1a1a7c45b890f03321a1432f8ad0813b0254034805b0022036c06b80d50a921ef469880ff173d025606d852501e6385c04a805b0022152459a87bd0fae1b146f185a7148e136c49984e91a61025606d810900b61c640ab82c900221494079815b0a921ef404a876f0ed605ac15288c90b4a0ccc523817d09b6241472d409581b6042402d871902ae0b2400880d701aa056c2a48a8509b61b3c72d8905012a0ccc0be846d17c223b204ac0db00b60044066852502ae0b240cb815b0a922a1426d8e5b0e320a9404e81531ba612ac69885690ace228c47588dd0fd220c4126853d0eea321c04a8028813b2a140a98dd31a62228c4188c93013a38020cbc05b02b600442a48a8509b6396c4828a891392385c0848719119205f419981531a621fa459581b5154105ae06d810900b61c640ab82c9002214940ad85490f7a1dbc3b5829d054a2324199817d120a245c41a8a950ca613a40b5417d966a261c7dc88a70fb505ae1998de90fd20cd41cf840a82af016c00880db0a4a03cc0ad85490f7a05f40ab8a9515361c643bf8a730b4a194c2748d310fd2112459540db80b6004406d82c301ba))) (q (q (ReplayFast.packedGroup 6 0x364333879b0dda3ef416e821881cb007c48580e5022e3ef2072c053055e007c59a87d10592242c140827d02f2067c459887f01e63254701820f00ef020423c858680a7007c3e8890b08ee0e5403b82e705ca0b8c16e8fbd0f36014c15180ad01b235dc06fc8bf0ba103663548f6c80a7014c0818c6880ef0e5400f82c9121609ac17582f101b21b5c11d8dcf0546313c7d68c5a803f1f44164890b003e0b9417582f100ee06a46788c5b19ee251c67d80df072a0a8c13a8cb681bf0b9424b8403042e2ee203bc01f05e20bac17287d10592037c24b80f101ca01dc1cc81ef18b103c67d6817d0d6e1acc07680f503d62cda03bc01f01be125c12982f105d60b943e882c901ca0e646f381ef16a203c429a853900fa01dc5d941ef84a6379c36181ef0f3614d429c81fd00ef0ff41df85f100ee36920fecd071baa06cc5da8947176d07be1298de71216102420183ff1f62249418a801b0042120435b8353200e039c0238e7081cb32c46598b4b128e085c65a84031759037e00f82f105d60b943e882c9072a037c1338c4f19660a8c4a38539015a32d42ec85dd0d3222ec47b802481bf0b2462c82a301bd007e48580e5003e11dc1ca8db504ce35c200fc0e50fa20b2448582af01e2148429c8031044e0b7400f81a91b6a3894647807d08f225245fe8e0d1c56239c0fe81ef0e360a1c698401f85921f4407282af044e0b74078853900621484485801f0a9215942b180bb0e5a0844734871b1761007e12982c90fa20394157822701e214e403480310a6a148400f84e704ee02ec49282110cea1c6c25c8a271e4604bc3008dac84ef0b243e880e5055e089c00f825305ba0b9c078853900d200c435b8f45167209dc121818103623b847df427788f207a46184227997e11e410c40f1855e1f44164890b0f36089c20489250d6e1acc2ec811505ce047c0f58c1881cb1f44164827701ca0e441478253118a3eb433886b70d660edc07885d9022a0b9c08f81eb08f2303a078c2af0fa20b2448585210a7200c4034829b13ea0dbc779877f153a285c078847912a608643d882dd0e5a3d12078cde7059203c467283350e3612f2147c0e5072209dc15787d10592242c0d480f302fa01a414d89f506de1dfc54e82270a4200c425e86f50e361ec44738953045f251c6df4227835203cc3e881ff83fe17620bec53902f9039613b82af0fa20b244858227035203cc17b80e51b7225344a38dbd1b7e239c0fe865081cb0b7448582c9035203cc3e8895312962c246c48e310836239c62681fd01ca08ba113c277055e1f44164890b04a6089c35b828f08f2254c08f821904860b740e68e0d1e8a1cb43d880471e4a2a4a147c7d104ee0abc11386b30d6e094c078828f1ae60e646f385f11baa16fc19a428f8fa209dc15782270d6e1acc0788253059225344a3828f11ce0afc1cc8cab05ce0b742ec8f4515ee14e215fcde7063617c442b8405198630d417381e9048503c6164801b00420afc10c8c0f03d603c215fc02100360b9c16e8dda851f30dc6dd8d75084e215c69c422784a60b2405d89250422199c33a8679118222ec3cd840f0a4214e40188227051e0b7466089471989089e23c8226851f0a3c6b98399151d0a3e38d894d128e36ec6ba885510ae0e645ae8ee9050f1d9425e42778fa2242c23b839504d60b9c17182dd04ee35dc6b98c69128e0a8c6ba85391b3e22ec2b2892484ef11dc4858edb1f5a36e40298947054636fc13ac539117e1744056426b872a11dc164890b198e32ac133cedb1f59098e59a86f30cc21bc2127c39508ee0a0413f8263049e2cd4120850f09de3b6c6b742638b12167c2cd8da30b72364a127cdaf0b3a162c6c885b91b4109067838b3484672be459a422f8c9a176a115c4f71d1d089e3008e0c8433047c24b82f684231c844f0420f9b7a0b9467c41ef850209f4455887903dd07fe2dc85dc83fb0a0413e887f116607be7178e2919f2254c1728dbc837b17e475041a983520b9c17282e917262dca0d4ccf116ae0bd41788cf712a6331a0cfc28104fa22cc43f8b9905ce33e20bec79b07f202b208bcb350b5e17042ac855709d63762081c8c50c79037e23b80df01b232fc17b82c70211037e1ca80df0f820b2467640df822e09f413a85390bba02b43cd85d9004a07240e7832711ee0d4445f8d028137010c77f40798dd22cd202dc2d1048d00de01b84ef0a4a01e413682730fb6016c3de8dc705a605f203cc03700f213b404d80f30f7a149406f409b80f2067c01b84ed02fa016c081809b0d8206a42b586b50d4e30f45bd82111b2106a601b86c102fa016c33686650a2a1bac2928dc4833f00dc276817d1456067a04dc09b0d7200dc276817d0e5a15243de8525008e3b7a04dc03709da05f402d809b0ad619cc28a81a90a4a37140de861f1b8506f6303862d111e37220d4c03709da1cb42798037146a289471d409b82fa1ab404d803709da016c29286091b85026e0be86b5048606c435986ad0cda198401b84ed00b61ef42a1902f014a073404d81bd130e223c4128607035106f635688290c1206a66878d8f079a320a081c03700f213b40be805b0f7a040c353856b0cca145437489810a4a371a081c03700f213b4081819f1d0e126c13b8078833f00dc02d87bd0fae067635f8de2820700dc276805b0f7a1b046f182f30fb6) (ReplayFast.packedGroup 6 0x640558989171208dc11480dd186105ae021854903da03240be85250a4e348c107816b200e006410980ab13121b1411b822901ba30b20b5c0430a9207b4064817d0a4a348c71b84ab0d7e084c68e86ad02d630f40d286a30411084e00c804b015626245c48239045230f2107c00f0072401c09586bf187e07f631a8f9302e507de59a8cf082fb032400f817d033d074e1cc81ee833f00dc7f6855882fb12ac064801f006e1f7c48582cd04e61c7439a82db19b22bc435982530176074c38940c9833e1f04064817d03ee07f46e3859b16fe1b1410740c98f8205f40fb8595121607b4064420f83da08b462041fd89ce1f044858551059a0b74594809919b905f659a81a10d521a9c0be41f78f82007c16682d919d9067e0cf851512161f042b886b30d6a07b4626419f803e067c0be89050f82154416682531c0e337435f82db04b2401c2748a8a83df0d5409887e716aa10fa0d4c90b0f8238920cfc23302fb242c3e085511c1d03c60788242823f01ac0948f66822f0c74408410b855a02b2078c1b1039a3834034802f0cc50396290855a81b33fcc59a40b78a6e076405640779b4a37542f8405389ce3a0200fc01f0f76014c14e807708ee0ab41648069016b0a5c7918a85173d01de02982e305d60bbc00f87bb05923302029c053003e00dc3dd80d900ee039435b86b3016a0b3408a80ec816b02dc17882f3016a306a05bccc1181e32ec17a80ed016e2d32072c07701b2014c00f87bb1f5a249433e88bb0592042c07280f1119e045c179840b118632aa08bc20303d2306a078c0f11989042e00f87bb04d6234c078c2f319e9039624b840f18a20a9c0e6407781b2014c00f803708e611e423b811f01e2039408b807681cb11e4239866f0d6e1aa4359824301da0b340718951129607b460f80e51839038e0768b51183202dc66d40d980a60b9c172810b08f211dc071810b08ee11e400f805305ce0b9417480d9022f06c4706802f0a5a37f2085c01f00a60b9c17282e901b21eec1538c7881b31eec0788b6f0216045c0e680d91b6e233c0be8fad1ae6230c205417d8d6e1aa461982131b5d036606c88bb1b5e249410986b71865045e4698db711761a6447f410b81e231e45e78e4d02163eb403b83c91ae5042e35b86a90d6630cc12181eb1c6903c623c847701ba038e03b86b70d52090a03bcfad124a22ec20740539216007c3dd805300ee0b9c17282e305d237fc5cb8c911b72020406e80ac80ef014c485801f006e1eec03b80f10216038c05680dd022e0b3467b82f3198d045e0368e5d09d62ce46f682f31b2d042e485801f0f760bbc081c2c919ed038e071801f0f7600dc48580f10592316c0408b5681e3045417a82cd19ed038e029890b0592336203bc0531216007c01b87bb166a01dc17982ef05ea038c0788c891bf233646ce8b8100fa0aa420c894b17d635fc1fc8e0481e3038c296801e81c7007c3dd80371216014c03b82f505de0bcc13680e281cb317c40f40e3815a130c06ec47908ee073203bcb3519ee0b3408a81fe80a70b24485801f006e1eec13e826d00a633dc17985c70b8616c46638cf10022338c4a8894b0aae33e467d80771d1e0dcc1ae8ca880ef0a0413e810a80a7242c00f80370f760b9c17282e9172e36e423c80531f7a16bc7078231016e3132029c90b05ca007c3dd82e91b7211dc23c82e319220b9c01b827f1612014c2ed82a705ba01b40e680a70c9a180c01c40539216007c3dd82e905ca36e4712894b1c622c2429085490f6a2a4c53e8941103d007e140826d12160b2400f87c100a601dc072866f0ce203c417382e505d20b745cb84c316622cbc23c81f7189a107c20d8d671b120edc18881030d4e15a406e80e31c4a00a42cd8d251bd9040e3e082c9121629b42a58f45201a1f3c1b240f192160b2400f805300ee03943e0828104da33dc35d8789098633ec4a58cf10d4e1aac078407780a6040c00f87c10592242c140826d022e316c67b8cd90d760bd413584c300ee2d5a08bc0530206007c3e0890b04da0b9c17282e9172e130c6ff8c9108f211dc040858681cb0a043e0811714da090428a81a9031e03942cd817c822f045c12081a90b1205f671282e919e1045e08b82e705d22e5c2bf8dfe822f33dc66c82f50afe2d5a072ccd105d237b2029c103003e1f04164890b04a6014c07280bb124a19e445d879d0e42045c2a485710ad61ed45ae8d31152a181435f84ef10fe18ea08bc05301ca249445d81030f360ba400f82810d7609ac33e825304fe03c419885090a1e08246984103850209fc13e826d056a0bac171826a81cb014c129801f0f820b2435b86a90d6603c407282e705c60b747a2900f0a9625bc6458b87010237ba078c103003d014e00f80530d6e1acc078810385d20bd407681ed193103c602986b30d6e007c11982530f820b2407282e505ba3d142a58c451b46382c20f88571a9d03963e08ced1836337436280b50aa20442029c01f04661f047d689250cce19e445d805301ca0b9c17282e316da14fc127840f039a1b1423c8dae81cb007c3e082c9196633b467a83950d8a252c24b8cc080a7249445d88c10cf2199c05d8fad003e08cc12982c905021e3435d82e90f0a09ac2078a3700a611e429f81cc80a732fc5768cc50e26250c4298cc2803f1f4400f8b3500a60abc07286a9124a)) (q (ReplayFast.packedGroup 6 0x2a4c3298ef314fa1fa414a8335053a1e5c76540978e56032405d8419082e069454a8a5514c60c6439580c9082e02ec20c81a5152a29545318a931de63de41c8809508f2046423b801f07321fcc19a85f1062a008430c809701bd06ee3d08295053a269a074d06115d5032606480bb03da242416681a5153a28741ae843c819303241cc8095017603a443c87e5119e1c5c0dd87311f1d06ee2b18b2b0022139c27b8e95215a3dfa074c0c9072201b404a8e51121240d41ae80e90ac6403472e801103ca0b0c27b843d1c724092074c0bb06ba3ccc023860f025628f47bc8f55152a05ec21481a4819301b404a8e510176032450d8a6501d20b0c0d2c72b124103a650c8f7901bf3ccc72e40c9859224240dd40bb812a14e405d890901920694728806d040e083c14e896f01be003c01c83571fc204b47978dcb142e07940748436841f083c10380c901762424164808d1de6285c0ddc35d086d037e04a81a51ca214e44b78013017603240dd80ad041e081c484801f04a60b2410987b90f36037c18d8619196d084e16480bb041e081c6f08a9d143a0d742f0420f812a14e40d28e5103c602b40d88f0b0176083c1ab8fe110e228147c18178841f02540d28e510a72078c4b78013015a081c06480bb1212007c0dd820f07de0fcc5d3825305921864663420f921217c41fe82531aed081e04a81a51ca2032405d853907220e641ca81e312de06ec00983190be221e43f2871b063a20340fbc7f71549069606480bb1212025429c82c7034a0e441cc839503c606ec03b81dd00860d745608efa83bb14e408c85868377242438587010fe61e643ce88790f7223246f08ad912ad069605d835d019202ec48482c7086e05f67338a1a8193025423c811902f902ee0d280bb012a032408c8479058e007c16c81ba83b700cc0958996837707ac1038c0e834b02540648119003e405a064c0bb012a14e400f80c903d6161c0d281a9871612820d2c1a5012a14e405d80c903d609ac2c341a58176007c16c40c982fa02ec04a853912160b340d2806b0352152402180c9210a031a0d2c2cd037601ac0d241bb8072003c68e8043019204ac30288fb143106a604a80bb059a242c0be8539003e01ac0d2855909f213ec0648a1914362724830849314d60be41c8832d034f06c455040c9887a0d546f380c900420f720d2c2cd008a155c3968b45018d05b674c80c6817702ec0d280950ac61cb42a482c9121639a454a8a93153a3de47798a1d034e0e542f0829b000e05b426641a7812a394429c81e90b0d069604a85630e5a1524728817d0592242c03685391cd226ac064417d812a14e423c84770b0d032621d8399072a379c0f183dd002602aa05dc1a503ca02ec3dc801109ce0b2448580951ca214e40648587180611dc019817d0dea12ec5138395035610ea0d2c06d012a394400f8bdd03b603b20bec2c9072a119a064c01101761d4404a841d0a72193c008806d012a39445e08b5d1e8a186c80682030cfa19a470a82ba8177242c04a85391b3e2cd434380bb03d2036437686ab0d4a3d143048c468177025429c8d9f0d0e2cd4008890b1ca2007c2c38c030dae11dc2f385fb16ba19d457a860918fd025604a80c9017634c448587c10a960b243da81039e9e101a05dc03701760d744848095166a007c3e082531ac2359c3ef8fed0e9e350c6b5858d128635343c48d6c817702ec484801f06e609cc12b87c10fbe094c08140bb817602540c4416b8e421fb454f40bb81761b1423c8095166a032400f890b1fda1f7c0088285094e36d412986b311e234c205dc01f202e1b1423c8095166a1f046d74095819202542a4801118ea1afc00f890b0f82152c0cf80bb02d61cdc5ae8f4502fa249433386e9034a21fc0d3417d819202542a587c1003e15240cf80bb02d63d1435f81a1035105ae485887d04a638ba05dc0c9012a15245e38010812b02ec0be890b012a1afc064825303ba05ac0dd8e2883bb007c80280bb04a61f0448580950d7e03240d48e0f03771a1c2b486e88177032404a80ba82fb0254064887d01773d140d080c9012a3d140be8737121612ac35f801f006e0b240d387df04e60b546788af30175069e3e08037164a06a405dc0bb1d4105f6485809502fa03247a28b5d0e6e21fc25586bf003e06840d28855200a06a20d2c7c1006e007c5938e291c42217c05d87df0e921c4a0bec87f012a1afc06488a902d615a412981a11c5105ae35f8e0902fa384204ac01f034a025443f84ed0d7e1f040b58de5200a378a0b5c7c110fe1afc0b58fed1c41025635f84ed034a007c04a87c10fbe378c0128e06812b069427686bf019202543a787530f82378a04ac4ed0d7e025443e8e09004a379204ac71f09da1afc3f68733034e004458b8b190e26146c04a41a78d7e00943a887c11c0d069606481a482d71d4c0b541a583761414008416b91660a0c28640c9806e0b1c0d2816b0a9a032400f87df1fda0cc4139828508ee128416d8cba834b15bc0b5c0c9003e1f7c13981a502d6145472481ed003e242c16681dd05b630820b5c0c9003e3fb40b5417d8d521ba4333892282d7007c064817d02d624240d287df059a069c139874f05b633e4668887d0b1a07da0d2c0c9003e067a0b5c01f0192067c2a4804303da03240be85250a4e348c0b5858d09de2cd481f9007001e) (ReplayFast.packedGroup 6 0x3c740948f6908ee0f7206ac08f03da19bc104801f058e19e4337857505b2284a047c097012a058c2a485631216011c396808f0f7219e433a86670cde08bc7f389db1ed1023e04a81630ac608b43fa816304b2023c04a85630e5a011c48585490cf219d4333866f012e007c0d48f410f3600c422b8b350bba044c06a847903d2093c25283ed03c106a63ab80950ac61cb4023890b0a921fd433780970b5e00c40d48fad03c208be7398f391cd1078667f8131025601da0d4c09700621cb4023890b0fea231c0d483a7026233fa0d4c477035236e41178db4811f02542b1872d008e242c2a48667012e007c45f88bb0062099c471840908ae11dc59a81e10bba1e4c04784a106fe0e1418a8355072634ba047c2a3011d078604b8095003e044c06b80d5094a07840db8b0484cf19e4333852d0a8a1eec6ff42598b72058a101cef31ce5058e3378095003e00440b18fc50226173c23c81e90406242c12784a704de0b2416a838d1305093e61c8c31186622ec4a38c36845b164c04b4163802219e433a86670cde025c116816312063da20b1c097121600c423b8395059239cc7798a17049e10ec0b1816903f109464fa823a849f242c23b85e11c5a10e211dc069025e36b211cc4e7046108b600884e7012e08b4118ce810efe2a243dd8b9e845b08b400886750cce025400f8601046108de6988b5d10fe181431c42318cf219d433788f50e4208c43fa86670a02140c4498b2d0672386470a836117b508c633a8776845b00444818096821f00cc00884e700da043c5ae900d097618140f28e4b144d08a6021806b1dfa1e82113c0330e3212ec5138a311e46028c69481ba84332d747a2861b0cfd085e01987191f65084e09589f0841f00e475f904100a906a600f81a8840f0a9427241cb8a9202ea0d2c01304a103a673f876d0a421ee42ee40df80863c3c4db8ef301931e8453583911bce01da05dc2a50395025e05d80df01d20b3449080970a922a6c78d804306d5025e0d280e90176037c166892115363c6c54a8f791eb61dfc04b80430192025400f820f0456081c0f6812b02e205cc61f852300a2012c5fd84f91c31083e2ab8d111caa139c38c803309d62cd43664207825a010c0f6835502e1069605d80df0f76025400f81a50a92155c02a84f90fb20b6410341a5817603a406f80430f7607b44de40cb8e32032a0afc893042d037e0d280e9012e03243f680bb012a007c10787d904e60a143a288910ea21d2406f8011152a15242b2855f1ef2272426c83db0c0a1ffc6c383e90bea3eb41b6815f025600cc2f58027079e052a107c1a501d20324109820f07b617d210bc7330e3e1d52107c0bb01d23de41074213834a025472880e9019202ec48581fd0022139c072820f952a083a072c77f1ef203942798b350bb107f62a480250e9a2a5438c843100661dfc59a89590bb9069603680951ca203a405d8097003e34c42b18e5d16ba40341dd82c305aa18140f284fb124209bc54a8a9303223d6c7798b2b025e0d5474940e9819202ec3dd890b012e025400f872d01ba03a4728806d0ac639747a283bb0c320b5427c84fb04de1f640c88b2b06aa0e646b38fad1a5903a604b80c901ba1cb405d87bb012a007c0d2854903fa014416d82070fb213e429180e8840f07b4166890b183633dc35b8e6b041103a600f872d03fa014416d801b034a15240f682cd0086032405d8095040e0154095817301d2275a103c7bb09f213543ec8ce683fb06942a480970e5a07b416680430192037439486f501761eec04a801f187e0984270861d09ce13e43ec81f703fa04c481a82dd1d82306a0fec6f5012e1cb406480dd008607b40d28c3f0e52152427084e7003e02ec04a84f90fb20b340b989d7110a163c25d84b503fa000c29086b9173617620fbc0330256273c0b941a583da0b3402180bb0f76242c3da8a9b1e363c3a06ec72d09561ca43f68095112608ac80383171852006c02887ff07d2361c46d8fad02be20ac2f840c98176032406e8a9314fa0a947b940dd81ba032405d8717121602540d2892101be1d3416182cd09ce1524728806d01d6003c587896f1512148441041a581761eec48580950e5a06942b185491c39037606480bb0e2e0a7470d8a851e460232064c0bb03ee032414e8f7305920cfa064c1f7019202ec10380dd041f0b2449040dd8a9202ec46787bb1216025c04a8a9309b629f456989410a4203744ab887f0456155c583420783ee032448580bb012a1d3454d8a931e3629f472a89410a4225bc05580ad0086277c0f481cc83ef032405d87bb1216025439681a50a92158c02181ed1a7a3dc40798e1d01762a6c5498f1b14fa277c4a085210155069639686f90176025c04a822b1efe0694555829d20e63dca0d2c0bb119e1eec4858d3310fe3dfc2908a2901ba2b544ab40c981761c5c3dd890b012e003c01582c901921ca437c872d200e3dfc5528aab09b6163c3da8e5f0a921382064c2c9017600ac01c80c90a42004c38b88cf0f76242c04b809512422a545498a9d09b627244b1865314fa28745698de71ee60a7406e895707ba20040f68e510c4a02b206fc90b12421d341668f0881bb025423c80dd11bd032638b87cd1281025e05d8095019211cc23c847701ba04643dd809701be1c6443c87e5119e07dc40340df8e561c641648de1152a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5425d84b70e3214847368d2102f108be018871b132905f6022845682b32cd42ee411d859230bc14d4097858e0e540be8e58812b05f421f408f870e289a03ec4f70fca21ec38d8f5d1cbd014e6888ec717dd007e0ac809500fa007c7998ed31572093c81285f4803f242c029847700fa047400f808f0ec6128404b833b11a2094c49286af0d6e198447b8c37045e2e42129c8d10d2236fa117c05311a2007c08e807d0ec6128404784770cc223dc6df88570d6e36ec61b887f0f05025e08e8de702b201f46d282490be20e4412e8053012a1cb448580970a9208ba029c159012a047403e8da5012e375412480531bce01dc1c8890b0e5a08ec12e836f0a922cfa029c11d00fa37540ac8095012e3ccc51a8ed31ef2289455c8a95049e409414387f300a62d6a0acc1ed012e019404a8047023a01f41668557018e094c6d889b6812b047403e8da5003e05640478de70ec602540f6890b059a097c1c88077063611dc250836905b6303c8198cc684bf0254166890b03da025c032815900fa1b447798a17087610fc23b8468812b007c04a8563002213e40ac807d023a13ec1968391012e00c411d89f50efe09741a98ea315d1097604b807d04763bcc50b82c91216047404a801f1dce10fc2f0811303ca3d5c30c80ec82b3025c018807d023a02540ac8563002213dc03482c9204a2ae42c7906105360e44751903482b30d744848097006201f408e8095008607b416682531ce2152402a84f7204a2ae455e858f143a3aa421e843f1baa38342398391081a08140ac8e5e84a707b4021809700ca0b3411bc5a3018d08b60dc812b005e3b847a841e19c320c520d4c3df07ca0c74464882c830b2a8425484f280fb025c03e80b5837239cc55080c513f101f60958097005e02540c2807d121602d42a481a90ac6011c16c41a9808607b47878f25136d02d604b8069016a00bc0d482d5098a0044513828e835308dc2ac407d823a06146f3807d016a0cd447380b91122224c42e8857023a379c04b8069003e242c164861903c233ac0d4801b187d061603e80b5023a242416287f301720e0c1b9828504e6097c12b825d1162094c164864319d6183c26f407d816a047404b8069030a1fcc19a88e701720e9418a892b072201f4484835d04a60b241168e1f053501f605a872100fa266c4494185812e01a4095802f030a011c2628a2705aa0a3c008854912160b663968cfe85ab025c0348fdf136e07b47b54185858a025c034802f046e025416b81ed05aa025c79289b71e1e15240c242d78ac60eea16ac7370082010c417423789ce1c6c74a8a81144a010c52c8236858b02d404b824f1572163c532880b051e0b061498d0a849f1f9412742bf8e361fdc43542af80220a3e2738e94850f00442a48d0a850b1fcc05c8c2315450a0e3bf826c8503263c13eca2704d902d604b87bb00d20a9c16480b484ef1cb431442758a5a3412127c90910f20d74395884481ab1c5c01780d481bb139c06e411d823a096412740f58e32356205fc03100ca03d404389a9135a3e6c3bf80bf04ce12e2136c7191a8d09ae2d985c50021099e273854900a9096682d8ebc84a307b40f740dd8e360372104cc2f0841047612884e7023a1be404b82c9121610841b78a9d0f6e1524104829284a3094451386f701ba025a128cf23049f108404b42098aae00420dec2cd0aae2ca208ec0970df23f52047c67d011d037601884ba81ab14b425e407d8fda023c04b80951216249403482c901aa047423980dd04120cd403e8b2d03520a9c43b801b0252369414b802f037a27d2104c2c906aa0e6470f812e80fb023c3f689251216035408e801f02c6129c03e887701ba11cc164809700d2025419a81a9003604a46d2813b005e17ec0e881bd13ea0a5c56d829a837b30fc7ad8a5b132e30ec31c804709ce1cdc41741a999ca17c450d839105c101f64858097012a007c41680b907f60fac1fe83990352044c03e40dd9216023c04b809501ba293c7ea852f0eb234d208ec90b011e249406a87ed012e047406e88931faa06f405c411d803e242c047892501aa058c10487ed012e0474416831d068e0cd40178355037a1be45ce411d8592242c00f889103c2047439c873710b20b543048cea83c30b244858095003e186442e8cfb19d625244a5860919ee33c43ec85cb0b76156208ec4790592025c03487ed012a007c7a98605045a0d54234841703c20cd4095829b04e20474495824913ea0b5430f80211eb630ec72e422d8592242c04a8d6d195225244a582dd1ace3ed46b041e182c60782104c2c90fda331c16a861904e21ce44368d3b112607860c8846881ab1fb4047847701aa0e541d98d76837b242c04b806905920edc1cc812f1aee362c1b78949153a1ec20d4c2cd177d01f65b58c6d00fa2f2a0b1c7ed112a0c3206ac01f0942035444a882c81ab007c64f408f811e19bc10480d51216058a0c2c9e70455058e37a81ed012e019402187f50cf219d4333866f059a1cb40c2854902c506161668097006207b403280430cde025400f822b13ce139c27c84fb15020614098832d1f5a0b646104185812e265c12840d59216035439b84ab011e19d43338097012a007c0d4854905b23f5411581850eae06f20d4c2cd03da025c03280430fea19e433a86670cde058e06389b9136e22147298a1b073a) (q (ReplayFast.packedGroup 6 0x34c41c18f850a920044320823d006e2eec1dd836084e303c400f821f0bea23b416280330dfa1c5404084e700221524137804709d2056c12b827113ae163c7698a65110a12f417085210a5a181420888330f5d09c600f88a3166a23b41dd80f1008e0b1438f86fd0fe60d142fa82710c0a108c2668f4f06a109c600f80f1047a05bc1b08645030d095e040801f11da03c410f82c50dfa09bc12b8f3284df013c01b882e84af3de454a8286843f007c04080f1043e089c43b860b0e320c4412b80331639095e188801f010203c410f8227114a22843058ae9206a0dcc6ee8f4704e200e4595806d0a160ddc58a8eae844f0cd44768b2d0e2a1bf4188811d144e3ebc7998b590bc6188433085fb206a3d1c595421f81e20cd400f88ed0102223c5968715062204745138faf043e40d47a383811655087e00f8081111e03c419a88ed165a1c54188811d144e3ebc38f83bf0fe600dc1c082d709f62d7416485e707760d844d2831500260e447a38226823b3a5c1c640f1810204740af835504ae087c1378b5d0c0a03c438c8311006e158c7258a27071a3a04728810e81e304740af80f104de040400f821f11da223c04081e9093626144c380371f6903c60af826f009e087c00f8081006e158c16483a503ca07a417386e70936044c29682a701e10e96137815f003e047416483990e6e2f8c4828b5d0c0a3eea1c2c1930dcd09be08e815f059a07b41aa8737073229ac4fa8ef31eb6285c4968b77087d087e04080370102047410f86050e320e4c1aa801f111e09bc02181ed125a0b3475689d71eb641cc50c843f086a2414239847507a20f34373876d0f723eda137c15f023a095c10f8605070a09bc1aa80810ac60c44152839b011a0b9c4fa81e51d150e161e0836d940e031457e426f8c0a010402784d509ae3ab41908054843f04740af8737003e087c68e4257823a057c39b801f062e401c10fc23d00a2236a0afc13102be0e9419083c1140e03146bc415f870a17d40af827104de062c08e801f111e1fb41d3815f0e723b244888915047a095c10f804d070a2cd404080370936044c6408a4f0abe01d4075415f84de007c08e888f01020e9c01b8385166a23b41dd83bf07060d54098815f0fda0db41448d870dfa2184416818700660c74325864484df047400f88ed074e09bc0b186fd11b608f20a6c03302990efe44787ed11da0d120afc7d302bd0d16392834510590eee24c87d513190ee65138f2304750ede7798e56876728d451280ca874f0e9c1d28355116a3e7c1c043a7874a181410f8641002215241d383c1140a3b4c2bc43a78732087c32080110a9204741c183a50c0a15e42a48355025a007c08e888f010228d451e8f79144a3cbc7aa8a9507aa0c2c32286f906a10e961c285f487370a9c382438587320d5481c421f843e344411484a284cf132c13384cc84530e64096822886af0d5c3f4838510990e3e30585f4871b3a0438c8aa90be904761cc80810e321cac3f483871e62002c08e4387940a0dfe38c86fa851f13ac6a884ca81030204502837f071a0a3c0988f30851f0e1c147801f11d21c843f68b3a871b0e641bf438786fe04b40408a05205a0dfc147801f11d21c843f6882d063a0e641bf812d0102281453d43838082011c803437f803e0a3c16f833b02560c740408359939635e2147c0811572007c43b88a3111e24341ae860b108d04be3078ab48103007c040812f0bea23a43908033058a299476990610b1e007c1ca808d1ce6124c1479030825f02045328ed320c2163c00f88e90732124c1648421025e412c14a828f800e0a741c48b5f16a6401c6f08d0b0b060a3a127c12b1e5a03141ac817681730e447464081871a0e0c4428a6520c2163c00f82c91a160a4c27380b9008607b43d08bef0aa201ac05e839504ba02041bf40b9870629941c68d0b0526139c6f082c9070e1fcc830858f003e23a41c78391072a40d405c8bc7049d0e3e16490610b1e007c8259031052a01a414e828f07110e361c387f307062994830858f003e23a44478f2101720c7419d808d072a39cc095829d2096124c81883890296013c00384ef138a028c61f8ff714c212ec25b817702e618d42bd842c870f0e0c830801f11d21c840988355070e1fb4447839914d604bc416804f000e0c7461f8f4d06050e1e39587e90c162adc1c2cab31e5e3af21c1ced307031cb41ed437f806212da1bdc7b70f6624147e14379805e03cc08981b301050d4647686e70b2e126c3dc8507130d0d3e29880370a650cfe28a8574866301ac49f432d8f5a18d218ccf79152a39a2188c4e709d613bc17b430d8a92158c2758f8485fb1c6c20a8e5f05ef158c00842f38e323adc63b8f2a85e326bc045859101050bb67288e8285d70e4476c42e780da2f72172c521096e12f427487190a710b8e73685dc85c3133478884ca85bf1c8478f42058e561ecc3db87b9120e081216dc2cb008a3444396855716a603043d9853901e61ee40acc4e709d6056216ccb690dfe06d4464875c85ab1afc31942058dce07ae2ee80250bb1021e5138f23040d02160438085053a06c410240c381e6030c06081eb00ca0462162c7f3066a228c416429b80d23ada147c57d096d0a1624d872684e71fcc05c425f8fee289a12ece8503c60e22129c87b0c7229742c78e94849f158c00884e70066) (ReplayFast.packedGroup 6 0x27ea02bc0271a26015a047c1c92081015e4828917122a009c033808f006e379c3b185b909ce015c59584f709f60b340c9811903da36940e486e70406090c7608f868407241423989710876176450c85210efe3fa202bc905122e009c033808f11ae00dc2dc84e7037a03d402b8521099d015e59a8c031b3e07a423a88fd12e2015a07ac381146a28947798a990829023e2dc84e7072a023c39682c9037a025c59a82ed080e152c18c40978e36127a047c3951656010c0f6809704e215443738e6480cf245c03380f50406139c38d8031011d080e48b802701ea0bec0f6806500860b3402a8549018e080c4db416d8aae05b217dc2fb1a621cb41c180f5004e245c482803104760b241ca81f913ea3bcc7bc8a1704ce059c0b2843e87ab04c41aa89fb140e3cb46358180879b101c5ec8e12867b39b447785350f290bee07a8067122e1c6c0188311011f023c25d4259806210520e9ce0d081905be12c823a82bf3bcc11d40f580ce009c48b890501ea057c6d28dd508d21e0c81e823b05920e4419e415f82de0c5c0af416f8fce1c6c0b740f580ce245c48280f503a6019c07a80310e36009c48b860502620bec0218065141224b217dc031062207c61dc84ba83a71f9c38d815f02df1cb4104415f96ba04de16681ed03a503d6033871b004e245c4828da51baa3d5c234903d04760b241c88ef3093e285c4e6810080cf009c48b808101e229d2013c91702be03c4040802701a605bc0238911122a00cc38c82fb0a92154c2aa801109ce019c25d8081006e1cb438c843101a6289c5188f2301462a840d881b5026e39440368011015a4104298853703e2403a033c72d055206e474089691d6e289c46c88cd00ce3ebc07a82e10bbe1faa17dc91702be020401380d302560bec1e0c1b900660efe212826c85f7245c0af8081006e009c482816f008e00cc396871908620bec27380d302560efc54a8a9b15261dfc4e48f1b14fa0b940a5814708220f5c5d743bf8e5a39a217dcb350e3200dc3968f85146a3de45128a951d0212e43d78e5103ef14843dc81ea82bf05bc023872d02be152c019871b129d057e482891702de009c0af81f71cda0bec0dc802f064e147a17dce5100660922157cec70701092629c872d008e1c6c218823d966a1d2a0fbc12b008e1cb412e8069005e33fc543854914620aba0afc16f122e2414013815f0c9e065e02381f70e5a1c5c0cb812b0e5a00442a482fb0066379c38b803702960c741938147036208f454a877f097a0354290806d1ca2042c0548159034a00d401d87d3134908f63c7801083ef00cc38b80370e5a27144e58faf09b63e6c2c782e1097a3a5406a852109ce1fe461241978fce0d5471e415f8e2e00fa061cef71409009e0b78917004e0e047cf8a1e804f05bc1e6816f122e009c192815e804f241448b816f03da0c74095855700860b343968027006e0f5454a8a9b15261dfc7ad89c91e363bcc4f88033018e030c124814700ca004c0d882e505f1009e6f3831d122e05bc2ab80431c6e07b42b98b35120a02041e08327077e3a1481e831508162634013886718e105be48b89050e6e065c80383171a6205bc16681f7047a34c20cbc737122e24140cb8b5d1a3a0b3402581f70452379c11e83530c06361a11ec12b13e2274c4e38d7883ef006c0f6812b063a2fec4f88f5b143210fc1c8903d064a03c20cbc12b122e217c43481f7009e065c273809900660fac01b871909760b245138a311e46028c0a58147063a06c411e806920a108f60368e5101d6043c1aa8249062a1b2c240419783ee065c00841f78c0a245c0958c3b13a6271c4eb858f03da010c0cb83dd09ce07dc74a87190101065e39b89170a9202641f4823d0c0a0f940cb826f07d717fc04043e582561cdc4e289cb1fee163c61d826f06223a54040423d82561cdc0198b5d1a3a010c0f683e5029627147fb817106a617fc11e43e583da04ac18e83e487d304ac39b83171a62010c0f6816f13d5065e48b83dd0a9207b409580330086052c18e81971a3a0f965fd89ea832f07b409580430c0a065a1eec12b0e6e00cc26e84e110be21a400d801d02960c743b080f1174d0f5616683d38aae1eda094c129025a2e9a1e6c917120a0f344e5812b1af10f362ab82cd0e5a29943db43c39eb627c21e0c2cd03da11cc18e8325064e379c24d83bf062a0d4c3228fa108790efe1c88270877704ac38d84eb053e27441a9868303da3e9a1d3cb350ae61bfa1d2cebf007226221c6c06b008600cc80889cb02960dce19283671f4d0d86035871b00861cb47b589b9132e258c0198f5e865304a40989008829f2cd446488cf122e053a074cb3509ce1dcc3b680e90a4212cc3dc874a824b01ac14b89f91e36223208dcebf00aa152402190070302079c08d8e4d00d60a7416583d317dd046e0c09007003240fc75f803900aa152402180f3023604942d9898905960a74169c06b0651046e156811b05a626221a2c181068a139c02a854903ce010c1cb8270868b139c02a85490086344c143c18103ce09c603582cb0b99095e27380550a92010c08e8f5f054600c40c0821f9586218c603411d80ca01542a480431ca626e445c40d381e2020400f88ed043e0b1438a86fd04e204745138faf050e3ccc0698256850f228c47682c50e2a04745138faf0e3e1bf43f98345166a))) (q (ReplayFast.packedGroup 6 0x17743dc80fc80cf0054036800903c6000400f8549002e139c016854b1ca225bc02bc00f201e1194075402d80120054036883b03c6000400f80271a622d7419486bf0c0a2154057863514ba29642c789c71d2a052c18e816a802b00240f18001003e010c165806b002a15242ab85510456077419481e7005626e47e680ad031a3afa015cf5b132e05cc80c80ae802b000400f800903c601ac1658043120a00543dc87c10f7e1f0c3cd817903ba232401587b70dea1be4397832903ce031c4dc89b71eb61df44cb8ef3005a2fbc12582ab13fa267c440817106ea2022015c06b0596010c54d8f1b03ce031a00ac00900d60b2c02189050f6a2a6c78d80c7018203cc0f38586801b0a9400a40098002007c01b8009004e010c3dd8905001a00ac079811900ae019c11585490f3d019e0f387bb120a1b0c033818d0749019e469847b12b63eac11140578002007c01b80270232079c2de8043123a0064031806f200e30fc16582010d86268c60482a5065100ae00687190002007c01b8009004e010c48e891b015a00ac055801900c601c468e861b038600cc441402b8362000400f80270086247448d800f0072401c68e8c3f02562a8440c861b13963fdc2c786e51d36073c0df84e70cfe157400b400d8002007c01b8009004e0a74006402780da158c7288e5d08ca4032006c2cb0e32000400680159c362a147918bee801b010c38c8001003e1eec01b891d12360ca45f7806b13f2208c0068f1b1cf2233c0158fcd1d7e31bc05480710bde2582004c0010f76241439680570f622a4c779802717e6000400f80570f7624140138a8b09d6139c00b891d0aea146c03884ad0aae1cb43d88a950086272403388930bea00cc00480f30f3d00263f680ab015a005400481b10e26051c3778867105204a2033c7190002007c013891d00ae1eec4828a8b09ce005c2ba80710aae1cb43d88a9314fa2a6c78d8a95139200dc4b1894106ce12cc64d80ab015a004c01c81b112623b5a013c0270002007c01b8e510e5a24143dd80570f622a4c53e8a950efe247448d87190196019c7b98e1b01a2157c527896d002631ba068cb35006e39440f5801f002e037c28082cf0fb1019e01380010e5a24143dd80570f622a5401b8e5113920a740d380ac80af00043968037120a0b0c02b82cb00da3944033829d015600cc00780eb0a9204ac023874d051a335a033c90500020b2c02b82c30e5a019c0688f730002007c01b8905123a0b2c728806d00ae0b0c396891b01be15242af874d152a1dfc4e480cb01c6039c0fd8a4e81c700cc036800f1a5202a206fc719006e3944036872d003e005c07584310a02003c59a896f03d60bbc3ec40d1806e3944036872d0f76007c5428a8909b61dfc3d780cb0a922cd400b80eb1b3e1404007889d0fb1019e38c80330002007c01b8e5100da1eec4828e1b150a2a2426d877f13921ebc2a4801701d603b4273801b03ea118c22e8e9510061fb418d40578596009e01c8001006e01b46018e511e1602a423d82a505fd00064828917122a244401380670072015c02a854901be01b40008c0301a21d7c4b7829d037a00dc2af82bb05920b5c39680550abe15243db8a9515263de477980e2837b0a7404082c9072a02340de836f0e5a2cfa068cc0300da015472880d701a200dc04082c910760e540de856b09d212b433d8cad076223ca0decb2b03d207ba000c0df004e015c02a80670072244448a8917069e000472880d701a200dc2b59007059214ec25584ef15de3df47c4400180020794033834f01be01b4013805700aa00e448a891703d2072405381bd006e15ac0f18b2b1a6204041ca8355075a13bc69341bd807201b40e480a7053a3ef416b814903020abc046400180ce037c01380571222245448b8905059201b402a8039037a029c14e80010e6e09bc595808103c60e4c0f74001869e148402a85490e5a15ac29c8fbd0b621c643db8a9515262a743bf8f7914fa28743b988c904060004172420380aa0c342b9898d02ba11cc49c843c81c719dc0718007052d06f61a785491d7e070c0ab872d0ad614e43db83b71525038e02a830d109d037e013805700aa15240338915122e010c06f834f0ae214e40f6808e81bf015406f80e310760974038857081c7010c02a8549072a07b413840df80aa15240f68043011f02ec06f40539d7e00e41d2883b01520a7401b80531ca1015e0138067122a245c4828057010203c44478ae9206a21a41b480950bea1d8c38c8037011e09e401b85b9075e2cac16681ed1d82064c52286e70232305c60e862d01c5023e27381bd09f6023a0dec039037a0e04304806d1ca2269c51a8a3d015607245128f550a423f5c25c408f8ec600e468e81930032023a04ac76315d20cec47688610bea1c7c0308193149a0a1202bc02700ce245c4828057012a193a09bcebf0072258c16489f50375025638d85b909ce025403b87e707320bb478582fb0a423f1c5138fe880ef379c03b8b2b07220b2404b4095859a04dc6f3807708d207b41c8809480af019c48b890500ae0e4c101825107260bb419185b909ce0bec3968a0085f7394480682c903ca07ba176c5b90a0a0944164804f03de07940f48fee84070e4c2dc84e704060944698861513f50946164825084071f9c38d822b0e5a080c0218f9c84072cd43f382ed070e) (q (ReplayFast.packedGroup 6 0x38e7f581b708f621dc0d440d986e61a0a033c00900621cb40238067099228d451e8ef3014b01a47928acf1b59019e00480690002007c2a48017001208e4000801f00ce011c0048031014a032c57b8de71b5a3d7c6d28f23036e0a8c23d88d1141a29fa065c0090002007c3f6889314163c6409881f8814b011c018812b202206cc7df4067808e2cd4004803100ae000400f80670a92155c08981f501da113c0348243030206c409590111ea1019e023800900621cb42648a35144a32f40238001003e1cb42648f79152a2cd402b890500ce16e43b3811303ea176407687b90d29019e00480470e5a13247bc8a95147a2cd402b8905014a032c08980668197402c02380651f310296023872d09923de454a8057120a03cc033c5dd0f721eba02bc0090002007c2a584e9080e28d47bc8a25152a3b8c73a401581ee1e7a004c001003e2474004834f002a015c033856b0696005a033c001003e005401b800900ae1de43c4878d09561cdc0338017033e1d4413f82e905ea143c698900700b20b2c052801d1c9a338407c8ea111a20732033c4ab0002007c00a80370012015c3c2877904660d3c48e818f0ae234c45ae83110d7e2c5c08140578002002400a8233003e1f041a7891d00ae063c2b585711a620c440ce4057802a000400f8057019603642a8804f00cd03660658001002a002411987c1120a381c35f86c51a620e0c165806b027e2a6c7e7818081970004065801480af000400f80170012005411987c101e6029470b80570d8a152c70340a5800200543e089050086017e2a8879e80af017c70b81431a6100560048001003e00b400a85c50b66005a016c5b10b86005a00ac001003e00b401380150596015a00ac001003e00b400a8017001214dc1a7891d1236006c7be8e151a39015e0048539002a00b41158001003e1eec29b8c15069e148448e891b014a347430d867f0bf61b840378057072e38ca052c01f002e139c38c87bb003212d4518877f01462a243b78b0f053a39340d3820e80af007c1d08471038e1b0c0d7846519d900b600a8001003e005c27380090a721eec29089050e5a00b403680570f622a545498f7901ca29f41c08d8d0be9015e000801f002a005c00485390f7614dc60a834f123a246c16180ed03f607d4228845d00ae2db45c688f90d86293a02bc0571b5e1b0c3274057843608546c08bf905160294646402d8f760b2c54540158002007c00485390a4224142a48015004e1cb43a68a9314fa250454a8f79070207f42fa40158a92000400f80090a721c6460a8521120a010c01689911f2e0052016c7bb15363ae200ac719120a3c6c16587bb003e1ed40638a9303ca079c53e876911a6054a004c001120a00b402182cb00d603f4094849313f23c6c09f8fcd01b207fc0008009005a010c0358129092627e448282cb01c6015c07e813f1f9e3c6c7e68f23141a27d43be8f5b21161cdc25580150f721ec437c81bd1a3a30fc42f8855022e04c418486e5063a0c8c0e48721015a1e2c41641bd8072006400e80ab01520a743bd81b103923e5475040d9800200b4021806b0252124c4fc8905059603f409f8fcf00723c6c7e681bd003202a40e481d501b106f6000801f005a010c0358129092627e448282cb01c6015c07e813f1f9e00e478d8fcd13ea1df47ad8015123a246c68e8c3f10be186c08b81310dca072436e80a900e231ea09fc7c10aa21ed208bc01f1f9e3c646d288d110fe1c6c08b83ca825300b4000801f00d6010c00a8391072e379c1b38ee9062a04ac18e901106b103f60168001003e01ac1658015152a2a4c4e48ef309260a5c1c8839707920d9c5508ee880af015c7a7838081c700b4000801f00d60b2c0218015120a03442498391072e379c1b38ee9063604ac00d8e79200e2a6c02b40d1966a010c000890513f20dbc78d8a9d00ae016406087b501e61ee43e084f70bb901662a485510455015e39683d2805b03447288001003e00b4396806d002a241402b84e709d6056400b8b350f7215243d78a9513920164095803301be07d474f81b1061e090c007844f01cd037e0da8d1880b3000400f805709ce005c01680d11ca2157c275806d01c5015e000801f005a03440238e510e5a241402b80170a9213247d78f7914ae2a543d787b90bba1ae459a86090c69015e000801f0012005401680d11ca21cb403685b9083a015c033896f01520164026829d01be2cd42808d9f11161e1c44f80fd0d2606240ef8129027e1fb2094c693006606c400f847b1a32077c4e486e1027e28441cb81a88207219442f871281fb0344728806d0002007c071c91d1236221a06fce5100da007c2dc8057015206c403380590a1606143a88c0303aa03646cf40d1800200b4065c72d120a1f042a581030f5d00b603680150002007c48e891b004e34c4027815709de30fc01680670a92159c15d80010d7e007c019863514ae297426d858f1dc612ea033c06d01d6119471a402d89de1afc0828e1704c611ec0a18d910716082a00ac001003e005403380271a6213bc016406780ce0054000801f00122474482872d01961f043d78a9515361dfc53980d101e6385c274883681a301b441d81e312de27a402b8ca10eb215aa065c06700120054036883b0002007c0f1890503ba394405680b712de02bc0d880d90026402409680570b72) (ReplayFast.packedGroup 6 0x88e7e68e5084432c0c75f416d808a05b20a6c14d0be904be398812e840f0de472840c9840e032210dc033044106162758184842b1cc47ac420b859632e2101c1b9061d080601b8e6083fb019442d41f980861b920f7cb9b1ca107a60218adc83bf34a475f41d5854e398a0e9c02f0b3106fe3958ab6837b122c07841b780023cf20d6c8ed05890566274815882a323b40a841a7868e40a20d0c0f1067505860b087ec833f03dc112419d87ea03c20cacb350329062e0218ac282d30004237415d925e03c202cc0591a61054e00083a6828b00043ff413f915a11a2093c321079d04766f98b34822f0e5c689410380023c0a080c0011ea503fe0008be281fb000443640e38dda2cd2041c0011e5101fe0008ec880bb157c20e4057800221ba00dc00110e500560dc802f07c5002609581b9005e3b8424140018002007c004805700fe1fb400d802f025600540dc805d00d20a8c18e8145138a272c79189af136a2fbc14b82990116020c1b382c3072203cc18d80210a4e397202ec009003600540dc812b005e0c4c0048015054601a4000801f00fe1fb44da829906ce0e4418a401580ae006c095807f0012000400f80150086019402e872111ce058c071816b10aa224468e800f0096014415a824505121214205870301f73f3c4fc40e380ca0c7402fc02f01f50176004801500ca010c00d802f00fe1fb4000801f0a5a1c6425e8a2714623c8c56790370359005602e80570012000416b84e70462005400d805700ba0b5c27d807f0e42239c0b1819080bb015c00a801b02560024017807f000200dc35f805d16ba181442a816b063a052c0518a61062218d202ec00100122414021805e8037005403f87ed00ae00240008905003600dc0718a0b10ee215402e805f16b9038e000801f001201fc78c801b136a27d43bf8ff10029006e000801f00fe3c6400a87ed00ae002448e891b003601040218d1d187e055c2b1831110aa0e6c3908a0b083a0a8c4da839713ea3c8c52d8a0d01c607d40898ddb00e6258200dc00900fe015c0188001003e3c6409880150fda006c5ae831110aa07e41cd8a0a8037002403f80310002007c78c813100ca04a44cb8a85137227d400d834701ca063c165885a81cb239c29687191f91006e4da8008802b01fc02b800900022414698838300b2005400d85f4802b1f0400a401b80ae000400f83170e6e01fc3f688931b0e0d9c0988363200e006c00c80091a6201941c1903f123a246c115855d149e062c0948471138a17f203fc0570012000400f80fd026201fc698838300ca0394017837301f704a45be40e580ae01fc69880fd02620024000801f023a095c27b871b092901fe07280ff00fd0396000887f022e0174004890500bd01fe000805710fe045c00f8b5d10aa039435f891d0342057468d405d80021afc00f87c100ae002448e804100863474080885500ba07d403f81691aba08d407d407f9896090411f823518862d0403f8ba081cb000408b86bf003e1f0443f80fd00ae002448e832301ca01040218d1d0202215402e81f51c1a03ec0b481a1189503ee6ae8bc5048208fc6a5807f16cd0396004806901fa0004004805710fe045c00f87c1120a039402f8b5d10aa017430286bf027e054c081829315ae139c31d405d8d7e03ec1318e21171e0bd402e812682a7000400f80fd06462414004811700be015c080887f027e040c5698ad709b61df4771868a827f0c8c7068487063a23242068ba9053a40ec821405f8f8203dc02f4117800221fc07e87e701ca015c004801f022e010c032813f138a289c552815300621c6c7298e5f101a201c4dc89f505260c744648ac31592063e381848703a5054e0048001003e00bc1b98926827f002408b8065008603f409881298062263a08bc00110fe015c0048b5d05ae181427380310e36425472f40fd80ae0024000801f120a03f4698887f01fe36b47af8acd01a23c8c15188d11a26117422d831d141a2b4c1f381b70206158c21541038f821afc4aa40ff80ae2d7430280011a6221fc004801f005e0dcc0958927014a028c2738a611ef60b5a07ec0090002007c021806501fa00bc1b9812b124e40444e540fd8002007c07e800900ca010c6f38dad1ebe2b3406882cb13ea27e479182a311a2344c22d831d0efe1df450683e112a600c408b871b1cbe2cd41a28cce81fb00240328001003e241407e8dad1ebe034416589f50546234418e877d0e821bd407f40fd8256000400f8373001200bc02189271c8e2712072c00900021eec38b88cf01ca0b2c5de40e580021eec01b805700120b5c2738a2e814b18e43d6814a80cf04ac1c64057801201a40528067008e000400f80090e5a015c38d8031063a032c068cde706ce36945d34067808e000400f80090e5a019c02b871b09d600c406583671b5a3ba47af8f2307220a8c4688181141a06dc1f340cb8fce3dba052c001003e002402b803106e604ac2628b7c80af000400f806709ce005c2a484eb001200c402b872d120a1fb444980a50abe034407286e100d2011c07e80cb045a239a07ec721105a17d418e812d10162a42072c001003e247448d8a4e81a31d341418a94814b019c2758001003e139c00b891d067e15d428d800900ca0b2c06882970ba60d0414e872111ce1e72033c067001200c40238381146a28f477980a50011)))) (q (q (ReplayFast.packedGroup 6 0x841318ddb08be03aa0e7c05f062200bc1ad87e9173a0c740e782078e56068a0e7c8e70e4221dc43e882d0e161fc419e85fa8347182c31c902317d1018e031803700c6081c02f860b00660c440d1806d0422385c0fa824d009e40340e780e7013215a413b84530e7e34fa13bc05f00c60c440d1860b040e1fcc01982111c2e07d4036824d009e039c16782d1058640342b480990ace152425587210eea04ac13b8461034a00a409385f1006a029470c887710fa1cd474841a58fe604ec09c81a511ea1d5c463424d80be0c44019860b0e620ddc1ed850516f228d47d78a2514ae408425b41cf86a6017c0fa8e1700da1fcc3ba84ab009e403407385490ace15a41618277075606945d38029065e00d40c841a5849a073c29d81a484ef1cac3f9860b02560c6c18a813b02720c7447a814b014a271443b887d09b60662108cf8b0f5a037a0d1c1b903460da2103c60b06b60c84108825a80c7018c02f8033070e0c4438c84bb144e28c47d780a31e662a8406f804f037207860fa8fee80c70db43f9805f0c160c440318277009e0bdc2b184f909f6081c0368e5105ce0f2c07582d1059e117c0f0420780d206e41518aa1138a272c7fb8f23135e05d414b82071c59018e1a9805f06220db43f9860b0e560f1c1d8806300d214e472882bd079200941e58185040606d40fa900e8797394480684591cb90f2602f836d0fe60bdc0c28203006a13fc5d542bd9ca200cc18d831500260c741018185057a158c0f2900c878f1fcc020804705ee158c27c84fb06f601b472882e701d60b44167845903c10dee0238563000e01040dc82a3154227144e58f23135e0a5c14c820705860e44075802106350db6190836d04b50666743837a80bf066402f804300d613bc1d7c0331a8906661e3805f008604ac01983af03310f1e021860b02560f241ad806b00be010c27783b084a7182c12943b18c1604ac0199011139629740a58639063a21dc43e82de80bf017c1ae812b13e20d164eb829b808604ac1a2405f8762017c38b829a80bf0ec402f80430c1604ac0198719078e0f2c3f98335073e404c18a801300420d4c0bb8bed13ae06c42c79061097a14845f989888797010c305812b06b60f260bb834513ad0f1e1d883b78066010c095806b1c8e0a947e789c513f22a843f0814a8763017c021860b025614e403580332022272c4eb8aa102962dd40bb81b1063a077408c835306b60c9c0d287f3174d0bbe7368e850dce0bba02fc065008604ac02f835d13e240444eb405f80ca00bc021860b02563c94723805f13a62714552831d16ea05dc550835306b606c40dc839f090e0c5420687e30fe6232443d8ecc875f391c51342b5962e3a8203cc68700f104563dc8150807b00f415a8485022a0b3c4f243ad8e3626ca1d3cfe510850e4e1998230871b246436a8fb8871701cc32343878e3231da1bcc069005e239c012816304c603b480782d1061a0ad4815437585860dea1b4c02f14d10d7e19081b90aee26d217dc4ef05f50d0e742891307461d5c3f7426b97be26d201ec343007a0a22131c0f3022609ac13181b30f3620540a340e181c21eca12ac53904a90116022869d1a210d663678f0484ab00e451a8a3d1de6402c2498255072e03cc6af434b9126015a16dc04500d600cc5438a53147a2a744db82da85df1cac7dc898d120a21dc7bb42098e5a0bbc6c286cf00063c1209bc60506a60402044c39905de03c43968209011204da1a2c06b202106f619181bc867f182c761432b80aa152427582f70596010c16943198e361f9432989f50df62ae4555887b1ec2203440388ad07b20f1a14dc7e510f6010c305872b00d61fdc79b865313de2a9455989f51f9e2034403884917de0f64456413d8e56182c00688ad1fc5003638c872b06321c6414d800d02790a6e38c872b1cf60a6c3f481310df628144ec429b806e1c6404e8e5100da2cac81a8ae91e6611542298faf01ce03b4024835f0a92064c14d81a686271fa471f8be885372a14587413d813a00dc305813d1d0e1b9c0e4811904860794189413d8c16079c189409d8e321cac018809d0552212c14d89a9144e2a147408e1b0622301c09e429b9e46406c81a8069206d027629680310e321cac04e84bd144e1d6c4568f60813b14b401887190e5602747a1413d8a5a00c401b829b01e604f4089429b855214b401880370dce3a1c195824303620cfc188829a867f0194045893b13510cae305884b03ca0c4c0fa41a78dce3a1c38c872b0392046412181e503ea182c0d38313063321ec3f28aa6862739ec0ba89d720c224f20d3c0430c161cac45682711fc60e440d3430f8e623f7c54b430d85a20b3c1444307825600bc0a380a314c218e431b858d0b360caa17fc1b103720e7c20642fb8d7e318a17ac6c503010bbe3f380f085db0d1c68342e99d6a289a162c4e71ced0abe4229069060d0aae4dc877f120109ee07b809a825b04b413d428b862e1cdc6f3810300fe007c2b9427f89ae135400b42798e5a0e0426c85730c0a015a108c24f140d00b639088e7042200b43ce426f980a090a131cf3f0b9e005a128c7b9137e39b2119c2331ca1092e736825d1d0a09640a94241808e0f5211cc631096d08d64838f62843b00dc10e42338086268a118c001199508b60008ece845700dc208421f8086087a112c5f30bd9) (q (ReplayFast.packedGroup 6 0x3bcc797854700d6155c1a0818b11ce063a02fc05f0117001c38d87e500d6010c39582cb1e6e0c644db84f7052635a202fc00700be015419f84f7000e39ec03580430596022c13288e91cda024c7a183471ca626e44fa81fd031d024e0038e7b063e0d0478c8ae9206a27d42208f5b1f7216dc373408b806201ac0218ab9157a4184567808a80bf001c01885490e560b2c02f80930f6e094448289070329024e0358043152a2a4c7298ef301170d047a1405f8596001c73d860b004223a4736805f06663d0c09887e912ea0bba02fc007063e0a8c10f8f190dce3002010c60b0e5609944838f74800f001c327805f0256022c0498021013700dc17b40938116017c008854909a20202045c09b006e022c04d805f00221524395800701261f9438d809f063a0c9c0f180a11d0a087414240a18e1a280a04fc093006604ac0a587f71389024e02f812b0126011c3078f33147a3d5404f80bd02ed027e02f80931e6628d44e38f2f0066001c0958115013e228c5d282de813f017c0498f331ef22a5404d80110a92280a049c721011600cc04d805f002215243958007166a024c0f188e7017a027c451833302a206b44c387b90fd2098c48281610f5e181454a8a551099027e05e80110a921cac5018907152a422c52a89c901b60e7c19a81df1a0d024e02f80110ad2159c02784ab011600cc036809b0a92001c09388a311d205343ba871105be293c19c832f027207ec1d48029035e00d4050809f01261e6c07387c90619053602f808b009e00cc00885490e560d6c3f481150f22281408f8e8714ca0dd2093c05f000e2cd45018a952116272408a80df023e05340fa8e1708a6118422381a50486049c312414d83ea385c3f98d190362090c221844f034a0c6a08fc06d133104563f48b608117026c01b809b011600bc29382be8117017c008854901361cac0038b350e42149c08a88a311d2022c1998151035a02f44c387b9120a1ebc54a908b14aa036a045c007114604ac0dc831f01160b7c4d6831d1392053208ac09b0a4e1c8402f80110a9201a4017872b1406241c54a8a9b211629544d881d30116239c24380bd01b60e7c0ec40db8fd2096c4268845063a181443b8161105902f61a9835b0fe6247a045c069005e06e4151808a8137017c00885490e56001c59a812b05ee011c3078f33146a28f47bc8a3b1eaa2a5404d8e5101661c644998f3b13de05dc41f80bd022a1eba05ec007166a017c39580110a920bdc7998f79152a026c72880b30c1e011c51e8f55146624cc51d87191df228d479d88a3054a27bc3f98a7d141e0d4c41f87af0f6e1ee40a082c30a4231743b9831b05b22324222898c816714e412885dc8137017c05982f680bf01ac02f835d008604ac04d84e701b602f41748cde81b7139c02f81ed06ba010c003812b067e13dc0bd8f9f1d1102f61d78080813702f402f81ed06ba010c0038b35058e036c4eb8885018e026c2c285891a82207466740db80be0d7410940bd817a017c16381ed0086001c59a811f13722a5411180c706ca15246e040bd81b602f413e411f80be0d7409583c2817b036c02f835d1fee122416681ed0086136c7cd8fff06ca02f42a480f30401036e02f804302560a6c4eb8fcf13262a6c160405f8066017c08f812b0086391c06d411f83321f9403580430e56047a0ccc06b00be010c003812b00663f3c4cb8a9b137201ac39585510596280c0f488a311d2066202fc72b00be1f94021806b023f1c6c7e789ee80bf047c398860f000e017c0218557099a28d451e8f791de63d5454a8b75127a073a08fc06b000e13dc00b854900be1cac38c8033008604ac1298273066a404c3f9839f062a0d4c08f8a53153a274c24481ce84e71fa47e086a084a704ac019805f044f010c3b8405f800e017c0198043166a04ac29c806b132e294c4dc8a95146a274c113860f0e623a242668b7509ce152408c85d4844f2cd427b806b0a721cac14982cb04a207bc0f5405f80be081e38c8065008604ac27841d9866a0bfc615840a839f1cac49988a306a1017e032805f0aae0c3a02fc00709ee010c0328fcf153600bc09582930e560b2c34682510f6e241c0a8400780be0c441298006834701a4017812b064e06e41518927014a0bc44e5413b8622425417e4021839e0ef2003c021010200dc003802101020d7411340078042020402f80d3005e06e400383950c45018e7cf83bc800f0084040805f01a60aa40dc802f06ba182c5f6805f000e0bca010c021006e008403188e70346078c103839f066a404c683813b03b217ea103c7e906b613bc3908033040e098c38587f1158e17ea103c877040d068e03188e70042182c03481a304e60cd443b83070366121c17f41a380c6239c0d1802084c72944416424d8e0e1fc43108b5883471fa41ad802f00be182c095831106d2149c5ce8a271462341418e9089014621f41858aa106660a82010c0630042068c12687f3073e0cd418a8353044d09361ad822780be39443058033070e0c4438c84bb053e289c8068ff70da5068e010806300be182c0d18227062209d2113c87710fa089a0e7cf9f1e65068e3f4805f06221c647408a270e561b3a010c06300be00840f18e510a7209744b7887d0e560c4400981a32025008603188e700be04ac01780b300d2013c2b181cf0fe60e7c19a9013062a) (ReplayFast.packedGroup 6 0xd74013872b000e3ffc02f8a951526002c7ad8f3b071e05ea006c029004e00dc0038021009e01b4595809b0ac6394417383cb03c20df41ad84e709ee003403e8e5d089a1c8c75f8347204d00860148027006e1cac0038043004213dc19f8719001a01f44568f430fd20c4c1bf887d13ae16dc76e81190dce02160f281488043010c013872b000e01542a480211036037403582cb1e761fea010c00700aa1524010807d804e001c09e40218c1600a401380370e56001c73d800d05963d0c01087e9034e0dfc4eb85b68053009c014807d0136139c74082a700d20b241a6829680fb00a4486835d004e00dc395800703da0b34032805f0a920154273833f00623a041ab807d144e40d40d58391087d017e16681ed008608da014c027006e017c01482f680bf009c01b8007013a13da014c043004e001c02a854900520a9c1658d6505a500a6003809d004f009c04087e5000e1cac4868029008e183c1338ed5025d00a6013890d0e5602043f280070052017c0428b2b01863af2042c2c9008607b42a88b451e19017e014805f004e2434395808106ba007c0038093067e097403e80ef165500a602f80270102036c014405f804e02043f28293091d00a601480690e56009c04080bd05ed00a601382c9121a1cac0408043011615445a286e2804f017c0148f33146a009c3f2872b026900a602f800700522cac01387e50e56027c003871b0df6083450283231d7e078c1998cd28053009c39580690052036c05e4029804e027c02f800700aa0bdc2b3856900521c6c01887f70a4e26a4042871101420ccc7428dd509c60e7c3fe81d7081902866fd8180810b009c3f2872b0df62814034809f000e04c41ad831f041a0c2c1998e85063a0e4404287c7081900a60038069004e1cac18c4027804e001c04f88e900be3ccc51a8a3d1e5e3d542a385f5062200a401285051cda329409140298c1e001c73d83771a7e377c6878ca51e8640d41e884411b1d009e00380a100be027c0278029004a078401385f5016701840a14027804a013c03688e91ca239b41c484f909f6009c17380eb056e113418688a5130900a600385f500be001c02a856905ee027c07b80a11656013c255803900da23a43908e7b09de09342f7862116b22c4c69f873b00520dc40aa88a51059028602f80a100be027c47480dd0166001c0718bc7024a0c7c1998a0b0e0e09345ac89190d4a261a092c33b05bd038e02f809f11d203740598025000e39b4091831f01c60ccc43b838d049a282a091cf1915d240d42298455088203b47728fb881c7001c04f8e6d00be017406e860b0e5623a418f8be906860d1c1998ab9071a418472085ef03ad02ce30580a10165037600385f48167001c17b852700aa15a418885ef0bee18847778dc2814300c40348007008e3ccc51a8a3d1de62b3c092409f814221e43f2809f120e038c06e805f013e028405980e30f82241c39588790fca001c0278b2b01320784098835b055e1b14422832315661d6c75f81e31e5e2b4c091847312b9038e483872b0fca0cfc1d340b380be027c050806910f21cac48380db016503762a5821481b7097c16240b38fca0cfc79a80bc8143001c050809f004a39ec02f80b30bea139c30585050e46013c0f040b3800e028401c8e7b013e139c02f85391ca20cfc601896f056e0ac4391818309ee140411a82b915d1028604f8025000e39ec27380a10a4e17d43e089070e56182c13286bf157229947d487b10b560b0c0cf40a180be0374034809f004a001c73d84e709ee0cfc43e826515722aec559906114be3cbc7f5854703ea044c07682c3052e0a8c4738e0d090e390204fc05f013e1f9443c871b000e01542a4872b120e028410a82f6813f017c04f8721000e39ec02a85490e56241c0598a03152a422c7bc8a551e662cac09887e901b62b2c18540b3800e01542a4872b05ee159429c8e511e66300c7bc85f701c62a54059409f800e017c04f85f4824b3d0c175903481bb01a40038f33046a28d47a190351de60baa04fc60b000e39ec02a854904ca0bec55c82f71da63cca02fc09f00be154439587e500d6001c38d83191e6e26dc0f48180813f001c73d809f00be0b2c06e88e9024a0cec57490350bea0b7c229860b09de17bc5e38055199a1ab43104125800e39ec09887e9164612c408ac391072e3afc17640f7800e0e3a06ec2cb0aa2010c00389070f82008441c879e813f017c07b806b0086001c2a882cb04160b4c0608391053a0a8c4dc900b21162a7450183331d0a102c18e825b1ba9017e02f80938a72001c01c806b00861cac1658093013e139c19f80bd04ce05b451a81e71de607244f640bd800e0c6427b409f81261f94165872b00d6010c00380550a921c6c18c8f37112d024e165853900d6001c73d80930a92155c02a833f09ee027c13288e907120a745f789f513f23d6c78d85b703de1b9c741409f80722ae455d9061110a3cb40f785b703920be2049c2cb0e5614e402180070126206c09289bd04e20a743dc839102f20e5c81a4093800e39ec16585390086182c01088e907120a745f782d313ea0dbc0798f5b153a16dc102405f813e017c00380430c1e1cc41338a35144a0374049409f8126001c021805f0c1e1cc41338a3d201601542a4803102fa062c0c04093800e010c02f860f0e62099c51e900b146a))) (q (q (ReplayFast.packedGroup 6 0x25dc4e282911b51024e003812b05b60a2a041c007000204ac011806105161cb46f383670706002439088930066015c302808b00da0b8451a8a3d1ef2283c5298f55152a28cc041853300ba152c04987b305860a441468ed108e606a40da8203001e047a049c0010f721f040ca4083800e0d9c44980570c26185c37088f5149e0eac041408b82560b6a030c007004604c41cb806106461f9c38d8309140a418437d84931fb1018601180610be901f600383830aae0a1a030c007072e008c0308d310e5a01f43f380c31aa501f6003802300c234c4396832102620e0c019807d011618141708a35144a3cbc77684ba8117001c011889306420e5c03d407d800e008c004803311261c843f680611a621cb4190839702620e0c27384e9002e14e4728854902b21ee43e8807b0c0a133451a8a3d1ef23cbc4e3893f1eaa2a54181880314661ecc1a98189030e0a3407e8a791ffa0adc1228ef3020d01ee00380330262015c1a9814b1a3e0c0a030c007072e0e0c03580fb09250126003812b06e600cc06c892706220a6c4e54023800e0184011800900f6045c03e8b2b070228d47d78a251de6295c3048311007210547f480030a420a64024829d160d01f6003802300f6034418e81171bce0d9c00482cb092627d44fc8f7914b61df478d838109561cdc08180fd0c0a09fc43b88f300e206dc030800900d6010c38d881111a218e429d84e709de088c36d82e280f7001c030812b00be0c4406c4061800e008c1b38ae90dc20024030831100f6011c30483810e5a28d451e8faf144a3bcc4e38f5514ae28cc045807d0a42341401982390c6901f61888609001201b4019807d0422385a045c381146a271c779872d00da14e4728807d825600cc0c2814b07ae080c1e2810680f7001c188806d15d204ac3908de709561cdc5ae81571e8a3aac07e86050eae1d6443b867f006614ec0528639063a29645d389c70026080c5504061800e008c1b38ae900bf01ac38740238012008c012c323072e04c43f38309140e297c5028ed320c2163c2498381009e30fc02f8039004a01242908fda80930c4403040258a72394417e896f00060d22011c009072e017c011860909d60e0451a8ef30926009428280550092300c299856b0cde19c435683b51af501261c08faf14ae13ac3048f8a804b00040038009072e008c1c08a351de6124c0368a3d1eaa283c02f8609008e00e439087ed026214e47288c0312de02a414e81b1207205cc14a835303ca0b0c76880e708e601240d488950325008e004805f072e04c40318023004a27d43bf8a5b202a001c5ae860509de0024030cf8b18050096003804f1e8a055c004873709561fb403e807b004a0784030822c80f7001c000853300da13bc01c87ed00f6022c053829d0f1a1e0414a8ea116361e9c58f408b800e022c70b407b800e13bc0e4811d03861b0403d407d8012300c05980070012300c3608f4502ae01b4277873709561fb402a856700fa022e082822c80fb001c01c80a90576047403dc7570569008e0038737095600e4021806b0926082c4fa80f301f2265c0e4807b01520064011807104c23a8430e861b0eae17dc63d4063800e14e4031806d02ae3d142b1805d1ca20aec1e588e30105018e00385390e6e00e43f68043059601ac24989f513f23d6c78d822300c60984080807f0032012c028836311223032031c0070a721cdc25580390c0a187430d81f9039202b4054802300e23a843ab877b18f61b740f5405f872e0c84098803315fa27144e58f232112163c2498eed001b0c4425d4009800e002400680d10676017c38b8ef480bf001c02f8383001a0a2c00480d106760a8c6d28de706ce36b439689f51e463de450682670c0a31cc4688eeb0eb9017e003800d0012034419d831d0546379c1b38dad13ea27e43bf8f790efa26c41c0873701fa21dc38d803119fa12ec25e881105fa397c195852111a2301c0798e6d0dce07fa020c04709390036006802786461f9c01340298e5a3e441c04027826209aa010c2831511005600087730ede2324653400d801217d40188007136a27d47bc83810e6e296c0348e530082010c188800d136a27d43bf813106a61444182400d800e30fc3f68f8101f9002e0038737062e0512004c00700d20d7c00583730012001c6f38367005e1cdc145810301fa181443b8015034604ea005c00706be0d9c034802f0256002c0238fdf0e5a1a3451a82e1070218141a5400b800e1fb41af836700d200bc0dc812b0e6e0a2c08180fd0c0a21dc0a389cb060e00541bd901080030004003c007004e0034023860f0e62099c51a8f3b0042002c003800d008e183c3988267146a3bcc07880d314ce40d2010c00700160034023860f0e62099c51e8f55146a009c79d8ca51e85002e003800d008e183c398826700160d747698ab9147a3d540df86f7004200147a4800d008e183c398828e8043001c00680470c1e1cc403182668017001c00680470c1e1cc41338a35004e3cec003800d008e183c3988267147a3d5451a8ef3004e39ec0058007001a011c307873104ce28d47978020801740d481b800b02ed008609887e913b1003601380070e5600dc014800d121a00840278b2b0ac60df41ab4021801a24341ae8027006e1cac00381ed059a00842a4805509ee0cfc1ab906f017240d2010c1ed0086) (ReplayFast.packedGroup 6 0xfe02180650501009611480490019008e192812d124d003600188e70019008634e8380801b000c035812b008640447e78033139627e40a3814b17de1c0c0d88b32801327c409b8c3a8007001c012803f00b2235c0018023006e0084728800900da00e400684e705920e5415284cf052a148479180a9141a0882006c007007e016446b8003004200dc7288719001a34c439683830046002402a854905920e54152829513ea3c8c7bc8a8501d21322012c00700b2000c0068d31004a002202cc00d004617d201fc00700060034698872d0012007c1c18b3500420e54040871b007e2d4c2a58a351de6412c5e9403f9ca214e473681fe804b008c120400d800e000c01180210012009438c800d00be03d4595400d81e206845958939008e18241c08a35147a28947aa9003001900960018023004200241ca80810592009404b8b2a8007000402c803f11ae1c6400481ed059a010c04180871cbe000c1ca82a501760b7441187a5184232dc76d8ec0810f021c0044083808600240f6803f0046072c02a405f80120d540de4059804617d40048023034224e40f682cd00b218241c084eb147a05b47aa8e9280b3001c0048023034224e407890350722007c44787ed0e6e18fc03f403f800e00240f682cd0086008c010801f072a02043d0806b04e21c6c4fa89f90a9215442ab82930efe422c78d85391cda016427d8e5f1eca088c2ec87630709008e003803f00be34c401180210012007c019871b011a020c04e84e71d2a289c7918e56813b001c0118009003e0084193805f007e34c4019871b011a020c46b8e510e5a0e0c0958011032e15245fa809d0c0a0b8451a8a25138e29f4172821b18ae03a204ec00700661cb400f8573070604ac02b814b06a627144e584db1fee163c0b882e5086605043d9408d8e5a152c5e940839ca239b4124403f80460c9c02f812b06221a0a011c0090102008c27382c9072a0a9410b82948047001c0958023001202040108033007e00442a480f105161cb416482a5011a27d44fc836f0efe3c6c54e82e504561eca030c43302f500fe00480830101009e0038557003e3d6c7bc827906a627c2011c009010200dc0108719007e001c00480810e32007c44787ed0e6e03fc03f83530c0a008c7288563021d008e019800901021c64095801f1876175c4eb8ff702321b9c2c788cb03ee12f2010c0211096001c00080210046002400f82c9072a01a473989f513f23bcc3bf8f791e36285c0138061166a0e0c2b9828b0e5a101c1338e6d073a3edc0b381651e4d01861c08cfd000e00c438d8e5f05fa37ac149836a804f02d40044021800e002400f8081111e0aa438c852d004e2cd40104027800e009c0048081006e0184188839a80c3001c00480810a5a1c64154801f111e010c05f86e70043008400a40278012020409583c08047002401380f08013001c0008061004600dc04e83671bce03443b182a5022e2ba418e833700122cd40c08183014a15cc07e8ffd0faa0282052c8d708f62b847b94009800e008c030809d06ce2ba446b8717054a00dc0048039014a0e040148a351de6283c53e893d044239f40368e5110250296003802300c202741b38ae911ae1c5c068831d1bce002439b8b2b01fa24f443b8f1513e90276003802300c204c404e871711ae0c8c3f382a5022e0c24502906120e60a543b687a30df50276030809d0be902862488fb6813b001c030809d022e008c01b8719062202841c08a35144a3bcc58840a1800e00243f68737009e0b5c2b181e109f608b204fc35302ed027603085f5000e010c01187190fda04c4152893d13ea3c8c7ad8f79150a0e0470d8737111e0132049c4f909f60a2203dc0070c36187433f4061800e01840498d310e5a0e0c011871900f60dcc46b809d06ce0a9404f8a3505c2181463980571ee621dc066409f800e01ec1b9807d806601f203dc0070066008c38c8061012634c43968037001239441c18b350256224c03d836700ae181417082a5146a28f44e38a7d1eaa386c5198147036206d4605407b800e0e5c1908061112600cc0118719012634c403d85490022139c3138926813b001c01183730e3201843f3901f154a2aac8448fc720e62c3c6eb4093876e008a041c06b044d01ee00383210e5a00cc030838300f618142668a3500fb271c493406180be008c01b80090e320c4401984bb144e28c47d780a30702037c027856303c1013600380fd00fe0d4c74e4023800e008c1c1800900c20d9c3708de70516020c08b8acd01a21d8c574807d07560c7419b8181012601345a9854b146a3ebc5078a47013e0274290853b0a6614ac7e88c72813f001c0798109020a20dc7fe857301f90276003800100da00e459a896f01520a740d882211f2a0f7c464857308e6261a026c00700722cd429c8e51030607fc4b787d10f96222c7fe830d009a091a049c4e709d2015402e8565109d020e00380830256036400380830e3600cc004802300c2024c1b9812b05161cb41b38383166a139c27480170a7239440ff85491cda234404e881110ee015c3028c65099902760038023070601841b3828b0e5a020c1b98009012601b4274853909ce005c2a48b351ca207fc3dc809d006604ac5528aad09b63c8c26280c50f66086c06f828d040607d4083409d800e00cc0958de707220c6c00982030436)) (q (ReplayFast.packedGroup 6 0x2c5ae86050012121c0078e85002e00442738bc7130e1ae431a8a59138e052c18e837302d5005e0028003000e000474281f5090e2d744be8567002e035c4ff8ed10742217403d86df130d005e0038005000600042b38e8503ea121c5ae8605009e055c4be800d0dbe01ec32d83a103821b64073840f08d60c74161829d06a6093c80e400f800e001400181f5090e0ca40178069001600244be86bf0f82003c0088bc7002e3fb400c823f00022c246d74019800e00140278b5d1bb601cc03a807b0d0e003200bc00503ea0b3c08880ec801f001c002800303ea121c7a2856700f2003408680d702d20642006c007000a000c5ae8c810486074403d4009800a000c004806d062239440f1825d03ba14e402880ab0d8606c40078aa1187e0cb2004c003000a001c194802f00d2002c5ae86050e6e0c4406c800903ca07d475989c501463fdc53081750c6a0d4c36180fe8017011c0104009800a000c00380090a920044194831101b21c8427c84fb06f100260018007000a0ca418880d911ce1c840b18069005e325c40b82f6800b001c00b8005058e07b400680430aa209c47528399051500160038009002e00140138a271e460322002c003001a13bc0048017027e07b400580430102078c2a8871b1e1e26e43bf8f5b1fb612ec2908005015e40640bd40178006001c004800b001a005c41c806b008600dc1658551003a03043e089b91f363de45238407200e006441d852105ea169a013c99d0019005e00680370006002c0f1800d09de002475f8551003a1afc3e080271f36291c00b8fa30b41009e0018007003a00342a8800b0596078c4be806b00123afc01c8043018e03040f481e501e6121c6808587048600fc72685210d123f7403d8d1c803b001c001800b03c600247af806b06523afc1998e851752103c18e834707221c0c3f38bc880170034032800b00fa007400482ab00190076003800b00ca0034004801d058e0324780827a803b002c032800d01020b3413d89b90efe33f200bc6bf0f8216a2006c007000600240068017003a0154013806b058e007c12e80c913f23c6c0f789f50efe139c75f81ed02da13e427d87191fd2397c290815d015a29347ab4027800e000c00f80f1012900760018007001a007c12e81ed0012010c2a4808e802f001c0068009002e139c018801d0e360ee472f401d800e0e6c0404017800e00341668065001207b402180550a92031c0af89b6801b001c001800d00120ca400b801d10360d8200ec007000600247af80170fce00342ab800b00860e04014871704a9005e00485f5000e000c00685570e5a002c16580091ebe0ca40218609070228f47bc82551eaa2a540fc87b30f76223c1a8400d800e000c0058009001a401c27b811b00323aea006c0070006002c0048f5f0652010c165800d0fce1c6c02581e7004e005c035801d0b8a08cc0f78c3f137200643be802b10763dfc022401d8002001c0018009001601ac00b804b1ebe1f9c16587371d7e00e401f8051003a0ccc022820f016e02b4726806f0b863054130807b1f723edc42888bd04d10116001800703ce0ca414e804517de0d8c44d89f500ae3d6c30281f880a3000c32a4027800e000c00582cb0652010c2a4806b018e26e44db80271de616cc5f7829d0055012e0038001000600247af87e700160b2c39b8ebf00720ca402184871a02077408c803f00d60074373814903ca05fc01380c70a92005c02280b7015a39342e182611f72238403d4045800e000c005832900860a7415682b317de024c4fa80511eb630fc0b940278006002475f8043137226dc7ad8ef302e62fbc61f829d1c99007646787bb1a6617a4411400d800e002c39b80090fda0114006801709f213ec11680070006002400587371d7e00e42438d01023200fc00e8003004d00fe1a780710151003600180070fda0b2c39b83290086152401f81e700d6031c4dc8f5b0019011600380031ebe0ca447381e3022a018a01fc003000e1574004800b0e6e3afc2438d0103ba04640228891003b225400e826100060d1c2fb881f007d00760018ebf003a012c0288e4d056612fc4b5404580063404243855d004f3afc0038003004e1fb439b807f068e17dc413803f80f60e8c2064027800e000c3f6873700fe0d1c41685f711ca01ea005c00b0006001c03280090652010c018802104ae0112005c003000e0ca40048f5f00ca010c01886bd13ae04a45138e53151227d439b800b0fda0d1c072818f001b07e409b873c801700c403280430e36397c13684bd05260b2c6b181f2801300240f6800b0256010c2ab802713723c3a004c00700ce00cc0068025008600fc1988a930006002c00482cb0e5a155c3d987b90f76054201fc08b00150036103800c804b000c19a803e80170024021803300d6002a011c12b0336203a005c0070516008c0054009800e01641dd8007025600946f3873700be0d14004407d858e09ea004c0070011017e00380030e6e0164012812b06ce0e7c08183730c0a017c03e89d280bf000c000804303f205cc243866a80b3000c00380251bce0cd401f801f03da23b4447882d0e2a27440008003000e0cd401f801f111e379c476873700fe179c4c3818d093500fe0018007200100960128037025600cc38c803f00d60b2c019812b00863f3c0ed898f13f226e41118bf31031) (ReplayFast.packedGroup 6 0x4327800500060034007800109ce1c6c00380470c121cb41c085051d8a28d42908a2504b23c2a003c005000e000c004800d001e04fc00084e7001600dc00b806d00ee078c1d2839902620062005c00d000a000c00480070e36003c00084e7001601dc01881f080170034003800300120b2400084e70fce0574457839902de27d401c8ebf0375000600680050012000c003800b0022152438d80131a62056c0008015006e0f342748e8500da00e475f81e30592014c0a980a70a421ee407980e0802b00340048005000e000c698871b0aca157c00a80891bce089200ac003000e002c7368e8502a5000600680050002002c0018009000e004c2b98d3107062cd438d8033011a0054728801b0f723edc0a9849b07e2100c20083ff033a120481e401b800e003400580050012004c698871b0066023400d81970256056c1c180110a92007430282e1147a3de47aa8a95085e01843d9401d801a001400380090006002c38d80131a6200cc04680110a922cd41c1857302b60054728812b00ae0b241a987b3152a3d6c322808502e10056005800d0e3600cc046801b01aa14b43bf8a89054e005200dc00d000e002c002800300661d941254013800e000c0028009001a1c6c0088311001e04fc0098037002e01b403b883b02620e6410480198fce3e3480a4017801a0024003871b04760d3473a4013801a0014001800700120c4438d85630c1208bc4ca815d00ed003e2ff800d8012000c00280d28017007c004c013000a000c003800d001e00e400480371ca201b475f80a7053a3c2c2908f5f0e32002c698872d029e258c4b34013801e002c2fa400f80060014003800b001a002401b8e511a620e0c19480330e32003c1b9814f01b2008c0a584e70fce27144e5801106ce3ebc2c790730a9209e417280e90f76004a007c00b0c9e005c00c8007000a00442a48009002e1eec0058033001a34c400782e5000e001400487190066002c698872d144e1dfc26d84c515121ecc146876e801f003c00b40198a42003a00bc007000600040058893166a2e12007c007000a000c01980110a92003400480371ca2002c0a080130e3234c43968383047a224c3f68329001e271454281df02961db4085831d11921f6438f882c801f000c00280070016224c3f68b35001a003c698872d070600241948faf1fee0b8402686050e66015c3ec83631f95004e00380050006003400480371ca2002c698872d053a02b40ef89c509b6131414687b2801b000c0038005001634c43968009001a3d7c1c180310e32004c03480ca8027002c2fa800d8006001c004800b07060ca400682c300d22c82006c007000600bc00480370a5a00340d98329077d003600280010006002c59a8009090e07d408989ff04860e440d881d48017001c0028003001a182402380090026002c75f80391ebe0ca401b83811e16269c51a8a3d09d614845128ef31eaa1c6425c8f13060200a2006c003000a001c004809b0132004c02781e10e6e002c00b80371e1613ec2988537001a1fd41164013800e000c009800906520102009c007000600240058f5f000a001c04d84e71d021dfc5448a271e461c640188069054e0e6c5cf82970fce1e8c1ac400b801600241d983808017002401b8003000a001c004809b0132002c02781e109ce1cdc03683291ca20b9c07580330e32036422f84bb0fda03fc51280fd0d862964686400b80160e0400580470121002e0028003000e002404d84e7005e0ca474080d9146200940518ba51d4d00260018005000e00247af800b070634c400987e7003200e475f81e3134e1c6c274854b158900660028007000601a40048f5f0016004c3f38d3107060ca43d540138006001c727400b800e000c0028009002e25f4005806d062200e475f81e31076029c4d385210a7614cc0798e170d82003428280110a923e94090400d800a001c10c400b8012002c0098609008e00c429384c70019004e002800716ba18140094017800a000c09981c503f60e2a009c0070006001400580091ebe0c440188527001a33f438d87e7144e28942c78f232112296455580131f16000c002800700123d7c19484871c1a07d4118835313a9004e00189f6801b0014003800306221fb43908a0b10c221dc16a400b800e000c00483290016011c30484eb070228d451e8faf1de63d5452b800d02e605dc31a81e506a61b0c1c9400d8006001400380090652121c0fa809f0461002e00380050006000402e897d16ba0c44018860500160bf45128a59001a18d431c86b90d8621dc1998e6d1f6d00360038003000a013c7a281570ac6121c0fa81131bb6003403986dd0cfd002e0018007000a0bdc27d84f9009e2d7439b80090fda1c844738163141600f442e805a8013001400380030012002c6988383065200cc2748b5301b228d43f6872111ce224c41689c71749003e0028003090e07d470b80ce801700140018007001234c4396897d00ba002c0368e5103c614e402880b7015606c40e380130a5640241d68893003600b2005c003000a001c0048d31065200bc40589cb1d62000c0028007001234c440589cb005e2cd4194848703ea044c1374009831a001400180070012078c0368e17039a393405380b1023e00ec01a8049061a1c8447381628013063400280010006001c194802f00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529136 : (runProg 6 (evenMask 217) (s529136,get4 s529136 0) p529136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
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
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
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
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2950,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u75 75),Z3555,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1541,Z5188,Z1541,Z1541⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5814,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩⟩,⟨⟨Z263,Z3065,Z263,Z263⟩,⟨(R u84 Z1018 84),Z3773,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1630,Z5374,Z1630,Z1630⟩,(R u45 Z2331 45)⟩,⟨⟨Z378,Z3209,Z378,Z378⟩,⟨Z1248,Z4456,Z1248,Z1248⟩,⟨Z1861,Z5517,Z1861,Z1861⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z604 76),Z3310,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4875,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2035,Z5698,Z2035,Z2035⟩,Z2770⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2985,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z800 u12 12),Z3614,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1561,Z5221,Z1561,Z1561⟩,⟨(R Z2238 u75 75),Z5863,(R Z2238 u75 75),(R Z2238 u75 75)⟩⟩,⟨⟨Z291,Z3089,Z291,Z291⟩,⟨(R u21 Z1082 21),Z3830,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1654,Z5438,Z1654,Z1654⟩,(R u45 Z2386 45)⟩,⟨⟨Z401,(R Z3259 u119 119),Z401,Z401⟩,⟨Z1294,Z4614,Z1294,Z1294⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,(R u113 Z2553 113)⟩,⟨⟨(R u109 Z651 109),Z3326,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1476,Z5070,Z1476,Z1476⟩,⟨Z2051,Z5727,Z2051,Z2051⟩,(R u55 Z2792 55)⟩⟩,⟨⟨⟨Z88,Z3018,Z88,Z88⟩,⟨(R u76 Z822 76),Z3654,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1580,Z5281,Z1580,Z1580⟩,⟨(R u106 Z2270 106),Z5883,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z323,(R u109 Z3143 109),Z323,Z323⟩,⟨(R Z1126 u85 85),Z3861,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1770,Z5460,Z1770,Z1770⟩,Z2453⟩,⟨⟨Z465,Z3275,Z465,Z465⟩,⟨Z1330,Z4781,Z1330,Z1330⟩,⟨(R Z1973 u98 98),Z5612,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u20 Z2647 20)⟩,⟨⟨Z700,Z3395,Z700,Z700⟩,⟨Z1504,Z5122,Z1504,Z1504⟩,⟨Z2067,Z5753,Z2067,Z2067⟩,(R u55 Z2848 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3038,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z988,Z3732,Z988,Z988⟩,⟨Z1597,Z5329,Z1597,Z1597⟩,(R u109 Z2313 109)⟩,⟨⟨Z344,Z3188,Z344,Z344⟩,⟨(R u20 Z1201 20),Z4212,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,Z2478⟩,⟨⟨(R u106 Z505 106),Z3291,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1371,Z4832,Z1371,Z1371⟩,⟨Z2008,Z5646,Z2008,Z2008⟩,Z2748⟩,⟨⟨Z721,Z3467,Z721,Z721⟩,⟨Z1522,Z5155,Z1522,Z1522⟩,⟨(R (R Z2107 u33 33) u42 42),Z5778,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2968,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z776 u75 75),Z3561,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1547,Z5203,Z1547,Z1547⟩,⟨(R u11 Z2198 11),Z5829,(R u11 Z2198 11),(R u11 Z2198 11)⟩⟩,⟨⟨Z271,Z3076,Z271,Z271⟩,⟨(R u84 Z1022 84),Z3813,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1636,Z5389,Z1636,Z1636⟩,(R u109 Z2357 109)⟩,⟨⟨Z382,Z3218,Z382,Z382⟩,⟨(R Z1260 u17 17),Z4534,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1867 u98 98),Z5540,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u76 Z610 76),Z3314,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u84 Z1435 84),Z4880,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2039,Z5704,Z2039,Z2039⟩,Z2774⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u106 Z2991 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z805,Z3633,Z805,Z805⟩,⟨Z1567,Z5241,Z1567,Z1567⟩,⟨Z2242,Z5867,Z2242,Z2242⟩⟩,⟨⟨Z295,Z3099,Z295,Z295⟩,⟨Z1096,Z3845,Z1096,Z1096⟩,⟨Z1658,Z5442,Z1658,Z1658⟩,(R u109 Z2411 109)⟩,⟨⟨Z406,(R Z3263 u119 119),Z406,Z406⟩,⟨Z1314,Z4702,Z1314,Z1314⟩,⟨Z1940,Z5592,Z1940,Z1940⟩,Z2575⟩,⟨⟨(R u109 Z660 109),Z3372,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1485,Z5080,Z1485,Z1485⟩,⟨Z2055,Z5731,Z2055,Z2055⟩,(R u55 Z2797 55)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3023,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3690,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,Z5303,Z1585,Z1585⟩,⟨(R u106 Z2280 106),Z5888,(R u106 Z2280 106),(R u106 Z2280 106)⟩⟩,⟨⟨Z328,Z3158,Z328,Z328⟩,⟨(R u55 (R u21 Z1144 21) 55),Z3875,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨(R Z1788 u33 33),Z5464,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2457⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3279,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1334,Z4794,Z1334,Z1334⟩,⟨Z1977,Z5621,Z1977,Z1977⟩,(R u84 Z2667 84)⟩,⟨⟨Z708,Z3415,Z708,Z708⟩,⟨Z1508,Z5135,Z1508,Z1508⟩,⟨Z2072,Z5758,Z2072,Z2072⟩,Z2877⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3044,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u20 Z1006 20),Z3756,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1601,Z5352,Z1601,Z1601⟩,(R u109 Z2317 109)⟩,⟨⟨Z348,Z3195,Z348,Z348⟩,⟨(R u84 Z1215 84),Z4318,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u34 Z1819 34),Z5497,(R u34 Z1819 34),(R u34 Z1819 34)⟩,Z2482⟩,⟨⟨(R u11 Z529 11),Z3295,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨Z1382,Z4844,Z1382,Z1382⟩,⟨Z2021,Z5650,Z2021,Z2021⟩,Z2754⟩,⟨⟨(R u11 Z730 11),Z3473,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1526,Z5163,Z1526,Z1526⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2972 u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z785,Z3601,Z785,Z785⟩,⟨Z1551,Z5212,Z1551,Z1551⟩,⟨Z2210,Z5836,Z2210,Z2210⟩⟩,⟨⟨Z283,Z3080,Z283,Z283⟩,⟨(R u21 Z1037 21),Z3818,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨Z1641,Z5414,Z1641,Z1641⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z387,Z3238,Z387,Z387⟩,⟨Z1273,Z4560,Z1273,Z1273⟩,⟨(R u45 Z1873 45),Z5547,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3318,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1447,Z4896,Z1447,Z1447⟩,⟨Z2043,Z5712,Z2043,Z2043⟩,Z2778⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3000,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u76 Z810 76),Z3641,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1572,Z5263,Z1572,Z1572⟩,⟨Z2259,Z5871,Z2259,Z2259⟩⟩,⟨⟨Z299,Z3103,Z299,Z299⟩,⟨Z1118,Z3850,Z1118,Z1118⟩,⟨(R u34 Z1724 34),Z5449,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u109 Z2421 109)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3267,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1319,Z4720,Z1319,Z1319⟩,⟨Z1954,Z5598,Z1954,Z1954⟩,(R u49 Z2589 49)⟩,⟨⟨Z671,Z3378,Z671,Z671⟩,⟨Z1496,Z5092,Z1496,Z1496⟩,⟨Z2059,Z5744,Z2059,Z2059⟩,(R u55 (R Z2809 u53 53) 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z922 84),Z3696,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1589,Z5316,Z1589,Z1589⟩,(R u106 (R u76 Z2284 76) 106)⟩,⟨⟨Z333,Z3171,Z333,Z333⟩,⟨Z1172,Z3885,Z1172,Z1172⟩,⟨Z1797,Z5472,Z1797,Z1797⟩,Z2461⟩,⟨⟨(R u76 Z486 76),Z3283,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1340,Z4808,Z1340,Z1340⟩,⟨(R u55 Z1987 55),Z5638,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R u84 Z2673 84)⟩,⟨⟨Z713,Z3422,Z713,Z713⟩,⟨Z1513,Z5146,Z1513,Z1513⟩,⟨Z2076,Z5763,Z2076,Z2076⟩,Z2882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3049,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1010 84),Z3761,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1605,Z5364,Z1605,Z1605⟩,(R u109 Z2321 109)⟩,⟨⟨Z352,Z3199,Z352,Z352⟩,⟨(R u84 Z1225 84),Z4334,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u34 Z1832 34),Z5502,(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z2486⟩,⟨⟨(R (R u11 Z533 11) u12 12),Z3299,(R (R u11 Z533 11) u12 12),(R (R u11 Z533 11) u12 12)⟩,⟨(R Z1391 u75 75),Z4857,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2027 u119 119),Z5658,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z2758 u53 53)⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨Z1530,Z5168,Z1530,Z1530⟩,⟨(R u106 Z2174 106),Z5803,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z793,Z3609,Z793,Z793⟩,⟨Z1555,Z5217,Z1555,Z1555⟩,⟨Z2223,Z5856,Z2223,Z2223⟩⟩,⟨⟨Z287,Z3084,Z287,Z287⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z3823,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨Z1647,Z5421,Z1647,Z1647⟩,(R u109 Z2365 109)⟩,⟨⟨Z394,Z3247,Z394,Z394⟩,⟨Z1286,Z4572,Z1286,Z1286⟩,⟨(R u109 Z1906 109),Z5577,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R u45 Z628 45),Z3322,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u21 Z1458 21),Z4902,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2047,Z5721,Z2047,Z2047⟩,Z2783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z818,Z3647,Z818,Z818⟩,⟨Z1576,Z5267,Z1576,Z1576⟩,⟨(R (R Z2266 u12 12) u42 42),Z5877,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩⟩,⟨⟨Z310,(R u45 Z3121 45),Z310,Z310⟩,⟨Z1122,Z3855,Z1122,Z1122⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5454,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2435⟩,⟨⟨(R u65 Z449 65),Z3271,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z4772,Z1323,Z1323⟩,⟨Z1966,Z5606,Z1966,Z1966⟩,(R u113 Z2616 113)⟩,⟨⟨Z688,Z3385,Z688,Z688⟩,⟨Z1500,Z5101,Z1500,Z1500⟩,⟨Z2063,Z5749,Z2063,Z2063⟩,Z2840⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3033,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z968 84),Z3726,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1593,Z5322,Z1593,Z1593⟩,(R u45 Z2298 45)⟩,⟨⟨Z340,Z3178,Z340,Z340⟩,⟨(R (R Z1179 u85 85) u119 119),Z3890,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z1810,Z5480,Z1810,Z1810⟩,Z2474⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3287,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u11 Z1355 11),Z4816,(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨(R u55 Z1997 55),Z5642,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R u113 Z2713 113)⟩,⟨⟨Z717,Z3428,Z717,Z717⟩,⟨Z1518,Z5151,Z1518,Z1518⟩,⟨Z2080,Z5767,Z2080,Z2080⟩,(R Z2888 u119 119)⟩⟩,⟨⟨⟨Z251,Z3053,Z251,Z251⟩,⟨(R u84 Z1014 84),Z3765,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1616,Z5369,Z1616,Z1616⟩,(R u109 Z2325 109)⟩,⟨⟨Z362,Z3205,Z362,Z362⟩,⟨Z1235,Z4422,Z1235,Z1235⟩,⟨Z1850,Z5507,Z1850,Z1850⟩,(R u49 Z2496 49)⟩,⟨⟨(R (R u11 Z537 11) u12 12),Z3304,(R (R u11 Z537 11) u12 12),(R (R u11 Z537 11) u12 12)⟩,⟨(R u20 Z1405 20),Z4862,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2031,Z5664,Z2031,Z2031⟩,Z2763⟩,⟨⟨Z760,Z3524,Z760,Z760⟩,⟨Z1536,Z5183,Z1536,Z1536⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5810,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2953,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z773 u75 75),Z3557,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1542,Z5189,Z1542,Z1542⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5815,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩⟩,⟨⟨Z268,Z3068,Z268,Z268⟩,⟨(R u84 Z1019 84),Z3774,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1633,Z5376,Z1633,Z1633⟩,(R u45 Z2332 45)⟩,⟨⟨Z379,Z3210,Z379,Z379⟩,⟨(R Z1256 u17 17),Z4472,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1862,Z5527,Z1862,Z1862⟩,(R u113 Z2510 113)⟩,⟨⟨(R u76 Z606 76),Z3311,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u84 Z1429 84),Z4877,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2036,Z5699,Z2036,Z2036⟩,Z2771⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u106 Z2986 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z802 u12 12),Z3615,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1562,Z5231,Z1562,Z1562⟩,⟨(R Z2239 u75 75),Z5864,(R Z2239 u75 75),(R Z2239 u75 75)⟩⟩,⟨⟨Z292,Z3090,Z292,Z292⟩,⟨(R u21 Z1084 21),Z3837,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1655,Z5439,Z1655,Z1655⟩,(R u45 Z2396 45)⟩,⟨⟨Z402,Z3260,Z402,Z402⟩,⟨Z1295,Z4674,Z1295,Z1295⟩,⟨(R u34 Z1931 34),Z5583,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u109 Z654 109),Z3327,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1477,Z5072,Z1477,Z1477⟩,⟨Z2052,Z5728,Z2052,Z2052⟩,(R u55 Z2794 55)⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3020,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z827,Z3661,Z827,Z827⟩,⟨Z1581,Z5282,Z1581,Z1581⟩,⟨(R u106 Z2271 106),Z5884,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨Z324,(R u109 Z3145 109),Z324,Z324⟩,⟨Z1129,Z3866,Z1129,Z1129⟩,⟨Z1772,Z5461,Z1772,Z1772⟩,Z2454⟩,⟨⟨Z476,Z3276,Z476,Z476⟩,⟨Z1331,Z4784,Z1331,Z1331⟩,⟨Z1974,Z5616,Z1974,Z1974⟩,(R u20 Z2648 20)⟩,⟨⟨Z702,Z3399,Z702,Z702⟩,⟨Z1505,Z5123,Z1505,Z1505⟩,⟨Z2068,Z5755,Z2068,Z2068⟩,(R u55 Z2849 55)⟩⟩,⟨⟨⟨Z194,Z3041,Z194,Z194⟩,⟨(R u20 Z1000 20),Z3737,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1598,Z5341,Z1598,Z1598⟩,(R u109 Z2314 109)⟩,⟨⟨Z345,Z3189,Z345,Z345⟩,⟨(R u84 Z1209 84),Z4270,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,Z2479⟩,⟨⟨(R u11 Z524 11),Z3292,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨Z1374,Z4833,Z1374,Z1374⟩,⟨Z2010,Z5647,Z2010,Z2010⟩,Z2749⟩,⟨⟨Z723,Z3469,Z723,Z723⟩,⟨Z1523,Z5157,Z1523,Z1523⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5779,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2969 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,Z3564,Z777,Z777⟩,⟨Z1548,Z5208,Z1548,Z1548⟩,⟨(R u11 Z2199 11),Z5832,(R u11 Z2199 11),(R u11 Z2199 11)⟩⟩,⟨⟨Z272,Z3077,Z272,Z272⟩,⟨(R u21 Z1025 21),Z3814,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1638,Z5393,Z1638,Z1638⟩,(R u109 Z2358 109)⟩,⟨⟨Z383,(R u55 Z3220 55),Z383,Z383⟩,⟨(R Z1261 u17 17),Z4546,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1868 u98 98),Z5542,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3315,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4890,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2040,Z5707,Z2040,Z2040⟩,Z2775⟩⟩,⟨⟨⟨Z35,(R u106 Z2992 106),Z35,Z35⟩,⟨Z807,Z3635,Z807,Z807⟩,⟨Z1569,Z5248,Z1569,Z1569⟩,⟨Z2247,Z5868,Z2247,Z2247⟩⟩,⟨⟨Z296,Z3100,Z296,Z296⟩,⟨Z1102,Z3847,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 Z2412 109)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3264,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1315,Z4706,Z1315,Z1315⟩,⟨(R u34 Z1942 34),Z5593,(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u109 Z663 109),Z3373,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1486,Z5086,Z1486,Z1486⟩,⟨Z2056,Z5741,Z2056,Z2056⟩,(R u55 Z2804 55)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3024,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z895 20),Z3691,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1586,Z5304,Z1586,Z1586⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5889,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩⟩,⟨⟨Z329,Z3163,Z329,Z329⟩,⟨(R u55 (R u21 Z1145 21) 55),Z3880,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨(R Z1789 u33 33),Z5465,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2458⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3280,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1335,Z4801,Z1335,Z1335⟩,⟨(R u55 Z1983 55),Z5622,(R u55 Z1983 55),(R u55 Z1983 55)⟩,(R u84 Z2669 84)⟩,⟨⟨Z709,Z3417,Z709,Z709⟩,⟨Z1510,Z5137,Z1510,Z1510⟩,⟨Z2073,Z5759,Z2073,Z2073⟩,Z2878⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3046,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1007 84),Z3758,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1602,Z5359,Z1602,Z1602⟩,(R u109 Z2318 109)⟩,⟨⟨Z349,Z3196,Z349,Z349⟩,⟨(R u84 Z1219 84),Z4322,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u34 Z1820 34),Z5498,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2483⟩,⟨⟨(R u11 Z530 11),Z3296,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨Z1385,Z4848,Z1385,Z1385⟩,⟨(R Z2024 u119 119),Z5651,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z2755 u53 53)⟩,⟨⟨Z732,Z3509,Z732,Z732⟩,⟨Z1527,Z5164,Z1527,Z1527⟩,⟨(R u106 Z2165 106),Z5783,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2973,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,Z3604,Z786,Z786⟩,⟨Z1552,Z5213,Z1552,Z1552⟩,⟨Z2218,Z5853,Z2218,Z2218⟩⟩,⟨⟨Z284,Z3081,Z284,Z284⟩,⟨(R u21 (R Z1044 u17 17) 21),Z3820,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1642,Z5415,Z1642,Z1642⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z388,Z3241,Z388,Z388⟩,⟨Z1282,Z4566,Z1282,Z1282⟩,⟨(R (R Z1894 u33 33) u53 53),Z5548,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3319,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1448,Z4897,Z1448,Z1448⟩,⟨Z2044,Z5713,Z2044,Z2044⟩,Z2780⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3003,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u76 Z814 76),Z3642,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1573,Z5264,Z1573,Z1573⟩,⟨(R Z2263 u42 42),Z5873,(R Z2263 u42 42),(R Z2263 u42 42)⟩⟩,⟨⟨Z300,Z3104,Z300,Z300⟩,⟨Z1119,Z3852,Z1119,Z1119⟩,⟨(R u34 Z1725 34),Z5450,(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u109 Z2422 109)⟩,⟨⟨(R u65 Z437 65),Z3268,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1320,Z4751,Z1320,Z1320⟩,⟨Z1960,Z5602,Z1960,Z1960⟩,(R u113 Z2603 113)⟩,⟨⟨Z682,Z3380,Z682,Z682⟩,⟨(R Z1497 u85 85),Z5097,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2060,Z5745,Z2060,Z2060⟩,(R u55 (R Z2810 u53 53) 55)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3030,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u84 Z923 84),Z3703,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1590,Z5318,Z1590,Z1590⟩,Z2285⟩,⟨⟨Z334,Z3173,Z334,Z334⟩,⟨(R Z1176 u85 85),Z3887,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1798,Z5475,Z1798,Z1798⟩,Z2466⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3284,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1341,Z4809,Z1341,Z1341⟩,⟨(R u55 Z1989 55),Z5639,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u84 Z2674 84)⟩,⟨⟨Z714,Z3424,Z714,Z714⟩,⟨Z1515,Z5147,Z1515,Z1515⟩,⟨Z2077,Z5764,Z2077,Z2077⟩,Z2883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3050,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1011 84),Z3762,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1606,Z5365,Z1606,Z1606⟩,(R u109 Z2322 109)⟩,⟨⟨Z353,Z3200,Z353,Z353⟩,⟨(R u84 Z1226 84),Z4350,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u34 Z1833 34),Z5503,(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z2487⟩,⟨⟨(R (R u11 Z534 11) u12 12),Z3301,(R (R u11 Z534 11) u12 12),(R (R u11 Z534 11) u12 12)⟩,⟨(R Z1392 u75 75),Z4858,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2028 u119 119),Z5659,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z2759 u53 53)⟩,⟨⟨Z753,Z3519,Z753,Z753⟩,⟨Z1532,Z5169,Z1532,Z1532⟩,⟨(R u106 Z2175 106),Z5804,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u106 Z2982 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z3610,Z797,Z797⟩,⟨Z1556,Z5218,Z1556,Z1556⟩,⟨Z2229,Z5859,Z2229,Z2229⟩⟩,⟨⟨Z288,Z3085,Z288,Z288⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z3824,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨Z1648,Z5425,Z1648,Z1648⟩,(R u45 Z2383 45)⟩,⟨⟨Z395,Z3250,Z395,Z395⟩,⟨Z1287,Z4574,Z1287,Z1287⟩,⟨(R u109 Z1911 109),Z5578,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨(R u45 Z633 45),Z3323,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u21 Z1464 21),Z5058,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2048,Z5723,Z2048,Z2048⟩,Z2784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3009,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z819,Z3649,Z819,Z819⟩,⟨Z1577,Z5269,Z1577,Z1577⟩,⟨(R Z2267 u12 12),Z5879,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z320,(R u109 Z3134 109),Z320,Z320⟩,⟨(R Z1123 u85 85),Z3856,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5456,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,Z2440⟩,⟨⟨(R u65 Z452 65),Z3272,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1324,Z4773,Z1324,Z1324⟩,⟨Z1970,Z5607,Z1970,Z1970⟩,(R u113 Z2617 113)⟩,⟨⟨Z694,Z3386,Z694,Z694⟩,⟨Z1501,Z5111,Z1501,Z1501⟩,⟨Z2064,Z5750,Z2064,Z2064⟩,(R u55 Z2842 55)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3034,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z969 84),Z3727,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1594,Z5326,Z1594,Z1594⟩,(R u45 Z2310 45)⟩,⟨⟨Z341,Z3182,Z341,Z341⟩,⟨(R Z1180 u119 119),Z3891,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1811,Z5483,Z1811,Z1811⟩,Z2475⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3288,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u11 Z1357 11),Z4821,(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨Z1999,Z5643,Z1999,Z1999⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨Z718,Z3430,Z718,Z718⟩,⟨Z1519,Z5152,Z1519,Z1519⟩,⟨Z2081,Z5774,Z2081,Z2081⟩,(R Z2889 u119 119)⟩⟩,⟨⟨⟨Z259,Z3055,Z259,Z259⟩,⟨(R u84 Z1015 84),Z3767,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1622,Z5370,Z1622,Z1622⟩,(R u109 Z2326 109)⟩,⟨⟨Z368,Z3206,Z368,Z368⟩,⟨Z1236,Z4446,Z1236,Z1236⟩,⟨Z1851,Z5508,Z1851,Z1851⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53)⟩,⟨⟨(R u11 Z538 11),Z3307,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u20 Z1409 20),Z4863,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2032,Z5666,Z2032,Z2032⟩,Z2764⟩,⟨⟨Z764,Z3525,Z764,Z764⟩,⟨Z1537,Z5184,Z1537,Z1537⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5811,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2959,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,Z3559,Z774,Z774⟩,⟨Z1545,Z5191,Z1545,Z1545⟩,⟨Z2189,Z5816,Z2189,Z2189⟩⟩,⟨⟨Z269,Z3069,Z269,Z269⟩,⟨(R u84 Z1020 84),Z3810,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1634,Z5386,Z1634,Z1634⟩,(R u45 Z2333 45)⟩,⟨⟨Z380,Z3211,Z380,Z380⟩,⟨(R Z1257 u17 17),Z4494,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z1865 u98 98),Z5528,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u76 Z607 76),Z3312,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u84 Z1431 84),Z4878,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2037,Z5700,Z2037,Z2037⟩,Z2772⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u106 Z2988 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z803 u12 12),Z3620,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1563,Z5232,Z1563,Z1563⟩,⟨(R Z2240 u75 75),Z5865,(R Z2240 u75 75),(R Z2240 u75 75)⟩⟩,⟨⟨Z293,Z3091,Z293,Z293⟩,⟨(R u21 Z1085 21),Z3842,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1656,Z5440,Z1656,Z1656⟩,(R u109 Z2409 109)⟩,⟨⟨Z404,(R Z3261 u119 119),Z404,Z404⟩,⟨Z1298,Z4694,Z1298,Z1298⟩,⟨(R u34 Z1936 34),Z5585,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u109 Z657 109),Z3328,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1479,Z5077,Z1479,Z1479⟩,⟨Z2053,Z5729,Z2053,Z2053⟩,(R u55 Z2795 55)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3021,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3680,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5288,Z1583,Z1583⟩,⟨(R u106 (R u76 Z2272 76) 106),Z5885,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩⟩,⟨⟨Z325,(R u109 Z3147 109),Z325,Z325⟩,⟨(R u55 (R u21 Z1133 21) 55),Z3868,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨(R Z1786 u33 33),Z5462,(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z2455⟩,⟨⟨(R Z480 u12 12),Z3277,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1332,Z4788,Z1332,Z1332⟩,⟨(R Z1975 u98 98),Z5619,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u84 Z2661 84)⟩,⟨⟨Z703,Z3412,Z703,Z703⟩,⟨Z1506,Z5124,Z1506,Z1506⟩,⟨Z2069,Z5756,Z2069,Z2069⟩,Z2854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3042,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1003 20),Z3738,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1599,Z5346,Z1599,Z1599⟩,(R u109 Z2315 109)⟩,⟨⟨Z346,Z3191,Z346,Z346⟩,⟨(R u84 Z1213 84),Z4272,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1817,Z5494,Z1817,Z1817⟩,Z2480⟩,⟨⟨(R u11 Z525 11),Z3293,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨Z1378,Z4834,Z1378,Z1378⟩,⟨Z2012,Z5648,Z2012,Z2012⟩,Z2750⟩,⟨⟨Z724,Z3470,Z724,Z724⟩,⟨Z1524,Z5161,Z1524,Z1524⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5780,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z2970 u42 42),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z780,Z3598,Z780,Z780⟩,⟨Z1549,Z5210,Z1549,Z1549⟩,⟨(R u11 Z2204 11),Z5833,(R u11 Z2204 11),(R u11 Z2204 11)⟩⟩,⟨⟨Z273,Z3078,Z273,Z273⟩,⟨(R u21 Z1026 21),Z3816,(R u21 Z1026 21),(R u21 Z1026 21)⟩,⟨Z1639,Z5408,Z1639,Z1639⟩,(R u109 Z2359 109)⟩,⟨⟨Z384,(R u55 Z3229 55),Z384,Z384⟩,⟨Z1262,Z4548,Z1262,Z1262⟩,⟨Z1869,Z5543,Z1869,Z1869⟩,(R u113 Z2516 113)⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3316,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u84 Z1438 84),Z4894,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,Z2776⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z2994,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u76 Z808 76),Z3637,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1570,Z5258,Z1570,Z1570⟩,⟨Z2248,Z5869,Z2248,Z2248⟩⟩,⟨⟨Z297,Z3101,Z297,Z297⟩,⟨Z1116,Z3848,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 Z2419 109)⟩,⟨⟨(R u1 Z414 1),Z3265,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z4710,Z1317,Z1317⟩,⟨(R u34 Z1943 34),Z5594,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨(R u109 Z664 109),Z3375,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1494 u85 85),Z5090,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2057,Z5742,Z2057,Z2057⟩,(R u55 Z2807 55)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3025,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z897 20),Z3692,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1587,Z5309,Z1587,Z1587⟩,⟨(R u106 Z2282 106),Z5890,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨Z330,Z3167,Z330,Z330⟩,⟨(R u55 Z1149 55),Z3881,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R Z1791 u33 33),Z5467,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2459⟩,⟨⟨(R Z484 u42 42),Z3281,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1336,Z4802,Z1336,Z1336⟩,⟨Z1984,Z5624,Z1984,Z1984⟩,(R u84 Z2670 84)⟩,⟨⟨Z711,Z3418,Z711,Z711⟩,⟨Z1511,Z5143,Z1511,Z1511⟩,⟨Z2074,Z5760,Z2074,Z2074⟩,Z2880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3047,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1008 84),Z3759,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1603,Z5362,Z1603,Z1603⟩,(R u109 Z2319 109)⟩,⟨⟨Z350,Z3197,Z350,Z350⟩,⟨(R u84 Z1220 84),Z4328,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1823,Z5499,Z1823,Z1823⟩,Z2484⟩,⟨⟨(R u11 Z531 11),Z3297,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R Z1388 u75 75),Z4854,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2025,Z5652,Z2025,Z2025⟩,(R Z2756 u53 53)⟩,⟨⟨(R u11 Z741 11),Z3510,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1528,Z5166,Z1528,Z1528⟩,⟨(R u106 Z2166 106),Z5785,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u106 Z2975 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z3606,Z791,Z791⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨Z2220,Z5854,Z2220,Z2220⟩⟩,⟨⟨Z285,Z3082,Z285,Z285⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z3821,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1645,Z5416,Z1645,Z1645⟩,(R u109 Z2363 109)⟩,⟨⟨Z389,Z3243,Z389,Z389⟩,⟨Z1283,Z4568,Z1283,Z1283⟩,⟨(R u109 Z1899 109),Z5555,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2522⟩,⟨⟨(R u76 Z617 76),Z3320,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u21 Z1449 21),Z4899,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2045,Z5715,Z2045,Z2045⟩,Z2781⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z816 76),Z3644,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1574,Z5265,Z1574,Z1574⟩,⟨(R (R Z2264 u12 12) u42 42),Z5874,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩⟩,⟨⟨Z308,(R u45 Z3108 45),Z308,Z308⟩,⟨Z1120,Z3853,Z1120,Z1120⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5452,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,(R u109 Z2423 109)⟩,⟨⟨(R u65 Z440 65),Z3269,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z4758,Z1321,Z1321⟩,⟨Z1964,Z5603,Z1964,Z1964⟩,(R u113 Z2604 113)⟩,⟨⟨Z683,Z3382,Z683,Z683⟩,⟨(R Z1498 u85 85),Z5098,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2061,Z5746,Z2061,Z2061⟩,(R u55 (R Z2811 u53 53) 55)⟩⟩,⟨⟨⟨Z141,Z3031,Z141,Z141⟩,⟨Z934,Z3716,Z934,Z934⟩,⟨Z1591,Z5319,Z1591,Z1591⟩,(R u76 Z2287 76)⟩,⟨⟨Z335,Z3175,Z335,Z335⟩,⟨(R (R Z1177 u85 85) u119 119),Z3888,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z1800,Z5477,Z1800,Z1800⟩,Z2469⟩,⟨⟨(R u106 Z495 106),Z3285,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u11 Z1353 11),Z4810,(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨(R u55 Z1994 55),Z5640,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z2675⟩,⟨⟨Z715,Z3425,Z715,Z715⟩,⟨Z1516,Z5148,Z1516,Z1516⟩,⟨Z2078,Z5765,Z2078,Z2078⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1012 84),Z3763,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1609,Z5367,Z1609,Z1609⟩,(R u109 Z2323 109)⟩,⟨⟨Z355,Z3201,Z355,Z355⟩,⟨(R u84 Z1227 84),Z4366,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1843,Z5504,Z1843,Z1843⟩,(R u49 Z2490 49)⟩,⟨⟨(R (R u11 Z535 11) u12 12),Z3302,(R (R u11 Z535 11) u12 12),(R (R u11 Z535 11) u12 12)⟩,⟨(R u20 Z1396 20),Z4859,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2029 u119 119),Z5661,(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z2760⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨Z1533,Z5170,Z1533,Z1533⟩,⟨(R u106 Z2178 106),Z5807,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2983,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z798 u12 12),Z3612,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1557,Z5219,Z1557,Z1557⟩,⟨Z2232,Z5860,Z2232,Z2232⟩⟩,⟨⟨Z289,Z3086,Z289,Z289⟩,⟨Z1076,Z3825,Z1076,Z1076⟩,⟨Z1652,Z5430,Z1652,Z1652⟩,(R u45 Z2384 45)⟩,⟨⟨Z397,Z3256,Z397,Z397⟩,⟨Z1288,Z4584,Z1288,Z1288⟩,⟨(R u109 Z1912 109),Z5579,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u45 Z634 45),Z3324,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u21 Z1465 21),Z5062,(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨Z2049,Z5724,Z2049,Z2049⟩,Z2785⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3011,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z820 76),Z3651,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1578,Z5272,Z1578,Z1578⟩,⟨(R (R Z2268 u12 12) u42 42),Z5880,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩⟩,⟨⟨Z321,(R u109 Z3139 109),Z321,Z321⟩,⟨(R Z1124 u85 85),Z3857,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5458,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,Z2446⟩,⟨⟨(R Z455 u75 75),Z3273,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1326,Z4775,Z1326,Z1326⟩,⟨(R Z1971 u98 98),Z5609,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2626 u119 119)⟩,⟨⟨Z697,Z3388,Z697,Z697⟩,⟨Z1502,Z5112,Z1502,Z1502⟩,⟨Z2065,Z5751,Z2065,Z2065⟩,(R u55 Z2843 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3035,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z970 84),Z3729,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1595,Z5327,Z1595,Z1595⟩,(R u45 Z2311 45)⟩,⟨⟨Z342,Z3185,Z342,Z342⟩,⟨(R (R Z1181 u85 85) u119 119),Z3998,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z1812,Z5484,Z1812,Z1812⟩,Z2476⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3289,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u11 Z1360 11),Z4827,(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨Z2004,Z5644,Z2004,Z2004⟩,Z2734⟩,⟨⟨Z719,Z3452,Z719,Z719⟩,⟨Z1520,Z5153,Z1520,Z1520⟩,⟨Z2082,Z5775,Z2082,Z2082⟩,(R Z2890 u119 119)⟩⟩,⟨⟨⟨Z261,Z3058,Z261,Z261⟩,⟨(R u84 Z1016 84),Z3769,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1627,Z5371,Z1627,Z1627⟩,(R u109 Z2327 109)⟩,⟨⟨Z375,Z3207,Z375,Z375⟩,⟨Z1239,Z4450,Z1239,Z1239⟩,⟨Z1852,Z5515,Z1852,Z1852⟩,(R u113 Z2506 113)⟩,⟨⟨(R u76 Z602 76),Z3308,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u84 Z1422 84),Z4864,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2033,Z5676,Z2033,Z2033⟩,Z2768⟩,⟨⟨Z770,Z3530,Z770,Z770⟩,⟨Z1538,Z5186,Z1538,Z1538⟩,⟨(R u106 Z2185 106),Z5812,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2967 u42 42),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z775 u75 75),Z3560,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1546,Z5197,Z1546,Z1546⟩,⟨Z2197,Z5828,Z2197,Z2197⟩⟩,⟨⟨Z270,Z3073,Z270,Z270⟩,⟨(R u84 Z1021 84),Z3811,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1635,Z5387,Z1635,Z1635⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z381,(R u55 Z3216 55),Z381,Z381⟩,⟨(R Z1259 u17 17),Z4498,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1866 u98 98),Z5529,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u76 Z609 76),Z3313,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4879,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2038,Z5702,Z2038,Z2038⟩,Z2773⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u106 Z2989 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z804 76),Z3632,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1565,Z5238,Z1565,Z1565⟩,⟨(R Z2241 u75 75),Z5866,(R Z2241 u75 75),(R Z2241 u75 75)⟩⟩,⟨⟨Z294,Z3095,Z294,Z294⟩,⟨(R u21 Z1086 21),Z3843,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1657,Z5441,Z1657,Z1657⟩,(R u109 Z2410 109)⟩,⟨⟨Z405,(R Z3262 u119 119),Z405,Z405⟩,⟨Z1307,Z4698,Z1307,Z1307⟩,⟨(R u34 Z1937 34),Z5588,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R Z2574 u98 98)⟩,⟨⟨(R u109 Z659 109),Z3331,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1480,Z5078,Z1480,Z1480⟩,⟨Z2054,Z5730,Z2054,Z2054⟩,(R u55 Z2796 55)⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3022,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3689,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5302,Z1584,Z1584⟩,⟨(R u106 Z2279 106),Z5886,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z326,Z3153,Z326,Z326⟩,⟨(R u21 Z1143 21),Z3874,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1787 u33 33),Z5463,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2456⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3278,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1333,Z4790,Z1333,Z1333⟩,⟨(R Z1976 u98 98),Z5620,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u84 Z2664 84)⟩,⟨⟨Z705,Z3413,Z705,Z705⟩,⟨Z1507,Z5134,Z1507,Z1507⟩,⟨Z2070,Z5757,Z2070,Z2070⟩,Z2866⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3043,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u20 Z1005 20),Z3739,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1600,Z5348,Z1600,Z1600⟩,(R u109 Z2316 109)⟩,⟨⟨Z347,Z3193,Z347,Z347⟩,⟨(R u84 Z1214 84),Z4294,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,Z2481⟩,⟨⟨(R u11 Z528 11),Z3294,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨Z1380,Z4835,Z1380,Z1380⟩,⟨Z2016,Z5649,Z2016,Z2016⟩,Z2751⟩,⟨⟨(R u11 Z729 11),Z3471,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1525,Z5162,Z1525,Z1525⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5781,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2971 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z3599,Z781,Z781⟩,⟨Z1550,Z5211,Z1550,Z1550⟩,⟨(R u11 Z2209 11),Z5834,(R u11 Z2209 11),(R u11 Z2209 11)⟩⟩,⟨⟨Z277,Z3079,Z277,Z277⟩,⟨(R u21 Z1031 21),Z3817,(R u21 Z1031 21),(R u21 Z1031 21)⟩,⟨Z1640,Z5411,Z1640,Z1640⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z386,Z3234,Z386,Z386⟩,⟨Z1264,Z4558,Z1264,Z1264⟩,⟨(R Z1870 u98 98),Z5545,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z3317,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4895,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2042,Z5711,Z2042,Z2042⟩,Z2777⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2999,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z809 76),Z3639,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1571,Z5260,Z1571,Z1571⟩,⟨Z2250,Z5870,Z2250,Z2250⟩⟩,⟨⟨Z298,Z3102,Z298,Z298⟩,⟨Z1117,Z3849,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u109 Z2420 109)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3266,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,⟨Z1318,Z4718,Z1318,Z1318⟩,⟨Z1953,Z5597,Z1953,Z1953⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨Z665,Z3376,Z665,Z665⟩,⟨(R Z1495 u85 85),Z5091,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,(R u55 (R Z2808 u53 53) 55)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3026,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z920 84),Z3694,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1588,Z5315,Z1588,Z1588⟩,(R u106 (R u76 Z2283 76) 106)⟩,⟨⟨Z331,Z3169,Z331,Z331⟩,⟨Z1163,Z3882,Z1163,Z1163⟩,⟨Z1796,Z5468,Z1796,Z1796⟩,Z2460⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3282,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1338,Z4805,Z1338,Z1338⟩,⟨(R u55 Z1985 55),Z5628,(R u55 Z1985 55),(R u55 Z1985 55)⟩,(R u84 Z2672 84)⟩,⟨⟨Z712,Z3420,Z712,Z712⟩,⟨Z1512,Z5144,Z1512,Z1512⟩,⟨Z2075,Z5762,Z2075,Z2075⟩,Z2881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3048,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1009 84),Z3760,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1604,Z5363,Z1604,Z1604⟩,(R u109 Z2320 109)⟩,⟨⟨Z351,Z3198,Z351,Z351⟩,⟨(R u84 Z1221 84),Z4330,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u34 Z1829 34),Z5500,(R u34 Z1829 34),(R u34 Z1829 34)⟩,Z2485⟩,⟨⟨(R u11 Z532 11),Z3298,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R Z1390 u75 75),Z4855,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2026 u119 119),Z5653,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z2757 u53 53)⟩,⟨⟨Z748,Z3512,Z748,Z748⟩,⟨Z1529,Z5167,Z1529,Z1529⟩,⟨(R u106 Z2172 106),Z5792,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u106 Z2978 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z792,Z3608,Z792,Z792⟩,⟨Z1554,Z5216,Z1554,Z1554⟩,⟨Z2221,Z5855,Z2221,Z2221⟩⟩,⟨⟨Z286,Z3083,Z286,Z286⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z3822,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1646,Z5420,Z1646,Z1646⟩,(R u109 Z2364 109)⟩,⟨⟨Z393,Z3244,Z393,Z393⟩,⟨Z1285,Z4570,Z1285,Z1285⟩,⟨(R u109 Z1905 109),Z5556,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u45 Z622 45),Z3321,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u21 Z1452 21),Z4900,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2046,Z5716,Z2046,Z2046⟩,Z2782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z817,Z3645,Z817,Z817⟩,⟨Z1575,Z5266,Z1575,Z1575⟩,⟨(R (R Z2265 u12 12) u42 42),Z5875,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩⟩,⟨⟨Z309,(R u45 Z3117 45),Z309,Z309⟩,⟨Z1121,Z3854,Z1121,Z1121⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5453,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,(R u109 Z2424 109)⟩,⟨⟨(R u65 Z441 65),Z3270,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z4769,Z1322,Z1322⟩,⟨Z1965,Z5604,Z1965,Z1965⟩,(R u113 Z2615 113)⟩,⟨⟨Z685,Z3384,Z685,Z685⟩,⟨(R Z1499 u85 85),Z5100,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2062,Z5748,Z2062,Z2062⟩,(R u55 (R Z2813 u53 53) 55)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3032,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z967 84),Z3725,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1592,Z5321,Z1592,Z1592⟩,(R u45 Z2297 45)⟩,⟨⟨Z336,Z3176,Z336,Z336⟩,⟨(R (R Z1178 u85 85) u119 119),Z3889,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z1809,Z5479,Z1809,Z1809⟩,Z2470⟩,⟨⟨(R u76 Z496 76),Z3286,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1354,Z4812,Z1354,Z1354⟩,⟨(R u55 Z1996 55),Z5641,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u113 Z2712 113)⟩,⟨⟨Z716,Z3427,Z716,Z716⟩,⟨Z1517,Z5149,Z1517,Z1517⟩,⟨Z2079,Z5766,Z2079,Z2079⟩,(R Z2887 u119 119)⟩⟩,⟨⟨⟨Z247,Z3052,Z247,Z247⟩,⟨(R u84 Z1013 84),Z3764,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1610,Z5368,Z1610,Z1610⟩,(R u109 Z2324 109)⟩,⟨⟨Z357,Z3202,Z357,Z357⟩,⟨Z1232,Z4402,Z1232,Z1232⟩,⟨Z1849,Z5505,Z1849,Z1849⟩,(R u49 Z2492 49)⟩,⟨⟨(R (R u11 Z536 11) u12 12),Z3303,(R (R u11 Z536 11) u12 12),(R (R u11 Z536 11) u12 12)⟩,⟨(R u20 Z1403 20),Z4860,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,Z2762⟩,⟨⟨Z759,Z3522,Z759,Z759⟩,⟨Z1534,Z5181,Z1534,Z1534⟩,⟨(R u106 Z2181 106),Z5808,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u106 Z2984 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u12 12),Z3613,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1559,Z5220,Z1559,Z1559⟩,⟨(R Z2237 u75 75),Z5861,(R Z2237 u75 75),(R Z2237 u75 75)⟩⟩,⟨⟨Z290,Z3088,Z290,Z290⟩,⟨(R u21 Z1079 21),Z3829,(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨Z1653,Z5437,Z1653,Z1653⟩,(R u45 Z2385 45)⟩,⟨⟨Z399,(R Z3258 u119 119),Z399,Z399⟩,⟨Z1292,Z4586,Z1292,Z1292⟩,⟨Z1920,Z5581,Z1920,Z1920⟩,(R u113 Z2550 113)⟩,⟨⟨(R u109 Z648 109),Z3325,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1474,Z5069,Z1474,Z1474⟩,⟨Z2050,Z5726,Z2050,Z2050⟩,Z2786⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3012,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u76 Z821 76),Z3652,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1579,Z5273,Z1579,Z1579⟩,⟨(R u106 Z2269 106),Z5881,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z322,(R u109 Z3141 109),Z322,Z322⟩,⟨(R Z1125 u85 85),Z3860,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,Z2452⟩,⟨⟨Z459,Z3274,Z459,Z459⟩,⟨Z1327,Z4779,Z1327,Z1327⟩,⟨(R Z1972 u98 98),Z5611,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u20 Z2646 20)⟩,⟨⟨Z699,Z3390,Z699,Z699⟩,⟨Z1503,Z5121,Z1503,Z1503⟩,⟨Z2066,Z5752,Z2066,Z2066⟩,(R u55 Z2845 55)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3037,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z971 84),Z3730,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1596,Z5328,Z1596,Z1596⟩,(R u45 Z2312 45)⟩,⟨⟨Z343,Z3186,Z343,Z343⟩,⟨(R u20 Z1188 20),Z4034,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1813,Z5485,Z1813,Z1813⟩,Z2477⟩,⟨⟨(R u106 Z504 106),Z3290,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1368,Z4829,Z1368,Z1368⟩,⟨Z2007,Z5645,Z2007,Z2007⟩,Z2746⟩,⟨⟨Z720,Z3460,Z720,Z720⟩,⟨Z1521,Z5154,Z1521,Z1521⟩,⟨(R u45 Z2095 45),Z5777,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2891 u119 119)⟩⟩,⟨⟨⟨Z262,Z3064,Z262,Z262⟩,⟨(R u84 Z1017 84),Z3771,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1629,Z5372,Z1629,Z1629⟩,(R u109 Z2328 109)⟩,⟨⟨Z376,Z3208,Z376,Z376⟩,⟨Z1242,Z4454,Z1242,Z1242⟩,⟨Z1853,Z5516,Z1853,Z1853⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z603 76),Z3309,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u84 Z1425 84),Z4872,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2034,Z5679,Z2034,Z2034⟩,Z2769⟩,⟨⟨(R Z771 u75 75),Z3553,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1539,Z5187,Z1539,Z1539⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5813,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z2946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529136 ok529136)
