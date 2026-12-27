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
private def s529141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9187586568371679461560) (lf 57349) (lf 57349)) (node (lf 999903581619609754) (lf 89619861536784) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96111964126363120197550110) (lf 8264925058224903012382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810525)) (node (node (lf 15944059559941) (lf 70927023808625) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515697) (lf 1080987066810892384) (lf 1515697) (lf 1515697)) (node (lf 14430101705) (lf 8265069181109560524844) (lf 14430101705) (lf 14430101705)) (lf 9445746396616225063072)) (node (node (lf 44531361898509) (lf 3211535) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 8855401004873196158992) (lf 102816485367955) (lf 102816485367955)) (node (lf 999913480378728590) (lf 7896044233139708969014) (lf 999913480378728590) (lf 999913480378728590)) (lf 132507057627309)) (node (node (lf 2214797333) (lf 3277145) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1144019866924613656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443482329) (lf 9298122895628379537484) (lf 16443482329) (lf 16443482329)) (lf 13724936103172250681396))) (node (node (node (lf 1204359) (lf 70926889558125) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 117658683621400) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551866551) (lf 8855355976573503766558) (lf 140200551866551) (lf 140200551866551)) (lf 1826911)) (node (node (lf 95117487743115) (lf 116061638510497148659564608) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315365933) (lf 7526974222785304559632) (lf 7315365933) (lf 7315365933)) (node (lf 1712329) (lf 7084387489496965791790) (lf 1712329) (lf 1712329)) (lf 1925283)) (node (node (lf 6493974569610265067656) (lf 3326231) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996995733) (lf 927827290380009496) (lf 103915996995733) (lf 103915996995733)) (node (lf 53331750395921) (lf 9150548930943806783542) (lf 53331750395921) (lf 53331750395921)) (lf 8523472943)) (node (node (lf 12550627467) (lf 3260781) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 1117015860944044056) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577716439) (lf 9372026966613175435342) (lf 16577716439) (lf 16577716439)) (lf 69826975031351))) (node (node (node (lf 1220741) (lf 139104664527069) (lf 1220741) (lf 1220741)) (node (lf 106113677893777) (lf 900814494413422636) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862583869) (lf 7527055302971760164908) (lf 70922862583869) (lf 70922862583869)) (lf 14966972575)) (node (node (lf 43432789811215) (lf 141303956119745) (lf 43432789811215) (lf 43432789811215)) (node (lf 401455) (lf 9150359758868735950864) (lf 401455) (lf 401455)) (node (lf 1053955576194228362) (lf 9371864819434403758126) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1892519)) (node (node (lf 1220629) (lf 3440941) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 810742494416699416) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 8855355991966666555450) (lf 123709085573321) (lf 123709085573321)) (lf 141303419347121)) (node (node (lf 103914386186381) (lf 3162487) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 7084333436405832597532) (lf 103916399665309) (lf 103916399665309)) (node (lf 12691900403601495359512) (lf 9372063014101892137072) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 135805995245751))) (node (node (node (lf 9731907717) (lf 141304358985975) (lf 9731907717) (lf 9731907717)) (node (lf 12282355879) (lf 1008905283517022260) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728433) (lf 8855274919476792344620) (lf 141300197728433) (lf 141300197728433)) (lf 141302345490649)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 7896071233846752313360) (lf 12953460909) (lf 12953460909)) (node (lf 14832738445) (lf 8264961099116549947444) (lf 14832738445) (lf 14832738445)) (lf 68727060930637)) (node (node (lf 810733704834072708) (lf 3375425) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 837769590141796376) (lf 3825655861) (lf 3825655861)) (node (lf 8265082710607389065360) (lf 9298239982621621616704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443662515)) (node (node (lf 8117414157133615890572) (lf 3408255) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9298023808194401632412) (lf 9371909845535072895004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1827037) (lf 113643749955257345633878072)))) (node (node (node (node (lf 90119) (lf 8389615675) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 1080953530431176720) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 9371729702649489375262) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6241755165)) (node (node (lf 42334217707533) (lf 70927023743041) (lf 42334217707533) (lf 42334217707533)) (node (lf 1908921) (lf 702640708586242064) (lf 1908921) (lf 1908921)) (node (lf 14430052487) (lf 8855446056262632734764) (lf 14430052487) (lf 14430052487)) (lf 942183)) (node (node (lf 97316511015053) (lf 3326223) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061900174174208146) (lf 9371954874934276915216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434573) (lf 8855301946572114755638) (lf 62127843434573) (lf 62127843434573)) (lf 8855504637150434525356)) (node (node (lf 5973155865) (lf 3318163) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 963882476215304216) (lf 103916399648923) (lf 103916399648923)) (node (lf 2007261) (lf 9372026965513663807564) (lf 2007261) (lf 2007261)) (lf 16712114419))) (node (node (node (lf 1335443) (lf 114852675792889672121417788) (lf 1335443) (lf 1335443)) (node (lf 35736342700049) (lf 138549404860440) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015642808479) (lf 8265105202209998159902) (lf 105015642808479) (lf 105015642808479)) (lf 6510338079)) (node (node (lf 112710479126669) (lf 141304359002353) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 9150287701274697891856) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 9371783754641110941742) (lf 14564335817) (lf 14564335817)) (lf 7852630117)) (node (node (lf 7674638256168252850312) (lf 3178785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702322573461) (lf 1116978477548142616) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 9150593966940080570422) (lf 62127843385361) (lf 62127843385361)) (lf 1648386740366983214)) (node (node (lf 18143888187405) (lf 3211631) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 1135039055815114776) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526963769431) (lf 9298167937122211463254) (lf 66526963769431) (lf 66526963769431)) (lf 113038991888536552793096246))) (node (node (node (lf 1122439) (lf 9445872513900345131196) (lf 1122439) (lf 1122439)) (node (lf 864779649745649808) (lf 837765199141748782) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96718788228421268288241696) (lf 9371729710346070769708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 53332690018385)) (node (node (lf 81605370651179753903570950) (lf 9482770506746634698944) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4228243471) (lf 7527055287578597376016) (lf 4228243471) (lf 4228243471)) (node (lf 59929625468941) (lf 9371873826633658515502) (lf 59929625468941) (lf 59929625468941)) (lf 16175145191)) (node (node (lf 83417800140907063963435012) (lf 3277107) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7986470967) (lf 1008900880973791256) (lf 7986470967) (lf 7986470967)) (node (lf 123709085573265) (lf 7896125303430559924288) (lf 123709085573265) (lf 123709085573265)) (lf 1153054011597586608)) (node (node (lf 103914654638221) (lf 3277175) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 9371729701549977747484) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711885015) (lf 1212436) (lf 16711885015) (lf 16711885015)) (lf 9372063017957968363702))) (node (node (node (lf 1006739467) (lf 141304358756543) (lf 1006739467) (lf 1006739467)) (node (lf 15503646887) (lf 1008911876090257472) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 7896071249239915102252) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141302345474265)) (node (node (lf 113811198697611) (lf 3391749) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174817457) (lf 7600977371862391160848) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 8855355988668131672116) (lf 1695823) (lf 1695823)) (lf 13429788193594314358828)) (node (node (lf 3691241497) (lf 3547567) (lf 3691241497) (lf 3691241497)) (node (lf 12416639157) (lf 1008906378532012056) (lf 12416639157) (lf 12416639157)) (node (lf 8855446076609772716176) (lf 9372081002112122585152) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16846315699)) (node (node (lf 34636831121423) (lf 3244417) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 9150666010240467468316) (lf 35738356244535) (lf 35738356244535)) (lf 1810587) (lf 136905775554745)))) (node (node (node (node (lf 548875) (lf 16980598971) (lf 548875) (lf 548875)) (node (lf 53328528793629) (lf 86865915133976) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691372719) (lf 9150404802561591132190) (lf 106115691372719) (lf 106115691372719)) (lf 16980386013)) (node (node (lf 42334217805837) (lf 70926889525313) (lf 42334217805837) (lf 42334217805837)) (node (lf 163831125229612) (lf 810727101253746704) (lf 163831125229612) (lf 163831125229612)) (node (lf 126458200178888) (lf 9372026947921477763116) (lf 126458200178888) (lf 126458200178888)) (lf 1892581)) (node (node (lf 97317584773263) (lf 3277077) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325524299827) (lf 9298275985030361579536) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 8265060179407863906358) (lf 44535523123217) (lf 44535523123217)) (lf 8523751527)) (node (node (lf 10671595675) (lf 3162467) (lf 10671595675) (lf 10671595675)) (node (lf 855787295844221082) (lf 963883575726948376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1098999269854691476) (lf 9150548944137946316878) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16712114357))) (node (node (node (lf 1409359877) (lf 139105067245805) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 1008895937198424092) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7084410014100092207262) (lf 9150593953745941037086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321431)) (node (node (lf 6346382602072256233604) (lf 141304358969537) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 6420241635954756255760) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143177) (lf 8855301942174068244526) (lf 15638143177) (lf 15638143177)) (lf 1941733)) (node (node (lf 3422724115) (lf 3326241) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 810734797835190296) (lf 134702859460773) (lf 134702859460773)) (node (lf 101553901283135817486237712) (lf 9298239977124063477814) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584194641)) (node (node (lf 85835946946058649289785356) (lf 3309935) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810925) (lf 6420178592157042720796) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426882073) (lf 9298276023513268551766) (lf 66526426882073) (lf 66526426882073)) (lf 136905775538391))) (node (node (node (lf 1122313) (lf 9445872510601273245884) (lf 1122313) (lf 1122313)) (node (lf 1008911880453079184) (lf 927837185984978990) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 7896017206044386557996) (lf 106115691421857) (lf 106115691421857)) (lf 70925010280481)) (node (node (lf 81605370723245044522893318) (lf 3187075) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 96768768655502) (lf 9297942718657935556624) (lf 96768768655502) (lf 96768768655502)) (node (lf 15906480331) (lf 9371909855430677545006) (lf 15906480331) (lf 15906480331)) (lf 16712081641)) (node (node (lf 10182836931262867980292) (lf 3178813) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 927837185984806936) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912724066449) (lf 8855365002464456196160) (lf 114912724066449) (lf 114912724066449)) (lf 9445818463007429755056)) (node (node (lf 121506572181645) (lf 3424633) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 9371810766343270563868) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101272265) (lf 1556542) (lf 15101272265) (lf 15101272265)) (lf 9372058511608756486326))) (node (node (node (lf 10403029131) (lf 1153061709118619838) (lf 10403029131) (lf 10403029131)) (node (lf 1450151) (lf 1080976071694614604) (lf 1450151) (lf 1450151)) (node (lf 1679561) (lf 9298023798844391161900) (lf 1679561) (lf 1679561)) (lf 123709622460577)) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32439284441139) (lf 9150503874056812068880) (lf 32439284441139) (lf 32439284441139)) (node (lf 6375989263) (lf 8855401024664405458996) (lf 6375989263) (lf 6375989263)) (lf 132507057873101)) (node (node (lf 3691241479) (lf 3211601) (lf 3691241479) (lf 3691241479)) (node (lf 16711622837) (lf 918836583665713176) (lf 16711622837) (lf 16711622837)) (node (lf 16309215443) (lf 8855446071655795523656) (lf 16309215443) (lf 16309215443)) (lf 66528306159669)) (node (node (lf 105014166282395) (lf 89620801413150) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956087) (lf 7527046288075924013086) (lf 69823350956087) (lf 69823350956087)) (lf 1826971) (lf 136905775325369)))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 1138821) (lf 1138821)) (node (lf 35736342749201) (lf 105564055535640) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200686117039) (lf 9298023791147809767454) (lf 140200686117039) (lf 140200686117039)) (lf 1810589)) (node (node (lf 81000834017453136398098442) (lf 70926620958785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 163831125229578) (lf 963849490866044944) (lf 163831125229578) (lf 163831125229578)) (node (lf 126458200178822) (lf 6863008546213539004462) (lf 126458200178822) (lf 126458200178822)) (lf 1925351)) (node (node (lf 97317584773261) (lf 3211543) (lf 97317584773261) (lf 97317584773261)) (node (lf 103916265447603) (lf 810733698323546136) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750395977) (lf 8265069186607118663734) (lf 53331750395977) (lf 53331750395977)) (lf 7583948847)) (node (node (lf 10671579283) (lf 3342691) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 1008923970718318616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384979) (lf 9150593980134220103758) (lf 14564384979) (lf 14564384979)) (lf 2023543))) (node (node (node (lf 10000375941) (lf 141304224719037) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954589) (lf 1008893184392585246) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588483047582) (lf 9372026940224896368670) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14967038159)) (node (node (lf 7527046286980775231620) (lf 141304224751809) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877965025444) (lf 7600833256674315042832) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758980235) (lf 8855337970971087274030) (lf 13758980235) (lf 13758980235)) (lf 974951)) (node (node (lf 14161191059) (lf 3244331) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1080950779503951896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858317001) (lf 8265006138411358617658) (lf 114912858317001) (lf 114912858317001)) (lf 7583965233)) (node (node (lf 88521223397517) (lf 3228021) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 7379472334386467536924) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66526426767385) (lf 9298240000213807661152) (lf 66526426767385) (lf 66526426767385)) (lf 136905775440087))) (node (node (node (lf 4899086345) (lf 8658083903) (lf 4899086345) (lf 4899086345)) (node (lf 1466531) (lf 1144009971319988270) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 7896026213243641315372) (lf 141300197744817) (lf 141300197744817)) (lf 106390194929471084095471648)) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 7379517363785671557136) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 9372026949020989390894) (lf 14027432077) (lf 14027432077)) (lf 16846266603)) (node (node (lf 12147925139) (lf 3244351) (lf 12147925139) (lf 12147925139)) (node (lf 855785096552530086) (lf 819754091852234776) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123709085524113) (lf 9371909865326282195008) (lf 123709085524113) (lf 123709085524113)) (lf 7986896947)) (node (node (lf 8117288054694580748428) (lf 3391869) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 8855364982673246896156) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117015867454570696) (lf 1998964) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 70926621139033))) (node (node (node (lf 909811796654784651) (lf 1148555360443547838) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1450149) (lf 1117005968225271886) (lf 1450149) (lf 1450149)) (node (lf 1646725) (lf 8855355984270085161004) (lf 1646725) (lf 1646725)) (lf 8302034753247350751392)) (node (node (lf 7600842271574581174406) (lf 3260685) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11289920815357093109778) (lf 8855364976076177129488) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14027448463) (lf 9298239976024551850036) (lf 14027448463) (lf 14027448463)) (lf 132507057823949)) (node (node (lf 10256777044239291973650) (lf 3342673) (lf 10256777044239291973650) (lf 10256777044239291973650)) (node (lf 4228358203) (lf 963875879145439256) (lf 4228358203) (lf 4228358203)) (node (lf 14564352149) (lf 9150512914241415659596) (lf 14564352149) (lf 14564352149)) (lf 66528306044981)) (node (node (lf 105014032031887) (lf 123156241842243) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 7379481342685233922078) (lf 34638576148511) (lf 34638576148511)) (lf 2056395) (lf 141303956185305))))) (node (node (node (node (node (lf 90117) (lf 9445854497302006923448) (lf 90117) (lf 90117)) (node (lf 8191210140627843104910) (lf 819744752043212816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891438) (lf 8855220868584682405918) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510321741)) (node (node (lf 24740152582149) (lf 70927023808609) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450121) (lf 1117015863829921888) (lf 1450121) (lf 1450121)) (node (lf 15503843529) (lf 8855364991469339918380) (lf 15503843529) (lf 15503843529)) (lf 843877)) (node (node (lf 44532435656719) (lf 3244303) (lf 44532435656719) (lf 44532435656719)) (node (lf 6863008549520194945170) (lf 9298122862643030704144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 8855274924974350483510) (lf 1712209) (lf 1712209)) (lf 139104127393965)) (node (node (lf 5972893717) (lf 3293529) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 1008916274136809496) (lf 105016045559987) (lf 105016045559987)) (node (lf 2007257) (lf 8855446073854818779212) (lf 2007257) (lf 2007257)) (lf 13724918087124272316468))) (node (node (node (lf 1335431) (lf 70926889558077) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 123156241842200) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911243935) (lf 8265069173412979130398) (lf 105015911243935) (lf 105015911243935)) (lf 6510338135)) (node (node (lf 112709673787531) (lf 116061638510494949099438144) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234829) (lf 7600761199080276983824) (lf 7315234829) (lf 7315234829)) (node (lf 1777865) (lf 8264979110216524578862) (lf 1777865) (lf 1777865)) (lf 1990819)) (node (node (lf 7674566190327676371080) (lf 3440925) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460787) (lf 963856087935844376) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843418129) (lf 9298122883533751631926) (lf 62127843418129) (lf 62127843418129)) (lf 1648386740367179854)) (node (node (lf 6862900449933387776138) (lf 3309933) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 1135030259721961496) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108007568621101266) (lf 9372062995410194464846) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113039213253971786519593046))) (node (node (node (lf 1351813) (lf 139104664527037) (lf 1351813) (lf 1351813)) (node (lf 123705863938193) (lf 918828887084392492) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862583841) (lf 7600842279266732589100) (lf 70922862583841) (lf 70922862583841)) (lf 17114587295)) (node (node (lf 43433863553039) (lf 141303419248833) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228243471) (lf 6862972500923845558288) (lf 4228243471) (lf 4228243471)) (node (lf 1679437) (lf 7896134300734210031662) (lf 1679437) (lf 1679437)) (lf 8121098345)) (node (node (lf 15944596496389) (lf 3162419) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228309043) (lf 819749693805658136) (lf 4228309043) (lf 4228309043)) (node (lf 132505178595529) (lf 9150548933142830039098) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 88521223348365) (lf 3211639) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021045) (lf 8264925057125391384604) (lf 139100906021045) (lf 139100906021045)) (node (lf 103972048137830297584074776) (lf 9372081028500401651824) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204310323383))) (node (node (node (lf 13490069641) (lf 141304358985919) (lf 13490069641) (lf 13490069641)) (node (lf 11745419399) (lf 1008906383028650038) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 7379562415175108132908) (lf 141300197728417) (lf 141300197728417)) (lf 123710025113761)) (node (node (lf 113811198713999) (lf 3326211) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 8855301925681393827856) (lf 11879686289) (lf 11879686289)) (node (lf 15906480269) (lf 9297978767246163886132) (lf 15906480269) (lf 15906480269)) (lf 68726792429645)) (node (node (lf 2080579603) (lf 3408193) (lf 2080579603) (lf 2080579603)) (node (lf 8120639543) (lf 864791188308672536) (lf 8120639543) (lf 8120639543)) (node (lf 8855378520966094717072) (lf 9372026958916594040896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16846348531)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8855446047466539712540) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1810643) (lf 141303956300021)))) (node (node (node (node (lf 155655) (lf 17114833147) (lf 155655) (lf 155655)) (node (lf 18144022470681) (lf 89620666875928) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691405495) (lf 9297969747952281223198) (lf 106115691405495) (lf 106115691405495)) (lf 8389369885)) (node (node (lf 24740957888517) (lf 70927023611969) (lf 24740957888517) (lf 24740957888517)) (node (lf 1908873) (lf 711647907975200784) (lf 1908873) (lf 1908873)) (node (lf 15503909071) (lf 9150593961442522431532) (lf 15503909071) (lf 15503909071)) (lf 843843)) (node (node (lf 114908697059469) (lf 3178773) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 9150666003643397701648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523155985) (lf 9298023804341949300790) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368015970476)) (node (node (lf 48930482233365) (lf 3375457) (lf 48930482233365) (lf 48930482233365)) (node (lf 138001394393267) (lf 1008918473160097816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810581) (lf 9372062994310682837068) (lf 1810581) (lf 1810581)) (lf 16980549875))) (node (node (node (lf 729663413244969092) (lf 141304224768245) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 53328528744465) (lf 774704902311346204) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551833775) (lf 8855401012569777553438) (lf 140200551833775) (lf 140200551833775)) (lf 8523604055)) (node (node (lf 112711552868493) (lf 141304359002337) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 6420178585559972954128) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270217) (lf 7600923345159537033262) (lf 14564270217) (lf 14564270217)) (lf 15906709733)) (node (node (lf 7674638256168252833928) (lf 3211553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447573) (lf 1134992876326060056) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192721) (lf 9298167919530025418806) (lf 62128917192721) (lf 62128917192721)) (lf 1648386739695894574)) (node (node (lf 33537319477269) (lf 3244399) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 1144046255204073496) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332287348761) (lf 9150666042126304673878) (lf 53332287348761) (lf 53332287348761)) (lf 113039213253971785714155574))) (node (node (node (lf 11208351879) (lf 9445872513900345000124) (lf 11208351879) (lf 11208351879)) (node (lf 1008894837821505680) (lf 900815593925050414) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96718788228421268288176160) (lf 6862999537914772619308) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 53332555800657)) (node (node (lf 81605370723237347941498886) (lf 9482770504547611443392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 7600842263873569800208) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153036) (lf 8265105211006091182126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16712016103)) (node (node (lf 10182728842672787832836) (lf 3309875) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091763) (lf 810743593928343576) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595473) (lf 8855355995265201438784) (lf 132505178595473) (lf 132505178595473)) (lf 1085497268139327664)) (node (node (lf 121506840682637) (lf 3309943) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557138605) (lf 8264961085922410414108) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709622509769) (lf 1310752) (lf 123709622509769) (lf 123709622509769)) (lf 9372063017957968232630))) (node (node (node (lf 106507) (lf 140204578889919) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1144019869408149568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602263833815416992) (lf 8265006130714777223212) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123709890961569)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 7896125277042280857616) (lf 16174686353) (lf 16174686353)) (node (lf 6376005711) (lf 7896134304032744914996) (lf 6376005711) (lf 6376005711)) (lf 13429734148748914294828)) (node (node (lf 5838725145) (lf 3424585) (lf 5838725145) (lf 5838725145)) (node (lf 12953526455) (lf 1080963973643681816) (lf 12953526455) (lf 12953526455)) (node (lf 1761491) (lf 8855355999663247949896) (lf 1761491) (lf 1761491)) (lf 16309182643)) (node (node (lf 4228112399) (lf 3277185) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244527) (lf 9372026939125384740892) (lf 35738356244527) (lf 35738356244527)) (lf 1827027) (lf 141303956300009)))) (node (node (node (node (lf 548883) (lf 17114816755) (lf 548883) (lf 548883)) (node (lf 18144022437905) (lf 94568939094040) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372703) (lf 7084387480700872769566) (lf 106115691372703) (lf 106115691372703)) (lf 15101304989)) (node (node (lf 80999653353768227677749252) (lf 70926889394241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 163830319906826) (lf 819734300642705424) (lf 163830319906826) (lf 163830319906826)) (node (lf 117661570236550) (lf 9372062976718496792620) (lf 117661570236550) (lf 117661570236550)) (lf 1925349)) (node (node (lf 114909770817679) (lf 3293461) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412517) (lf 9372062961325334003728) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192783) (lf 8855355989767643299894) (lf 62128917192783) (lf 62128917192783)) (lf 7584145455)) (node (node (lf 10537361555) (lf 3195235) (lf 10537361555) (lf 10537361555)) (node (lf 1126004373065261234) (lf 1008919572671741976) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (lf 16980549813))) (node (node (node (lf 1409392645) (lf 139105067245757) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 1008892084880957468) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9371810785588751548590) (lf 9298167906335885885470) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101321423)) (node (node (lf 7526974222789667537028) (lf 141304358904033) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 6862963493724590800912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (lf 2007269)) (node (node (lf 417811) (lf 3424553) (lf 417811) (lf 417811)) (node (lf 134702859460757) (lf 900806791724777496) (lf 134702859460757) (lf 134702859460757)) (node (lf 101553901350691461298487312) (lf 9372026953419035902006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8657969257)) (node (node (lf 85837127663781805736280084) (lf 3342703) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 7084261378811794538524) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769417) (lf 9372062999808240975958) (lf 66526963769417) (lf 66526963769417)) (lf 136905775538359))) (node (node (node (lf 1140924421) (lf 2089087) (lf 1140924421) (lf 1140924421)) (node (lf 1008911880453062800) (lf 1008901984982138926) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197744829) (lf 7084369473998944649260) (lf 141300197744829) (lf 141300197744829)) (lf 70925010214945)) (node (node (lf 87420906365067) (lf 3195139) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465417232526) (lf 9371729694952907980816) (lf 104465417232526) (lf 104465417232526)) (node (lf 13758980237) (lf 8855446057362144362542) (lf 13758980237) (lf 13758980237)) (lf 16175145161)) (node (node (lf 10182836931263069331460) (lf 3244349) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802505322675) (lf 1008901980485435416) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353741) (lf 9150512907644345892928) (lf 132506252353741) (lf 132506252353741)) (lf 1990771)) (node (node (lf 121508719730837) (lf 3449251) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 8855355975473992138780) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711950553) (lf 1704016) (lf 16711950553) (lf 16711950553)) (lf 2039929))) (node (node (node (lf 13624254603) (lf 9445881521099733975230) (lf 13624254603) (lf 13624254603)) (node (lf 1515687) (lf 1080976068271767619) (lf 1515687) (lf 1515687)) (node (lf 15369609417) (lf 9371810775139363586092) (lf 15369609417) (lf 15369609417)) (lf 141302345441441)) (node (node (lf 7600770206283894702214) (lf 3178765) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289668611578937106450) (lf 9371864802941729341456) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14027448523) (lf 9298122882434240004148) (lf 14027448523) (lf 14027448523)) (lf 132507057873069)) (node (node (lf 5838921759) (lf 3244369) (lf 5838921759) (lf 5838921759)) (node (lf 16711688377) (lf 1008908577555300376) (lf 16711688377) (lf 16711688377)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (lf 68727329415221)) (node (node (lf 105014166282383) (lf 105564055560256) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356146207) (lf 8264916051025648255006) (lf 35738356146207) (lf 35738356146207)) (lf 1728715) (lf 141303956283609)))) (node (node (node (node (lf 1204357) (lf 9372081034555501134010) (lf 1204357) (lf 1204357)) (node (lf 53328528793617) (lf 112161125400600) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200686117023) (lf 9371810767442782191646) (lf 140200686117023) (lf 140200686117023)) (lf 16980353229)) (node (node (lf 81000834017453136196747268) (lf 70926084087873) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1008885487810838544) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (lf 1990887)) (node (node (lf 114909770817677) (lf 3227927) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973740181) (lf 819740897712504856) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 8855364996966898057270) (lf 62127843418185) (lf 62127843418185)) (lf 8523669583)) (node (node (lf 10671579275) (lf 3178861) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 1080981565829988376) (lf 1548349) (lf 1548349)) (node (lf 14967054551) (lf 9298167932724164952142) (lf 14967054551) (lf 14967054551)) (lf 66528440377399))) (node (node (node (lf 11074117765) (lf 141304224653533) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910161) (lf 783720904101576748) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371806279240076607646) (lf 9372062969021915398174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114587351)) (node (node (lf 7527046286980976582788) (lf 141304224686305) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062946280693858444) (lf 7895981161854204739600) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15772278987) (lf 9371846805035894243374) (lf 15772278987) (lf 15772278987)) (lf 843815)) (node (node (lf 12013756563) (lf 3260715) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1116979577059786776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085573325) (lf 8855301948771138011194) (lf 123709085573325) (lf 123709085573325)) (lf 70926084186193)) (node (node (lf 103914654638235) (lf 3277173) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 7600833263271384809500) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12691900407449987498056) (lf 9372026976508780085344) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 136905775308983))) (node (node (node (lf 4899151881) (lf 8523833463) (lf 4899151881) (lf 4899151881)) (node (lf 3020201989) (lf 918833290969448500) (lf 3020201989) (lf 3020201989)) (node (lf 141300197744801) (lf 8264961094718503436332) (lf 141300197744801) (lf 141300197744801)) (lf 106390194929471083827036192)) (node (node (lf 96216999387271) (lf 3260675) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460911) (lf 7896026197850478526480) (lf 12953460911) (lf 12953460911)) (node (lf 130306960662733) (lf 9372062977818008420398) (lf 130306960662733) (lf 130306960662733)) (lf 15906726091)) (node (node (lf 10537312389) (lf 3277119) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974287311026) (lf 918833285130780696) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 132505178546321) (lf 8855446067257749012544) (lf 132505178546321) (lf 132505178546321)) (lf 16577896691)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7084401006900703232156) (lf 9150512887853136592924) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 778333) (lf 2015350) (lf 778333) (lf 778333)) (lf 70926621122649))) (node (node (node (lf 1155085) (lf 2105473) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 1135020364117164099) (lf 1515685) (lf 1515685)) (node (lf 1876173) (lf 9150503889449974857772) (lf 1876173) (lf 1876173)) (lf 9445746397716005191840)) (node (node (lf 7600842271574514024582) (lf 3293453) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920815357227327506) (lf 9150512881256066826256) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 122609573945487) (lf 9372026952319524274228) (lf 122609573945487) (lf 122609573945487)) (lf 132507057823917)) (node (node (lf 10256777044238889271302) (lf 3178841) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 4094124083) (lf 1008911876090232856) (lf 4094124083) (lf 4094124083)) (node (lf 2007251) (lf 8265105227498765598796) (lf 2007251) (lf 2007251)) (lf 68727329300533)) (node (node (lf 122608365592719) (lf 131952334995523) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672815) (lf 7527055295275178770462) (lf 69823216672815) (lf 69823216672815)) (lf 1663131) (lf 9445854497302812360920))))) (node (node (node (node (node (lf 155653) (lf 9445854496202495295672) (lf 155653) (lf 155653)) (node (lf 999903581619609742) (lf 900809545336029200) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 96114251527134608856825886) (lf 9150368773764572102686) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8389402717)) (node (node (lf 24740957921293) (lf 70927023808577) (lf 24740957921293) (lf 24740957921293)) (node (lf 1908913) (lf 1135030262339436640) (lf 1908913) (lf 1908913)) (node (lf 13893181575) (lf 9150512896649229615148) (lf 13893181575) (lf 13893181575)) (lf 942181)) (node (node (lf 44532435656717) (lf 3260687) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061901273753084066) (lf 8855446040869469945872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523156041) (lf 7896071254737473241142) (lf 44535523156041) (lf 44535523156041)) (lf 9298240007368016167116)) (node (node (lf 3825475609) (lf 3342681) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 1080973869248479256) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777813) (lf 9150666036628746534988) (lf 1777813) (lf 1777813)) (lf 13724936101522781798452))) (node (node (node (lf 1204363) (lf 70926889492541) (lf 1204363) (lf 1204363)) (node (lf 35736342732817) (lf 123151745310744) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866543) (lf 8855364983772758523934) (lf 140200551866543) (lf 140200551866543)) (lf 6510338127)) (node (node (lf 112709673787525) (lf 116061638501487749844697152) (lf 112709673787525) (lf 112709673787525)) (node (lf 59927477723149) (lf 7895909104260166680592) (lf 59927477723149) (lf 59927477723149)) (node (lf 1908937) (lf 8855274920576303972398) (lf 1908937) (lf 1908937)) (lf 1089999768121016482)) (node (node (lf 7674638247921714299016) (lf 3490077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517816152213) (lf 1008892084880637976) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 9371909859828724056118) (lf 62128917192777) (lf 62128917192777)) (lf 1648386740367179822)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 1144037459110920216) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (lf 113039213253971786519593014))) (node (node (node (lf 1105927) (lf 139104127525053) (lf 1105927) (lf 1105927)) (node (lf 123708011454621) (lf 1008900885470511148) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567457) (lf 8264925065921484406828) (lf 70922862567457) (lf 70922862567457)) (lf 9371954918370892693662)) (node (node (lf 43433863667727) (lf 9482770506747171700928) (lf 43433863667727) (lf 43433863667727)) (node (lf 516143) (lf 7084333429808762830864) (lf 516143) (lf 516143)) (node (lf 59929625501773) (lf 8265069182209072152622) (lf 59929625501773) (lf 59929625501773)) (lf 7584161865)) (node (node (lf 29139004497941) (lf 3195187) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161715) (lf 864785690750451736) (lf 65425170161715) (lf 65425170161715)) (node (lf 114912858284177) (lf 8855446063959214129210) (lf 114912858284177) (lf 114912858284177)) (lf 141303419117745)) (node (node (lf 103914654638229) (lf 3228023) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 8855220867485170778140) (lf 103916399599773) (lf 103916399599773)) (node (lf 12691900407449987383320) (lf 1146892) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 140204310192311))) (node (node (node (lf 900799099506311300) (lf 141304358953183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503581351) (lf 1080963977066709046) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 7527136367765052981292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345490593)) (node (node (lf 96217938911371) (lf 3350935) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 9371810759746200797200) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 8855274923874838855732) (lf 130306960629901) (lf 130306960629901)) (lf 68726792233005)) (node (node (lf 5838675987) (lf 3506497) (lf 5838675987) (lf 5838675987)) (node (lf 4362543157) (lf 918834384642424856) (lf 4362543157) (lf 4362543157)) (node (lf 8855446076609906966672) (lf 9298276011418640646208) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577880275)) (node (node (lf 2214846479) (lf 3178881) (lf 2214846479) (lf 2214846479)) (node (lf 9298023808193998979228) (lf 9150593952646429409308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1810635) (lf 136905775554793)))) (node (node (node (node (lf 548871) (lf 16980599027) (lf 548871) (lf 548871)) (node (lf 18144022470673) (lf 85766403489816) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115691405487) (lf 7896026205547059920926) (lf 106115691405487) (lf 106115691405487)) (lf 1843421)) (node (node (lf 42333143932933) (lf 70926889590881) (lf 42333143932933) (lf 42333143932933)) (node (lf 8560118009300832780424) (lf 774698303697911824) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 14430101639) (lf 9371954890327439704108) (lf 14430101639) (lf 14430101639)) (lf 942147)) (node (node (lf 88520417992841) (lf 3195157) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 9298239956233342550032) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 9371846809433940754486) (lf 53331750412361) (lf 53331750412361)) (lf 9298226494919463764140)) (node (node (lf 2080612379) (lf 3440993) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276699) (lf 1080976068271767576) (lf 105015911276699) (lf 105015911276699)) (node (lf 16443482261) (lf 8265105228598277226574) (lf 16443482261) (lf 16443482261)) (lf 16980582645))) (node (node (node (lf 1089541) (lf 141304224768237) (lf 1089541) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 783712101566103580) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200551833759) (lf 9371909846634584522782) (lf 140200551833759) (lf 140200551833759)) (lf 8523604047)) (node (node (lf 112710479093893) (lf 141304358969585) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 7526983229984559317008) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 7896071250339426730030) (lf 14564335817) (lf 14564335817)) (lf 1908965)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1144000075715018776) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461298487368) (lf 9371954895824997842998) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1974385)) (node (node (lf 33537319477261) (lf 3260783) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 1135043453861691416) (lf 68723839311917) (lf 68723839311917)) (node (lf 66526426882121) (lf 9298239994716249522262) (lf 66526426882121) (lf 66526426882121)) (lf 113039213249465437307715638))) (node (node (node (lf 1171591) (lf 9445872513899808129212) (lf 1171591) (lf 1171591)) (node (lf 1008911880453079196) (lf 918829992434565166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268019740704) (lf 7084360466799689891884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 70925010280529)) (node (node (lf 81605370723245044590043146) (lf 9482761497348356702400) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015105872015) (lf 8264925050528321617936) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432139) (lf 8855401021365870575662) (lf 14027432139) (lf 14027432139)) (lf 16175145189)) (node (node (lf 10182836931263069331474) (lf 3326259) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 837765192095219736) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 7896134310629814681664) (lf 123709085556937) (lf 123709085556937)) (lf 1153054011597390000)) (node (node (lf 121508719763613) (lf 3342711) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138589) (lf 8855256896282189807644) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904298930391) (lf 1458226) (lf 136904298930391) (lf 136904298930391)) (lf 9150697582724241866934))) (node (node (node (lf 122891) (lf 140204310257855) (lf 122891) (lf 122891)) (node (lf 466993) (lf 1008916278633300040) (lf 466993) (lf 466993)) (node (lf 614467) (lf 8855301941074556616748) (lf 614467) (lf 614467)) (lf 141302345474209)) (node (node (lf 113810124955783) (lf 3424517) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855301943827497320592) (lf 8265060158517142978576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436465167) (lf 8265069185507607035956) (lf 5436465167) (lf 5436465167)) (lf 13429788191944442740780)) (node (node (lf 3691192327) (lf 3375437) (lf 3691192327) (lf 3691192327)) (node (lf 16711622839) (lf 1116992771199516696) (lf 16711622839) (lf 16711622839)) (node (lf 1990867) (lf 9371864833728054919240) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 86441664369572614550798350) (lf 89619861889040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738356244511) (lf 9372062967922403770396) (lf 35738356244511) (lf 35738356244511)) (lf 1827019) (lf 141303956299993)))) (node (node (node (node (lf 9518817189505810874372) (lf 17114816747) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 35736342749209) (lf 98966985670680) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117047) (lf 8855301933377975222302) (lf 140200686117047) (lf 140200686117047)) (lf 1810637)) (node (node (lf 81000833945388945089052676) (lf 70926621089889) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1342104577880981514) (lf 918813493921251344) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 126457663258758) (lf 7896017207143898185774) (lf 126457663258758) (lf 126457663258758)) (lf 1990885)) (node (node (lf 114910844559503) (lf 3326229) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 711654505045000216) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 9371864823832450269238) (lf 53331750412305) (lf 53331750412305)) (lf 8523751503)) (node (node (lf 10537361547) (lf 3228003) (lf 10537361547) (lf 10537361547)) (node (lf 1126004373065261210) (lf 1080977167783411736) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376071255) (lf 9371909873022863589454) (lf 6376071255) (lf 6376071255)) (lf 16443547829))) (node (node (node (lf 9592469058911473827845) (lf 139105067180221) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 88521357631633) (lf 783713201077731358) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588751548574) (lf 9150666011339979096094) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 17114603743)) (node (node (lf 7527046280383705464964) (lf 141304224751857) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 7084324422609508073488) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 9298023799943902789678) (lf 13893214411) (lf 13893214411)) (lf 1876133)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 963857187447488536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298454544) (lf 9372062982216054931510) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8657969233)) (node (node (lf 85837127663781805736230924) (lf 3178869) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 95507501207548606221221916) (lf 9371657643955939688476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332287234073) (lf 9372081014206750490710) (lf 53332287234073) (lf 53332287234073)) (lf 140204444672215))) (node (node (node (lf 1677795333) (lf 8658083959) (lf 1677795333) (lf 1677795333)) (node (lf 1351843) (lf 1080959579020197934) (lf 1351843) (lf 1351843)) (node (lf 106115691389089) (lf 7527091331768779194412) (lf 106115691389089) (lf 106115691389089)) (lf 106390194929471084095537232)) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 855780697969049742) (lf 7896017190651223769104) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871693) (lf 9371954891426951331886) (lf 130305886871693) (lf 130305886871693)) (lf 16712016073)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1080959575597105176) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178579089) (lf 8855401031261475225664) (lf 132505178579089) (lf 132505178579089)) (lf 7986913395)) (node (node (lf 121508719730829) (lf 3187075) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9371864809538799108124) (lf 103915996946589) (lf 103915996946589)) (node (lf 16711885001) (lf 1769560) (lf 16711885001) (lf 16711885001)) (lf 70926621139061))) (node (node (node (lf 10403045515) (lf 1153061709118423230) (lf 10403045515) (lf 10403045515)) (node (lf 1368201) (lf 1080977171206242382) (lf 1368201) (lf 1368201)) (node (lf 13758963845) (lf 7896107278036934131756) (lf 13758963845) (lf 13758963845)) (lf 141302345375905)) (node (node (lf 7600842263877932630150) (lf 3195149) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357227335731) (lf 7896134284241535614992) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 114912858300559) (lf 8855446060660679245876) (lf 114912858300559) (lf 114912858300559)) (lf 139104127639757)) (node (node (lf 10256632915856673882118) (lf 3260753) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 1531963) (lf 1116994970222805016) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 7896134317226884448332) (lf 1777875) (lf 1777875)) (lf 68727597867109)) (node (node (lf 122606352326799) (lf 112161125400643) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823350956079) (lf 6862972508620426952734) (lf 69823350956079) (lf 69823350956079)) (lf 2056403) (lf 141303956283577)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 113260637044760) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309487) (lf 8855337962174994251806) (lf 105015911309487) (lf 105015911309487)) (lf 14832738461)) (node (node (lf 81000834017453136398098436) (lf 116061638510497148659695712) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315267629) (lf 1080943082922508304) (lf 7315267629) (lf 7315267629)) (node (lf 1477229061658451976) (lf 8264961095818015064110) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1892515)) (node (node (lf 114910844559501) (lf 3277079) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025331) (lf 864776894657298456) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 8265105215404137693238) (lf 44535388905489) (lf 44535388905489)) (lf 8523669551)) (node (node (lf 12550660251) (lf 3195245) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 1144031961552699416) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577667287) (lf 9371954909019137376334) (lf 16577667287) (lf 16577667287)) (lf 69827109511255))) (node (node (node (lf 1155205) (lf 141304224653501) (lf 1155205) (lf 1155205)) (node (lf 123705863954577) (lf 864785697394393132) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 6862972516317008347180) (lf 1581121) (lf 1581121)) (lf 14967038111)) (node (node (lf 1171471) (lf 141303956250849) (lf 1171471) (lf 1171471)) (node (lf 1062952877965025420) (lf 8264916043329066860560) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893197963) (lf 7600977388355065577518) (lf 13893197963) (lf 13893197963)) (lf 1908967)) (node (node (lf 14161436819) (lf 3309867) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 1144001175226662936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595533) (lf 9298023806540972556346) (lf 132505178595533) (lf 132505178595533)) (lf 141303419347177)) (node (node (lf 86322065875085) (lf 3309941) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187757) (lf 9150359765465805717532) (lf 106115557187757) (lf 106115557187757)) (node (lf 12691792317210438467608) (lf 9298276029010826690656) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204310421719))) (node (node (node (lf 9731907719) (lf 8523800639) (lf 9731907719) (lf 9731907719)) (node (lf 12148121765) (lf 927840490224205876) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171361) (lf 8855256905078282829868) (lf 106115557171361) (lf 106115557171361)) (lf 106390194929469984315408416)) (node (node (lf 113809185431687) (lf 3285391) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 8264961079325340647440) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 9372080992216517935150) (lf 130306155323533) (lf 130306155323533)) (lf 137454793089226)) (node (node (lf 12147990677) (lf 3326271) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974287311014) (lf 1008905279020367896) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 132506252353681) (lf 9298167925027583557696) (lf 132506252353681) (lf 132506252353681)) (lf 16846332147)) (node (node (lf 8117414157133615939724) (lf 3359103) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401697964) (lf 8855401011470265925660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1007643) (lf 2097280) (lf 1007643) (lf 1007643)) (lf 70926621122617))) (node (node (node (lf 15944059559947) (lf 70927023841393) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351817) (lf 1080981569252753494) (lf 1351817) (lf 1351817)) (node (lf 1679493) (lf 9371864818334892130348) (lf 1679493) (lf 1679493)) (lf 9445746397716005126304)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893197967) (lf 9298276004821570879540) (lf 13893197967) (lf 13893197967)) (lf 139104396091597)) (node (node (lf 10256777044239291973638) (lf 3211609) (lf 10256777044239291973638) (lf 10256777044239291973638)) (node (lf 4228341811) (lf 1080969471201902616) (lf 4228341811) (lf 4228341811)) (node (lf 1728661) (lf 8855401037858544992332) (lf 1728661) (lf 1728661)) (lf 13724936103172250681444)) (node (node (lf 855771900802187406) (lf 138549404860483) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216672799) (lf 7600842271570151194654) (lf 69823216672799) (lf 69823216672799)) (lf 2056347) (lf 9445854497302812360888))))) (node (node (node (node (node (lf 548869) (lf 8523849851) (lf 548869) (lf 548869)) (node (lf 999903581552459918) (lf 927820693310562320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96114251527134608588390430) (lf 9297942726354516951070) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510321693)) (node (node (lf 42333143965709) (lf 70927023743073) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515657) (lf 1144037461594194016) (lf 1515657) (lf 1515657)) (node (lf 15503909065) (lf 8855401020266358947884) (lf 15503909065) (lf 15503909065)) (lf 827459)) (node (node (lf 88520417992845) (lf 3293455) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 9150593946049359642640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 8265006136212335362102) (lf 53331750412365) (lf 53331750412365)) (lf 9298240007368016167084)) (node (node (lf 5972959257) (lf 3359067) (lf 5972959257) (lf 5972959257)) (node (lf 138001528627387) (lf 927853678659469336) (lf 138001528627387) (lf 138001528627387)) (node (lf 16443449493) (lf 9298239989218691383372) (lf 16443449493) (lf 16443449493)) (lf 13724936103172250566708))) (node (node (node (lf 1335435) (lf 68727329366077) (lf 1335435) (lf 1335435)) (node (lf 53328528777233) (lf 131952334995480) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866527) (lf 9298086841542593069086) (lf 140200551866527) (lf 140200551866527)) (lf 8523620447)) (node (node (lf 95118293082253) (lf 141304359002361) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 8855139796094808195088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646729) (lf 9297996778346138517550) (lf 1646729) (lf 1646729)) (lf 1876069)) (node (node (lf 7674638256168252850316) (lf 3359007) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 1080949679992307736) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 8855446061760190873654) (lf 53331750363153) (lf 53331750363153)) (lf 1648379043114500142)) (node (node (lf 15944730714125) (lf 3162479) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 1117024657037197336) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287348809) (lf 9150593984532266614870) (lf 53332287348809) (lf 53332287348809)) (lf 113039213253971786519461942))) (node (node (node (lf 122887) (lf 9445872513900345131228) (lf 122887) (lf 122887)) (node (lf 123708011454609) (lf 819750800632234030) (lf 123708011454609) (lf 123708011454609)) (node (lf 96716463925156082222497824) (lf 9297942734051098345516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1843297)) (node (node (lf 81604190059559036492267526) (lf 9482770506747171569856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 385039) (lf 7379481334988652527632) (lf 385039) (lf 385039)) (node (lf 59928820162573) (lf 8855364992568851546158) (lf 59928820162573) (lf 59928820162573)) (lf 8121032777)) (node (node (lf 29139004465157) (lf 3227955) (lf 29139004465157) (lf 29139004465157)) (node (lf 7986405427) (lf 918828887084204056) (lf 7986405427) (lf 7986405427)) (node (lf 132506252353743) (lf 9372026955618059157562) (lf 132506252353743) (lf 132506252353743)) (lf 1153054011597586640)) (node (node (lf 121506840682645) (lf 3252619) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021037) (lf 9297942725255005323292) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272279) (lf 1163278) (lf 15101272279) (lf 15101272279)) (lf 9372063017957968363734))) (node (node (node (lf 1138699) (lf 141304358953151) (lf 1138699) (lf 1138699)) (node (lf 12282290311) (lf 927847081589628992) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595480224) (lf 7600923344060025405484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123709890961617)) (node (node (lf 113810124955787) (lf 3375365) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 7527172381168909221904) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 7896125296833490157620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429788193594314358860)) (node (node (lf 2080579591) (lf 3522881) (lf 2080579591) (lf 2080579591)) (node (lf 8120639513) (lf 963870381587218456) (lf 8120639513) (lf 8120639513)) (node (lf 8855446076609906933904) (lf 9372062987713613070400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16577880243)) (node (node (lf 4228128799) (lf 3211649) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (lf 2056413) (lf 136905775554777)))) (node (node (node (node (lf 155659) (lf 16980599019) (lf 155659) (lf 155659)) (node (lf 35736342749213) (lf 89620801110040) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405471) (lf 8855256897381701435422) (lf 106115691405471) (lf 106115691405471)) (lf 15101305037)) (node (node (lf 42334217674757) (lf 70926889525345) (lf 42334217674757) (lf 42334217674757)) (node (lf 3959808045) (lf 783705503086870544) (lf 3959808045) (lf 3959808045)) (node (lf 15503843463) (lf 9298239971626505338924) (lf 15503843463) (lf 15503843463)) (lf 1594336947097862210)) (node (node (lf 114908697059465) (lf 3227925) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 9372026932528314974224) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434569) (lf 7896125297933001785398) (lf 62127843434569) (lf 62127843434569)) (lf 9298240007367613317292)) (node (node (lf 3959676955) (lf 3514795) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610995) (lf 1135019264605519896) (lf 138001528610995) (lf 138001528610995)) (node (lf 2007189) (lf 8855401038958056620110) (lf 2007189) (lf 2007189)) (lf 16712114405))) (node (node (node (lf 872488965) (lf 141304224768189) (lf 872488965) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 927827290380328988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551768223) (lf 8855446048566051340318) (lf 140200551768223) (lf 140200551768223)) (lf 6375989279)) (node (node (lf 112711552966797) (lf 141304358969569) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 8855148803294062952464) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 8265006131814288850990) (lf 15638077641) (lf 15638077641)) (lf 16443613413)) (node (node (lf 172051) (lf 3277089) (lf 172051) (lf 172051)) (node (lf 103915996881045) (lf 783713199668314136) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553310987325458780586000) (lf 9150666024534118629430) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8657969261)) (node (node (lf 33537050976269) (lf 3285391) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1144052852273938456) (lf 68723839311901) (lf 68723839311901)) (node (lf 48934106505241) (lf 9372026971011221946454) (lf 48934106505241) (lf 48934106505241)) (lf 140204444672243))) (node (node (node (lf 1368199) (lf 9335178535360133824700) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624773776) (lf 918829986596020270) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421881) (lf 7527082324569524437036) (lf 106115691421881) (lf 106115691421881)) (lf 53332287299617)) (node (node (lf 81605370723245044590043142) (lf 3162371) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 104465417232550) (lf 8855220860888101011472) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323595) (lf 9298122879135705120814) (lf 130306155323595) (lf 130306155323595)) (lf 16712016101)) (node (node (lf 10182836929063844724740) (lf 3359035) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 918829986595848216) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178579145) (lf 8265069192104676802624) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011328954544)) (node (node (lf 103914386137229) (lf 3375481) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472885) (lf 8855301932278463594524) (lf 139101174472885) (lf 139101174472885)) (node (lf 136903762043081) (lf 1540156) (lf 136903762043081) (lf 136903762043081)) (lf 9372063017957162926262))) (node (node (node (lf 9597722763) (lf 1153061709118619870) (lf 9597722763) (lf 9597722763)) (node (lf 89464347826477860477239304) (lf 1008918473160097859) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 680003) (lf 9150449846254446313516) (lf 680003) (lf 680003)) (lf 141302345441489)) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 8855355968876922372112) (lf 1466419) (lf 1466419)) (node (lf 5302214671) (lf 8855364995867386429492) (lf 5302214671) (lf 5302214671)) (lf 110016824881924623227781164)) (node (node (lf 5838921753) (lf 3178833) (lf 5838921753) (lf 5838921753)) (node (lf 12953526453) (lf 864793387331960856) (lf 12953526453) (lf 12953526453)) (node (lf 1728659) (lf 8855401035659521736776) (lf 1728659) (lf 1728659)) (lf 68727597867123)) (node (node (lf 88521357615247) (lf 89620667195420) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956091) (lf 7084324430306089467934) (lf 69823350956091) (lf 69823350956091)) (lf 2056415) (lf 141303956299961)))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 98960543219736) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691307167) (lf 9150449838557864919070) (lf 106115691307167) (lf 106115691307167)) (lf 2072797)) (node (node (lf 81000834017446539126980612) (lf 70926621089857) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 163831125213194) (lf 927820693310210064) (lf 163831125213194) (lf 163831125213194)) (node (lf 126458200129670) (lf 8855247898978539700270) (lf 126458200129670) (lf 126458200129670)) (lf 1876131)) (node (node (lf 88520417976457) (lf 3162391) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 783712100156669976) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434513) (lf 7896134305132256542774) (lf 62127843434513) (lf 62127843434513)) (lf 8523751471)) (node (node (lf 12550643867) (lf 3260771) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450842) (lf 1144027563506122776) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7986683991) (lf 8855446074954330406990) (lf 7986683991) (lf 7986683991)) (lf 9298276040563618513076))) (node (node (node (lf 1122437) (lf 141304224719085) (lf 1122437) (lf 1122437)) (node (lf 106113677910173) (lf 918821190502998046) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 9298239963929923944478) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101321375)) (node (node (lf 7527046286980976582794) (lf 141304224751841) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580074636) (lf 7527046280379342618640) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (lf 1892455)) (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1008893184392282136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 9372080996614564446262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8657969201)) (node (node (lf 88521223397525) (lf 3195253) (lf 88521223397525) (lf 88521223397525)) (node (lf 95509714830349899919622172) (lf 7084324429206577840156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66526963769369) (lf 9150666047623862812768) (lf 66526963769369) (lf 66526963769369)) (lf 140204444672183))) (node (node (node (lf 4899020805) (lf 70927023792191) (lf 4899020805) (lf 4899020805)) (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 7600878308063751618604) (lf 106115691323553) (lf 106115691323553)) (lf 106389051217826615441096736)) (node (node (lf 113809185431691) (lf 3227907) (lf 113809185431691) (lf 113809185431691)) (node (lf 104465350049934) (lf 9150395787665754980368) (lf 104465350049934) (lf 104465350049934)) (node (lf 15906513101) (lf 9298239972726016966702) (lf 15906513101) (lf 15906513101)) (lf 9150666052579048063176)) (node (node (lf 10537312403) (lf 3211583) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 1144009971319816216) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 9150548936441364922432) (lf 132506252353737) (lf 132506252353737)) (lf 7852679219)) (node (node (lf 6936696433977169445004) (lf 3219847) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971869) (lf 8265069172313467502620) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904298930377) (lf 1933420) (lf 136904298930377) (lf 136904298930377)) (lf 66528440393817))) (node (node (node (lf 13624270987) (lf 1153061708849987774) (lf 13624270987) (lf 13624270987)) (node (lf 1908903) (lf 1080977167783411779) (lf 1908903) (lf 1908903)) (node (lf 1876169) (lf 7896125292435443646508) (lf 1876169) (lf 1876169)) (lf 9445746397716005191888)) (node (node (lf 7600842271574581174410) (lf 3244301) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11289920813158069854226) (lf 8265069165716397735952) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14966989007) (lf 9298167918430513791028) (lf 14966989007) (lf 14966989007)) (lf 130307900154029)) (node (node (lf 10256777031044749737990) (lf 3293521) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 34638710399027) (lf 918839882200645656) (lf 34638710399027) (lf 34638710399027)) (node (lf 16443449555) (lf 8855365009061525962828) (lf 16443449555) (lf 16443449555)) (lf 68727597867061)) (node (node (lf 122608365609119) (lf 113260637044803) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956063) (lf 7084333437505344225310) (lf 69823350956063) (lf 69823350956063)) (lf 1728667) (lf 136905641107641)))) (node (node (node (node (lf 1138823) (lf 68727732084845) (lf 1138823) (lf 1138823)) (node (lf 18143888220177) (lf 113254932701208) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911309471) (lf 9298059819944828796958) (lf 105015911309471) (lf 105015911309471)) (lf 16980353181)) (node (node (lf 86321394720907) (lf 116061638510497148659695680) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094009357) (lf 6420169578360718196752) (lf 4094009357) (lf 4094009357)) (node (lf 12101532535098593320968) (lf 9371765740242601426990) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1990891)) (node (node (lf 114910844690577) (lf 3293463) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996995749) (lf 918820090991050776) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192781) (lf 8855401025763917086774) (lf 62128917192781) (lf 62128917192781)) (lf 6912860207)) (node (node (lf 12550627475) (lf 3244397) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 1080987063388209176) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577650899) (lf 9150666037728258162766) (lf 16577650899) (lf 16577650899)) (lf 69826975260727))) (node (node (node (lf 11074183301) (lf 141304224522429) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454623) (lf 864785690951942188) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356260897) (lf 7084333445201925619756) (lf 35738356260897) (lf 35738356260897)) (lf 17114587343)) (node (node (lf 25840603766799) (lf 141303956250817) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8855211853688846254096) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 8855355985369596788782) (lf 15772246155) (lf 15772246155)) (lf 2023655)) (node (node (lf 945853788618653843) (lf 3326251) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424645268) (lf 783720896249823256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858316945) (lf 9371810782835944980538) (lf 114912858316945) (lf 114912858316945)) (lf 141303419347153)) (node (node (lf 103914386186389) (lf 3342709) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 6862972507520915324956) (lf 139101174472891) (lf 139101174472891)) (node (lf 12691900407449987498008) (lf 9372063005305799114848) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 140204310421687))) (node (node (node (lf 13490004103) (lf 115457138711704186634616894) (lf 13490004103) (lf 13490004103)) (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 7084387488397454164012) (lf 106115557105825) (lf 106115557105825)) (lf 123710025179345)) (node (node (lf 96217938927759) (lf 3293443) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 7084387473004291375120) (lf 16174686383) (lf 16174686383)) (node (lf 15906611405) (lf 7896026217641687826484) (lf 15906611405) (lf 15906611405)) (lf 1941613)) (node (node (lf 12147925125) (lf 3350935) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161190) (lf 1080962874132037656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8855446076609906966728) (lf 9371954901322555981888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443662547)) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697948) (lf 9150548916650155622428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 104576584825608356753915930) (lf 113643749955258445145505848))) (node (node (node (lf 42333143932939) (lf 70927023841345) (lf 42333143932939) (lf 42333143932939)) (node (lf 1908901) (lf 1080981565829988419) (lf 1908901) (lf 1908901)) (node (lf 125358017413252) (lf 7896134299634698403884) (lf 125358017413252) (lf 125358017413252)) (lf 9445746397715736690848)) (node (node (lf 18143082831885) (lf 3162383) (lf 18143082831885) (lf 18143082831885)) (node (lf 100617462112403) (lf 8265105194513416765456) (lf 100617462112403) (lf 100617462112403)) (node (lf 14966972559) (lf 7379535399074901999670) (lf 14966972559) (lf 14966972559)) (lf 139104396091565)) (node (node (lf 10256777044239291924486) (lf 3227993) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 3959840795) (lf 1116998268757737496) (lf 3959840795) (lf 3959840795)) (node (lf 1810649) (lf 9150548943038434689100) (lf 1810649) (lf 1810649)) (lf 112434676557187077582389300)) (node (node (lf 999887088878043278) (lf 139648916504643) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 69823216607263) (lf 7895990176750040891422) (lf 69823216607263) (lf 69823216607263)) (lf 9224371956932425629850) (lf 9445854497302812229816))))))
set_option maxRecDepth 524288 in
private def p529141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c00b80db08fe0a7c03d8e251baa374c6e38e911bb6017c6e984850912165c63b8c7f1576142471d8c8681b7036c7224e9b8ece0c2a06dc4c3053e008c010806901b637642c787611b920c2c0198375012e3a6614b8e9791e63a564ea893481b701a4261829f0046008400b80db061a0c5c1818dc906ea0a5c49a88d111e602640d2816081b738946ea8dd30ef23a446ed87d700d2036c46889350d0b0b1c14940db80f61a1447989b501321e040d68823075e372c6ee845b156a036c749c2c7187d3a460348045004600843b3830b06ea13b414f8297058e3a36746893c9cab39546e64e8f86f638d272ac04d1caa371a746c0cb1d1723844834e5582663a0472a8e89928e236449c837b1d0f01b4742c2c705313a0e48088d5128a3952740c311061e38167028dd89cff1a0c42988670e461cd46ee4e7d858e1c9a73dc133061e39d60c1814e9c7b1bd435247799c4a1a9c71e87791b9239dc73a4e79858639c273bc3411ba2008c0108dd3009a013c6e381eb06860d246e68ddb0d7e0b0c3b386a506161b6436d839509da0b5c2f8819d0a022ff273acdd11baa01146e9804d1b8e060c09781eb02ea246c46c89031ce70b0c2768e7180da0342728c37705e91de602687791b8a38f46e78dd11ba6371c03481011ca139be011802106820d2418387671bb539b601080170636058272ec31105f139461618e5d1ca12cc617181248ef338f46e78dd11c4a3754353801f002e374c271847f0936163c6ec8b3105360de43bc80b301fa01346e382c300da0a4472ece5d1cd724dc72fc9d712011de66e881a5038605740de8dcb087e1de40818e45809a371a598c0170d4e138c2c78dd908fe126c71e8dcf1ba238946ea8dd31c52391407e81a5038605740de8dcb087e1de66e5864f1ba2061c0f38233125a23644bf804d0b8a07f43bc8b309c7b38946ea8dd31c7a372472f8dc5056a073c7224e5f809a397a734c58f1bb139963eb87a89cbf374472f88dd1392371c03481010586397448088d5126e3992733c29b0525399634286830046008414c837506fa3734190830906061d843b383411bb2376c3eb885d0f49397e482804d1b8e01a408082c31cbb0114723c1eb018d38f66e88e250d4e391c71e89489c8f374471286a71c8e38f646e8e5f1cba38f46e24e5d9baa374c7228e5d03aa072441e83d31b961a046ee818b0c9e110c5bd4e3d91b6011471e4e5f91b6011415a8dc51c7b01ac71e4e479ba238946ea891d1c8e397c6ec4e638c9a1f642dd4e5f808a008c010804d1b8e060c09781eb02ee05d42cb83410686376c6e6875b06460c1a72ec4e3056a38a4722870f00ba0724175804d0251391e4c089111c4a3754353801f002e374c72e8e5f1c8e371427180b908fe072424d8dcb0316193c0a987790b89391e7128e471ba9397615a8e5c9cc3275c49b4e5f834a38946ea8e451cbb3714723c033123a24440228023004201346e381eb030604bc0bb8175029e165c7238341061a376c6e68e5b8ece0c1a722c01f002e138c05c4e258d4e011400b8dd3009a128c6e3847f0b06161426184e31bb237246e2803300d2040471e88cf11a6236c46888d511ba23cc4da89011292025c04a81a51c4a06a46e78dcb1c8a37440f582c3018d391614d812f009a371c3538685008a008c2288e49103a20f437a8ddd1cb60f6c18687810faa376c35f859d0d4a12443b384e91b9a39140654e5b8d0a0dd41c18dcd062a0be2724c68507ca0f8418683750706392272cc387106a0f8272bc10703e6094272ac6851ca70dec17c4e5185860de414c415382a600140a64e4f825e06040a64e4d88b6372a3f6c7ed1bb5392e0f180c89c930be46e64e47825e1a1418a82f702de053a471c8e511c5391614782f89c8700cc71e809b119e39064ea88f29c7f16146e44e3d8d0e00cc09780149c770bac0924e3993aa25ba44bce391c76366444b8d4e9c77225444d8d529c73367c6cb88991aa138de1818dcc9c6b0a7c14b4e33825e0542718c29f012538be21c8dd08ce719cc6e540db85ba017406d81249c4304cc7104e2d86860bea715c101019538a600f801709c602d2713c4e31b8938962c281af1b910c7618e83270519388e14d82b5052e01ac6e24e218686387e1be82fa9c3b005c25684d708fd01f603e80810029386e24d84e90b26013424948fd91ca23f270cc1a90295385e33a846304a5385609b802a8e7f1cfc6eb4e138ece1a92708c4dd0e7e1592707c75b0d5e1a922e3c5c71ba93836004800f02fd382e2b585a28953164c2cb8493095237520bcc8d91236002e0bc800b02f9010601e80411b8a06a46e447a78f4e1a243d54e09903a1df43c086a9062e381e6eb883d1b9d38162c78dc89c0701046e44e01809a12526ffc5830296060c6ea4dfd894637526fdc6850dd937e61a083471b9a09643b08df7865204dc1834df5858a0de414f82909be71d9c12c830b06aa1d9c1858309069a0c7c146410b821615926f8c29b054a371401e80b89bdf0c4418b8dcd1b92096409b803900551f0e1868311062e37346e48767026e1a943e183069bdb0b143954deb88fe01042c84de98eae1a3a6f3c04d09f203d26f2c43f03d210126f1c2c506f20a4204ec2a5035e026604c80030139378607e810b0236371c6e582c9019f07a4066c0cd0012033a6efc10b1b89) (ReplayFast.packedGroup 6 0x11541ba8423081b10347788ea3126e0b4446a826304ca24040658c4b89d213b46e984a18942125222acec31b962b641a080311b923a6c6e68ef70d221a5435886b30d6a3aac6eb8dd903c610d4228845508ae373c19b82b906f60c441508c4a9def00c46e48ad906823a6c6e6802f1b8a3b0c6e581c3058e014c01680030002162c76280cb1202235449b8ef105261afc1bd829b1b9e114421a81e303ee07c475587630eca17fc269807301713b0e56c8341058e014c02a8005000600040f280c711fe240448188d111aa236449489b5126e251448d81770b263bdc35f8dcd0fa21f3c34a87530eb61f4c6ec80311b9200bc6e2805300aa00b40018ef116c20a4c1ba82f11b9e0a6c0e78ec307c220743c04eff8ece3732775c6a91dd31bac373829b103a0f9276cced912693b0e21e84531dd608c25b0c37b1cb92b6654782c7006237240178dc500a6015402b802d000a000c0008ee503ca372c5b0885308562b6406589011206241c46a88d911c224dc48d89b102f63b9c77f4b61858e00bc6e2805300aa00b40038005000600045b08ddb0d723b0c35386b31bb21d54347899311aa240448c80cb02f6164c7524ec3858e00c46e4802f1b8a014c02a802d000a000c0008ea11d8a05ec77180ca96c300bc6e28ee503ca372c0f18a8f058e014c02a8057000a000c0008ec315b2032c480890311aa23644a2891b02f61afc2c987d11dee1d4c6e682fb06ea2d8256cc4ed1ba6046c2508ad896c310d42288dcf06f62d82761c0311b9200bc6e281c3017a014c016841104c20b44751c0bd02320b6416f80b10176093c03984d909c6374c6eb84ed0e622be431985009d37096409b8e9a969b1d4c3ab8ec2958f374c3988ea6951f0b1c0178dc500a6015402b800300022d341a08ea31b962b1c0658901120e2354470893713623ba477d8a8f10a63bfe77c8ddd0e56219c77ec6b91bb53bee1ba8ef180060a62774c02f1b8a00b43498ef110a61cac39486b91bb6219c7744ef180a601540018ef5151d3a8e5a68341058e00c46e4802f1b8a014c02a802d000a000c00081e5018e23fc4808903120e234446a88d911c224a449b891b136205dc2c98ea51dce3bc477d8ddd10ce3a8a77dc8531df300bc6e2800305261ca414d872d0e6a1cbc6e98dd709b21ac43844ef18b260d0402a8ef11b9a3bdc6ed87a116ad3bde3b386bf0fa13bc61a08003068e376c35f87d10d2a3bc477ac37505313bc60178dc500a601540168003086610f414c823106f6373c2298eeb9bba194c3288dd31baa1364256847e9dcf164c34986990d3e3a846ed8eeb0fa12d3616380311b9200bc6e2805300aa015c002800300023b940f28dcb1dce2b1c065890311b2246c0bd8593169a214c7788dcd04b204dc2c785851baa165c6ed87670d7e0d4c43383070d4a1f3418d86ad10093bc6001800100a6015c0178dc5158e032c48388e11362240446a8945126e00c46e481c31de20014001829305321cac14d837b0d12373c17b8451061a0f6a5a6c001000a0154163800300a6015c0178dc51dca07946e58ac70196240c46c891b02f6164c0188dc903c62d346e685851baa165c6ed87670d7e3bce1a987d0969b01545a68ef186ea3bc2563c4ed1ba6046c2508ac69de3014c00180011ddf032c4808eed91aa24dc14c4b4d886e11446e7837b16993a9627484ed1d8a374c3488ea49dcf3b940f28dcb03c60b1c0188dc9005e37140298055005a001400180010d263b1406589011206241c46a88d911c224dc48d89b102f6164c7508ddb1dce3bae42988670e523ba66ee8ec18e6a3b02773c69f0d32000c3e883531b9a0a641ba837b086e11446e74ee5858e014c02a80050006000406381751dc7240c770c9c712352a3e219843b04762a3a76fc64f0b893b7647289209d873b0c6ec4eab858e014c02a800500060004063890311b2246c0ba81770682164c7558edb8fa2376a72ec0051cb93b66468897b0b813b5e2c987c69dab26d43c24ed382320b9405844a38946125a768c6ad0d6a0a32767c9171d9b27544da4ecb938a271c4d54ec98afa17fa763c94b0ef205ea72ec7571cb93b162768ec09d871acc3524ec19ba61364250847e9d7f0c3417b4ebd8eaa1e1275dc4a11ba53ae640e882107be114c6ee4eb78d5237a275acdcd1d6704dc190838306113ac62a58dd29d5f1ba4756c6a91cd13aae0188ea99d4237222e7c7d30b2611fc2e785c11ba93a9e26184d90a62374a752c4a109213a8e6ed8ea18b2e3a7e2c28dd49d3b1d5435488d513261a3a748c05300aa0014001800112022464064817502ee13a41a385931bb613b46e984a10d7e124272ac11b09b202ca721c45106420e0c1ed4e25800a1d6417d4c8792322c0e4eb894495c3164c2cb8dd509461242552c13704b20c841c183028ef3238448f40db9b9a04dc190816080bf374c02f81011c89017e03d8e5507360d046e9805f009a371c74880db1bb638946ea86a70046008400b8dd3056e09ec13e827f04ba2cc418387611bb220043eb8ad70ef62c4437f8703161611fc5788509090a2bea06dcddb0ef238946ea8dd305c6036c24284890b2e13b457a40db85c60b641708ddb00d20a6c6ea86a7008a005c23f84c30e06165c06d8ae116060eac1d78ad51c862a9463fc15d1b91036e2b585a30c7618f421c405f809a)) (q (ReplayFast.packedGroup 6 0xd041a483471ba237345528dcf053e02640d68dcb1e5307cc22d84389e4f0014000817f03c607ac6e8845b04913c860d281c501320a946e74f1f8e621c8a78dc37506f20df46e78dcd038a0c841f14ead80060a4a1fdc0051c5903e63918727000a00041ff83fb02fd03de07b801f01f12b1e4c488fa94db0a8c02b4a01800a00040c381e702ed16161bb8e5c8943000c22ac29f0525103641e84631191015e00182930dd6015649a805393aa266a028c005000600040bb8ee301a100c677180c8805f00c46e48585140210346e3804d006237240178dc500a6015401684551bb61afc02880571e2612842c584fd09fe37546e58dd30c9e01bc02686791d5a04e409a8f1f10d617fa250c6bf1e26013424a8499094a16843e287b50942162c33c44a19baa3c4c6e58dd30c9e163c6ec806f1c2a373479084a10056298c54183430fb637444338ddc894337546e58dd30c9e163c6ec81351e363c7c4338ddd0e9e1f6c6db44559baa00b40188dc9005e37142068dc700de013470a8dcd0b1e37643ab8055000a00041a385970d721f5c0bd8f190f5101462068dc7009a1afc028805789f21282028c02d005e37140188dc9081a371c500805300aa015c0288ac70b1613f427f8dd51e26372c6e9864f009a01bc33c8f2108aa12045c144558cf237546e58dd30c9e1afc24b84a5144619e46ea8dcb1ba6193c0158139026a17fc22a8f1f0f8e1f44536836d06ae1cc47688f25940a375a563c02d005e37140188dc9081a371c50086bf009a014c02a8495093212942d0859f0b162b1a791c8e113052b1e6ea8f131b96374c327806f0cf23c8451186791baa372c6e9864f005604d478d8ac69e43042454d4f1f9b9637441008f1d83ce2cda78dcb8b1c7f14245c94ac78cf237546e58dd30c9e29b454786db0e962e7a536c6791baa372c6e9864f08aa17fc5cf874b0d62281636c86a4940338fc5368853005e371401680311b9210346e3806f009a38546e6805300aa015c00280011baa280408381c30162281414d8ac71bb61d641a385970d7205ec3d68f19923e26244e54ac780de013401581350272138c6eb84d91ba61cc427084d309861afc78c84e909fe2b1c2ff845512e2205446a86a5133a1a9c3754a01805e37142718dd709b2374c016805500a600c46e4840d1b8e29b43988dd5098601bc0268e151b9a015c00280011b96193c29b896f11a2245c5008ddb068e165c0bd4a0189b2374c2718dd70e62130c6ea8dcb0c9e14dc4b788d1134e214c27084d3009a01bc500802b027204d478c84e909fe1ca42ff886b058a374278cc6bf092a1264239863b0f7a17fc78bc8150d493ab6511802a94db38fc5368dd49c7338e44c84a6d94da376c01680311b9200bc6e2840d1b8e01bc0268e151b9a0d1c2718dd700aa001c00280010b2e05ec48c88d513261ae475b8e6894db10346e3804d14da128e35f859d094529b60178dc509c6375c26c8dd3098600b40188dc9081a371c037805300aa015c3988a6d020e070c058829b1e2e13a4753897111aa267475686ea9e2f01bc0268107038602c42718dd709b2374c39886bf092a03d425282d90e962a72786c8c91bb928162718dd709b2374c3988a0514121294769874a94db00bc6e284e31bae13646e987311baa1afc27084d3098610346e3804d00de00c46e4805300aa015c0168dcb0c9e14dc4b7897311a2236448b897f140200ac09a8a6d0932125c27f84a50cf22e7c54d81090e9529b635f80311b92015402b80050002164c2d0817b0b8611547864a0189c2138c26c8a6d02122802536cdd31baa372c3278dd70e62013478b84ff0cf229b454084a50e953c5e6e98dd51b96193c6eb87310d7e126424a85a1094a19e43a58a809e2b232c6ee4e7f9cfe3742789c06f020e070c0594e3f806238fa788c9af12e93c3e0038efa9e1b0d043e987c89e1704e409a85fe9c2b096470a47e78fce3752784c93713ae2462783cec50d22312a782c96f1e07275447f4f01858e032a77dc6a90d1d3be63588dd69def23444da877c9dcb193c2de4ea39b9e0c846e64ac789b22b1a750c8d112f616f256cc071037a068a22ac7630eca1152547c4d300e613022a5c54b025111562c585fe881b00c46e4805300060004163840d1ba207ac0638ee512020d041a1834911aa37346ed89371df63a6a206c2c7006237245478ad9068211546ed83471bf237346ec87551d42078c0f281731b9616146ea87d70062372409b82590d7200bc6e2802d081a0c2c751869510a63b14773c7a31d573b2c395440d806237240178dc5038602f4029802d000600041ba840c9d4700c46e4813704b20c2c21a869508b6377442a8eaa9d4300c46e484551bb60b1c0298055000a000c00080c71206236448d8ea102ed3a46397872888ab11544338ddd151e10bc20c8853058e02f40188dc9005e3714029802d0006000474881e51b96070c75182d104c6099475586b11bae1cbc6258ec381963b063948907920e26244d84eab805e3714029802d0006000476280cb120e23844d88ec10e513a460188dc915b20d045478455084a3a6c6e688671bba214c163802f1b8a014c02a802d000a000c00080c71d22240c48388d511b2238449b891b136205dc2c98ea51dce3be222ac0311b9200bc6e28ec31b96070c54782c7017a014c01680030002) (q (ReplayFast.packedGroup 6 0x374c7b78dcd068637442298f9b09a2137c41e808311a223fc49a8fa31f51020e41e84530afa374c6ea8929010624dc46a89011f520e1c7d6c3850bfe3e5c6e38fab82023e3a7d4c4351f4a3e9c6e381011f193e9e7cb81f90bfd3e963b186d91035020e2be80831f470dd41c383851de217fc1638f9d9f2e371a041c433086a0afc0f18ead0536020c04583e1038a372c0c3864f045d3e6e1a08f6f1b9a3dac6ec87571bae3e6c7a9899a9f370d047b58dd91bae1aa46e28dd309863e2e3988f4c9f0b000c15f8f8185460a4a7bdc0f91b8a374c6ea84c31f0a375c26884df0b1e37647bd88d111fe245c49a89431f16373c7bc8dcd1c723e027c5c58f1bb215f441e8f8b1ba23d446e38f971f2a0df47ce4f8b8d7e00142298e391b9a1d5c7cd82fb05ee23d41ba830d11aa0f7c4b881c51b9604147af8e451f153dee2618dd51ba603e46e28f851bae163c6ec84df09a224a44b78f7b1b9e08cc6e88f9f1b8e04047c84f9f8d6215f435f802d009a3e5c6fa893911b2251c7bc8dcd1c26385436c80750bfd08ce2c78dd909be134471c8dcd1ef225144a388d511b2240448c8939046604040828dc71b9607cc7c9c45b1f263e8421b42338d7e130c1198f9f1f430dd471ac0031c6908ce21e845b1b96061c32781ad04653e7e7c68dc7009a3e2c6e581f3086e3e4e15f84a09f1b000c00084ed0196032415f81e3086d3dee47984c31baa374c07c8dc51f0a375c2c78dd909be13442be883d1f1a37440ae8101020a371c6e58f97038a118c7cf83df07c20c847c98dcd12763dec7cd415d907a25bc49488f30b1e37642be8f0f1f22371c7cb815d1f3f0dd47ca893911b2251c7cd8f9d9b9a3d6e3b38f5a9f371d5c7c4415d91e63db41908dcd0eae3e244a388d9127205747cccf9307c13e5e02686bf0b4213fc24c4f95858a3bc27c9c29b058a3ab27c8c005000213b47a881eb1206236448d817f02ea16bc2d5852e9f1b375407c8f851bae20f447984c31ba637142c78dd909be134435f84531c7237343ab8f89128a251c46a88d9123224e47c6864501fa04040828dc71b9607cc0e282488c8b130c6e988f309a2137c71c8dcd08a620f42c78dd90eae3e244a388d91272251446a8919120225bc6ea857d0d7e3e3c6e3804d02ba3e2c7c88dcb070e0e140f985ff0b42199427f86449f1700140008f8a9f23114c41e83e10536114c41e84df0986026475681a5057e0f8421b870103f607cc33c88c89f1f000c00084ed1e013e36229883d1f1a03f408081051b8e372c0f981c5049e0f7c3328387070a3b227c6c96f11e600140008f6d06ea3bc41638e231b8e0f9402681c51b963e2e0c3864f1ec605ec24d85930a5e13a424c4f89800a0bec17b8375061a3db41ef81051f0f07146e54e1384b2384a7c2cdc51ba6130c7bb8e689f070dec14b4f778e621aa47bb8dcf054a1bac4cd88d1126a250c7bc8dcd1efe3e066fa8dd09ea3000c0008f509eff000c1a98e9b1efb0dd414b4f778d52001c0018f7d11a224d44c88eb70d1e37343a98259026e0c8418483751eed3df6354899b1e9b0a8c3754f0f88c63c3c0f38dca9bd337a47a682f69ef726bc4a44f79800a1d5c18882f69eef0a8c14b4f759b9a3dce1a98aa49edb3db41ef4f0f887a118c6e581870c9e08c24ccc757000a0dd417d894d1e1e23944cc4f6d87ba069414d80989ea313b47a84f61858a0a6271cc7670d7e3d8207ccdd30986138c26984e11bae38e435f83411ed63764354802d000e1cc47b6899b11a2245c4c889a71d6e1a3c6e687531eae1f446e385930b42167c2768f5901f237427b6c6a906821b9c4138dcf039e3db47b8cdcd1edf096409b876706420c1a7b6c6a90dce209c6e786eb05362074003800506861d5c75b8dd1132e114c46e8eeb07c22524186837505f13dae3ad87e30f913da64138f6786221e127b2c1f115b30e1456c4ee5830e3b927a9c8d113223c3a71cc58f09c6375c35f802d1ba637542618dd91c72126c3988f5311a2269c7508dcd1eae371c2768e7c9ea71cc4354802d000e25ec4cd86e7104e373c0e78f4f1b96061c3278f631232246c46a88d913263d1c481868f1b9a1d4c3b782591eae3acc2df8dc71ba2164c7a94f63830e00140008f5f02f6371c2c9804d092d3d862be83531eb216843e84f5f800a00040c38f5d83ca05d27adc13704b20c841848389071617fa7acc3531d360e341c785fe9c7337642718dd7005a001400084c31c72372c0e187311e9e266c4ce88d111aa245c4d38ea112e237347ab8dc709da14b4298872701fa02fc79385ab02e93d5e0378f55809a38527a9c02d000600047528f5183d63d227a7c6a9000e001437386eb103a209c14d8dcf08c60f941f0830d06420dd46e682f31d6e3d364a489af132d3d2e23884909d4326447504f49858603427a3c9931d43001c75b4e39800a00040c3864f1c72164c0bd8ea1122d38e635f802d000e1cc47a28dc700de013470a84991b9a13a475b8e390a593d16002800103ca040c0ba853712de3d0e4ea89169e830014000817f03c607ac1258f3f820e371a79ec60f0ced3cee15086ec9e7339a479bc7550fae1e8a79ac6a913361bb2799c7551e633994797c9c311aa264c7874e419c82245a796c2bf06820d241a38dd11b9a2a942508dce9e530d041a48f291ba139963aa8e649e57) (ReplayFast.packedGroup 6 0x1d546e68aa51ea6373a1cecddd1bae37644108dd50fb60d046e9873b0c9a130c35f86cf1b9e0e746e687670dde3a6c3e485a1071e389479e88491b710e7641086a90eae0c443bf89b5136e26e446888d511b2250c4f3899f1cba22941ce86ec8d9f1d347b986cf1b991d366ee8dd71bb220846ea87db1ba61cec3268eb70e9a36f47128db88d9f1afc6ee8dd71bb220846ea87db1ba619342708da90b423cf436787630f62211c6de46cf9bba375c6ec88210682374c39d8dd50c9a1f247128a811b72211c408880f1a8a1a9417886cf19ea0cae19588049c4b1b443a88281100936a635f8ddd1bae376441083411ba6375432687d10ec6211c1c58677140318cc7a5438b9b5205bc5d1405380be37746e98dd70e76375432680050002014c6e8838b1bb6165c3ec88570f5627044e189cb11a2235447089e5128a247c44e88a302fe208441283ed1bb2373c71283331f62128609b8dcc8717163c1c5447b9332266a1c5c6bf00be37746e98dd70e7637543268dd9104228041c58dcf09c212844288dcd08f61d9c33b86330d02168424c849103861f1c7368e69894a2012500cddd1bae37644108dd30e7637543268eb708f61d3630786770bda139a23dcdd51bba37643ed8dbd1b7234ac1b6874c87171f6c35f8dd709a628046e68259026e1d9c1908309071611ec36e8e12940320843548ea10eae3bda029c0531baa375c6ed85971e6639a206dc2590ec23aca029c05f00a6036c2c78ddd1ba6375c39d8dd50c9a37643ed88211d6e28042d08f3d1a561eec6de4eb78c36139c2fc8846940337546ee8dd90fb6348c6d88dad069e1d36368880481b7375c02f8ddd1baa1d346e78a011bb21d6c06d825906a637da500c4a11b9a134c2708e388e9b3dcc06d47478e9a0a143a340538b1e164c35f86ef1b9a017c6ee8dd31bae1cec00384c31bb21aa44108eb70dce014c4c8499991a2250a377c7671de5036e02f8dcd01b637546ee8dd71b9a373c73484a1904a1aa47bc83110fb61d5c07cc94d0efe23944df40db80be37746e98dd70e76375432684c3039e39a435489991d421f6c410875711a2266c4da89e50dde1dfc452829b061a10f41ed405f9ba6375407c8ddb0b2e036c02f8dd10692138c6e284a11b9a28046e78fb7138637e646a89371be9280609b83490b2e0c847d8891f11c2272c7db44a18692165c79883490b2e3f0c2c784631bb2372c7328f1914010c0e0fb85fe80bf130c6ea8dd301f2376c06d8f6d06820d1c6e68aa51b9e37e46ec875509c6371426884df005a001c001829f06060dd41c6838f052e24d449c88d111b223cc4ca868f00be385403c84a106360c9479482cd059603a406a8f2b051a1af425284949e57129c0324f299e523cac0828dca894304dc12c83070d361dac2ff84ff08e21252181c341154a373c09b8259005a001c6e9830306160c6c192869b0ed61da47e484a1126e24e446a88d9120226547c6868f1b8e017c70a80750bfe07ec27f843b092a0b3416584a5094e0a327e4c2bf058e10ec6e381f903f617fa7c9c1f11b953db62cb8f6d1b9e138c6e28fb7000a00044e189cb11aa238449b891f02fe05ec0f181871f26372a798cdcf1e6239a27e3c9c7128d3f1607e85369edb130c229883d1f86373412c832107063acc1ef8761038a073c6ec8dcb1b8a399408289cd11fa3db27e1c83d09863e147dbce651cd13e260e78dc49f0b1d6400289c11386234446a88f3128a3e2417b8e251b8a0c341ba81cf07bd036e6ed8dd701b637441a48f851b9e3edc7344fc185923d440f584091f7f24147dec9af12b53eee0018fb985420a5a7dbc5970eaa1f5c73286a9104e3bdc4e04f859bb637441a48597005a000c7c28dcd04b204dc1908fb11232247c46a88e1126e272c7328dd90ec20c241ba829705320a8c1618dc51f6b3d5c6e34fb1805a28046e581c502c13e166ed8dd10b2e1d641a48005000600041be8e25128a251c46a88d91232270c49c817f0f5a0ffc14c40db9bae130c06d8dcf1f0a37347d88df91bb21d547a9cf531e6b209c1508f349f63375c2cb8fb11bae371415284c31cd23994354882713921bb47d9c8dd13413ec60168f571b8e3ecc7d88dd89f6704dc12c802d00060ca43b0830906ea0a8414b893711aa24647af8dcb038605827d8c5971e653e166eb80db1b9e0d1c00182a106f63ec2798ce651ef237ee58189c281b7165c002800108a6036c6e28dfb1b9a096455283831d660d043b08dd91cca270c4e588d511c224dc48f817f03c63e1421b4dfb9cd20d1c3ac85971e61036e01681cf01b6073c229859700060d1c6fd8dd9066620e41ef83e506ea0a6c7d8ce251f5f25247cdc2971ef7237449d4dfb9cca3d1c4eb89c281f300b435f80f91ef60d047b58dd91f36373c6fd86b11c6a374473b83431b9a3a6c7098e150db206841ca4e359b8a137c26886bf1ed6376471c8e351b993e360018001020213b47c680c908b607946e54e3596c238d47b3c947138e24e271ac37b1c6937ee6e783411b8a1afc2618dd7054a209c7b38dd10686373412c81370ece3a6c18387c906ea0c343e98dfb11a224d47ca4dfb8d52266c4da8dfb0efd3d9e2618dd70d52371415288270dda267c46c89b91336234449a8f671efe37327d1c7d30ef93d9e41386a90eae3d9a7cdcf7b068203e46e2857d0d7e)))) (q (q (ReplayFast.packedGroup 6 0x2f7c39c844d0c160ebc0c68965036620264778924836f18740db84d11d910e0600080051bb61d5442985970fae1e8c4e588e1123e05ec0c4818702fe271446c89ab1206374c1c08dd11ea2371c0268d448703372c0f189c111a223cc43d8dd309860f9c22d8e5d116622bc4558d211b6236ac6ab84210e7211346a18961031e20241d088f11b9e253c7c283809cbb130c1268251034a07140e180fd1b9e371414f80989b6709646e64cfd8c76382a588c4c31baa374c0298dd90ff6375c01686bf10ce21846e88b1106820d0c6e68f6f19e73a6c60586b11c25302e3498e77072a068470a4b1180a6219c6e888610d7e130c6ea8dd31bb21fec6eb8853181633cc5888dcb115636cc67e4e3d9eae37326d9c6f71e363e547e089371b8e235402689a91a8b12642748dec9817376442987c5150d2c466e98053098637543fd8dd710ce21944308b110d7e214c6058dd10d7e33f63588e1319ef28c46e64cf3800a000426181870c9e079c0ba89171236234446c896f12063d446e3804d0932125c274849b0a5e04147134c0b9ba21a7c35086f50de21f3446682c5146210f46e683551816373c1bc8f9519c7100c644c93713ae255a605c1371ba20b1423184610642372c16783090c9e079c1c4820118012c4642987b7150f37440168a311b9a3dbc74d8375072a3f040d08a859eaa371a518c75706fa0fec7b38f948ff7214c3fd8ddb0b2e1d543eb8f2f0f451fee35488671ba21cc43fd8341068637347b78e9b1b9e0dd441386e71336281646889351f751fee39886a9005a00140008f771b8a2814468899b0dce209c6e781cf1e9e372c0c381e702ea246448d88d511b23d1c48187fa940b00b447f8ea10ff73d447da8dcc80a7163c02947c190aa36ea0dec1bd1b89178e37887c080bf061c5b440539baa374c02f8ddd0c9a37643ed80531bb6165c13e87fb140a17842f1860f0b46369a502cdd91bba373c411827d1baa1f6c6e9864d140a28c42f78631109636f2518cdd91bba373c411827d1baa1f6c6e9864d1e7a168c6de85f5109528166ec8ddd1b9e208c6ea87db1ba619346d38db10cee17bc42547fb80a6376c3fd887f86820d241a387ff9ba22a946e647fb80be014c13e8dd51bb6165c6ee8dd90fb6374c3268005000239944e588e1123e05ec0bf818703c6372c0e287fb0ad6168c318824d1b7e114442b8dd08ff7377442a8db284fb1fec14487fe80a7375402f8ddd1bb21f6c0298dd30c9a1afc13e834109be1b3c2be86b10b423cf43818dcf104621fc3e48dbd0ec6212a43fcdd91bba373c4118dd50c9a1ec43a686f51c261a946e6887f062229823a6ca850d4a1bc439a8db88e073cf46ea8dd31bba19346ec87db0d62138c6e284df09a20d047b78dcd0686374471285ff0e9a06fc1c287b1140a2a1c38186f50d4a28c40458a44950f37546ee864d150a0cac3e086a4940b37546ee864d103a0cac3e086a5150221f454347c18dee1f02367cdd51ba637743268dd909be0d0435f87d10f9e1d9c3b18dcd0d9e373c4258823062221fc67b8cf30cee18dc0b98c0a90ff0dc419b827f10091b3e1a086bf0fa21d9c6e687650ec61a7c34a87cf1baa374c6ee864d09c637143678f971402371c080887f100a0a1414586d1024a1cd4582487f9ba637146e3810105020a1c0928a9b02de2bfa367c3431ba237546e98ddd0c9a138c6e284df09a23cf42ff81bf070a1b3c1c587030dfa1f0639a8c8901162f8a367cdd51bba193440e832b0e0e1cd46dd8d4510fe0bc46ad83cb19e90cae38086d106560f8a13ec6bf1baa017c6ee8dd90fb6014c6e9864d140a373c411827d0b423cf435886cf1a5234ac53187b11c791b3e3e087bb150638f46de427d9bb2017c6ee8a051b9e208c35f80531baa374c32684e309a2137c13e87d10f9e1d9c3b18dcd10960c446958ce30cee18cc1b88e69092109f66e28dd91bba373c41186bf1baa1f6c6e9864d0d9e1f1c3b387631b9a212c1888dbd19fa19dc1b483371f2e09e413e8dc7024a04045884a058d7e375402f8ddd1bb21f6c0298dd30c9a138c6e2857d0d6222942d08f3d15ba34a46d48a630f62281256ecf3d0d6237546e98ddd0c9a1f043dd874d15062812452cdc509a215f435f8dd51bba37643ed8dd3114a1b3c56e87d0914b37142be86bf1bba374c3e3876311491b3e1b687b3100a09dc3674b079b8a15f46ea8ddd1bb21f6c58385a11c4a36a43dd874c9c4b0e1c41a8fa4960f37142be86bf1bba374c58387d10f9e2b763b18da91f2e280439a8dd31b8a371c0808dd51bba193456e8d270da238ec14388049b53137c2688dd51ba637743268f3d0bfe34b40df8bcb0116316c38187011a5621f46934b079bb23714268857d0d7e37546ee87db1ba60d3c1ab86cf0ec61ecc452c74d1f2e1cd46e98dd51bba19345008dd31b8a371c0808b071b6e38ec0248063092d1d3626f84d11baa374c6ee864d1e7a17fc6df81bf17ca022c64587030e0236f443e8db68d9f1afc6ea8dd31bba19343e38805050a1b4436a8491092e01346e3850105a21cd431982c719a5014e2c78052873b03cc6e3405380a60d0402f8ddd1ba6375c39d8dd50c9a00b43a6839d1ba20d241a18ddb1b9a1afc3b38f571d361f443e48dc70b4238940f58f3d185e0674103439d80be37646eb80530682130c1ce8ddb068e) (ReplayFast.packedGroup 6 0x2040d2861d0386371427382a50132040425c8a8481031a0c373899f11b226e44cd88d1122e1adc3448be71a8a1df404087d31b8a1f1c2c98f4081f337646eb8dcf104e014c6e98dd50986372c07c861b109e17e4273873107f5228646e890487f7209c341802d11d61b9c081899b1b8e23447ab89431ef2373207ccdd51b96061c5d1407d9baa014c5528dd70d6e374c26180f90c1e232c0e2866511423744474881d11761cc46eb86890d06001c00280011ba6130c373899b11a2233c48b89431a8a15f403e8f5b1b9a0df41fd48e9954a22846e88dd71ba61cc423181c509861d341908cf6914319943078dd71ba6114c450881d105e22ec39888e89d4315f473448e99ee637340e28dd70d06001c00280011ba6130c47486e71a8a266c46888cf0afa39a403ec4d3096a371403e8bd90e362faa734c4e71e163d942ff48a19ee6373422981c51bae1a2434180051cd21cb446287d31cee0c344504e778d12001400183e507be0a6c1ba8faf05f539a67b98dcd0d121a0c00284c30e9a0c3417b894311a2266c375829b0afa0f841c383850bfe0a8c72ec4d31b8923a63448683000a245c48c88d111aa266c4a28ebf1dd1232e6e98dd51b9619e40c385a11f2e18cc6e3849109361cc47a240f99bae014c0168dd31baa130c07c8dd112c623a4465846307a2372c310891711a224a478780fd020a040c705cdc51b8e01bc05848cb8986374c6eb8dd112c623a440e88cb0c42372c12980fd0e6235126dec1eb1b8d351635b86890d06001400086e7133a267c46a88d912e226e429b8533093613a4248859302f616e43be48cb8d121a0c48b88d1133626d4373872d1f46232a4b1c1a5038a073c6e58dc5030e079c3108105125b246c11788d9125923a6344802d000a23a42318dcb0c42245c48c88d111aa24a44a28f0f020a040c6e28dc71eae387c6e648e98d121a0c00288c717ca1f4c186832111423732310c0050002061c0f3817481f3375c02986b70d121a0c0028dd50986114c7b98dcd0c4220744b180f90fa6232c39686e71336234448b894305ee0bec186837507b60b943a5827f0da63d8c6e5825301560aea07ccf731b9a1a2434180f9061a23a24b1c81d1bae374c26181c5039e372c6e281050e6223ae35b86830dce266c4ce88d111aa245c4b88f63093614da474c8e911d503e63448683000a03e417b48f19d9a250a475c4c31b621bb2474cf731b9a001414d83db06ea0bec77b894291cf36c4373462188a6375c0298dd31baa232446387eb0c4207140e78dcb1b8a061c40fc1050e960bac54d462188a623243968f731b9a0f9c1cd887b0f321a243418141005e00142618be5061a0bdc4a1894511a223544cd89190dce1bac40f829b04b615f41f08387070a0a8c14e8dc5006a138426988e711d217fc47888eb0c423e5c4ee89631b8e217c7af844b1abd2a966eb8683000a00045528dcf104e35144cd8dbd11a216a42db891702f5351641384c31e752a966e9864f1b96191c6eb8683098607142318d451c160c341908aa51b99382e5f2881d1b7a1cc43734dbd8d121a0c6d8c99f1aaf23644dc877c9a8b191c341800500021f4c2d485b71196231c0bd872d103a24846a1c6e711ca26925f2c8c90e5a1d32552c6890d060014450c2f7128623444da87828e9b1a0c00183e507be3ba414d8375134a0a5c2c2c8e5127d014e2c78052865736942d88b9e83132f94693405380a606244a78dd51ba637743268dd90fb60cac47785851bb609f42cb8da70c76168c2fa88728b0b37443ed864d10a61afc5528dcf1046110445089e511a2250c2c28dcd04b21d9c35886a50dea1d32552cdd1154a33f61a083431ee12a9635f87db0c9a1efc5888aa5150f214c40a86f1150e1cd45f2c7b71b6d2c4654187b714c523be6ea8ddd1bb21f6c6e9864d10a623ba195cdd5031237746ec87db00a6253c6e9864d0656376c13e85971b4e18ec2d185f510dd2a9635886a4929f18d479e432b80a6214c0c4894f1baa37746ec87db1ba6193435f886d10d63cf4271857d0d62134426f8dc50bfe022c6e7884b104636f43d7874c8117377439a8dd51bb21f6c32681bf070a178c19586a50f5e36dc5f287010116322a3dfc7af0f7e34a2195cdd51bba37643ed8a8115061bf4195494f9baa37746ec87db1ba61934477c4c31bae1cec3548821113a279c46a899d0dcd108621083088ff70b943a541898b1e0622226c93703e3275c4d441b78fc61d6c19988390f2d062602988531ba637542618dd90ff6375c5888ddb0b2e1d543eb87a31386235449b818906820d241a38dd11b9a218c4348137154a138c6e78dc50d62134426f81b71c160d1c6e6813704b20d246e8834103e21a6c185857d071a17fa0f8c341069237441a38dcd04b237542cb86a50ed617fc1c6844d08b607c47968430889b374c6ea8dcb0cf2061c1c0c64f173106de12c869f1f420c2a0c4cdd91622014c6ea8cfd000200146ed875510a6165c3eb87a31396238448f817b030e372c0c4817f03c6270c46a8945126e130c6e987fb1bae0e0434d869d0d8206dc6e8844d10f218d42718dc50e7237d46e7473988c60714126444d9ba2205c405844d1b9e16146e6813706120c2c18d835c889b118c0e28f98836f372c0f1887b02820f9c431886908b606dc12688b3115e22ac6d88dab1aae)) (q (ReplayFast.packedGroup 6 0x374c41e8f6f1b9a0d0c6e884531c4a138c6e284d109be15f404188d111fe3eb47d440f39ba6375426180f31b9e03e46e8815d89c6371426884df1f3e371c0808f511e0a3e4207ccdd309c6371471a83531b9a3de44a188d1125225bc11940f39ba6375426180f31ba2138c6e284d109be15f407c8dc71f2e04de7ad8cf681f304047a88f0302b903ce41e80530d1200146e98dd508a63dcc7128dcd09c6371426884df0afa03cc73b830d05ee250c4688645020204146e38dcb1f2e07cc78585ff070a01d40d140f38afa07140df8dcb0bfe3e5c6e38fab1dc63d7a026c58f009902064eb897c80fb114c6e8404d9bae014c3418dd31baa130c6ec804d11de01f46e7882701023bf443380f31ba20d0c6e64081904e1a2434188e11b9a03cc6ed87d7010103ce01688671ba21cc4373899b11a223fc49a8f511b8e3d5c6fa8dc480fb014c77e88ef10ce374467e8dd71ba623bc4338dd110a6014c34184c301e601f46e640f38e6200b412c81370ece0c8418483751f82371c1628a6d1eae371203ec8ef1bb2219c5188dd0809b013403e40819b623cea03ecefd00a5013602684c31baa374c6ec8dd71bba208402986890d061f6c39d88e6809b37646eb80530d6e00b46e9807d068202046e7882701e6183c3f585ed0bf217ec25a84b9109e03e46e883431b9a1d9c70a87c90fa2013424488bd1b8e081c0f58c1f184e143c61b40f9904e130c3a6899b087223446e6893501f11fae3078dd7104e0d0402986b70d121a0c26187eb104e38e46e684390e9b1a0c79d443986221a24341899f11b226e43c240f39bb2375c6e788270682014c35b802d1ba61d342f285ed0bf217ec25a84b9109e03cc6e883431b9a1d9c70a87d1009a12246e3820703d6307c619850d184d03ce6ec8dcf104e1adc3448683098603cc12c81370ece0c1c39887c9061a10e23a6cdd91bae373c413834100a61adc34486830e9a1fae6e883431b9a096409b8767060e0c2c3e4830d06ea1f4c3bf8a0513691d366e78dd91bae014c6e984c30e9a186c0798259026e1d9c1858375140a3cd23a6cdd91bae373c41380530d6e1a243418dd3098638e46e6831101e6213c3b187c90fa6134e3bf89b511a2250c5b040f39bb2373c6e68311104e1a2434180f308b62324463872d08731f4c373877f0607267c0e7c9c7137103ce6ea8dcb030e193c5d1408180fa0d046eb80530d6e1a0c6e98dd509863dbc6e683431ba20c0c040860f039e207441788b70f9e168433c8ea1096a12e439886e71336267446888d511fe25c42698dc51f56371c02681f3092a207c07941cf8c1e014c1a08f6f1b9a0d0c6e88dd70d6e1a0c6e981cf0bda19e40e28e5d08a61a0c26187310e9a0c3447483e1086a0a6c0f986eb1b8e26947c683fb91ca24220e7c60f08a6375c6e984c309ce073c1fd86651d420e1c398843887f7183c33c85a1140102066ea80531bb201f41a08f6f1b9a0d0c6e8830308a6375c6e984c307f60714040881d0c3620bc3f58ea11cba12d435b868309861cc4373899b133a234446a88ff12e23eac6e3804d03e61254127881f89363f123f5c1f711d610d447f83c30e6223444cd8eea810307141a08f6f1b9a0d0c6e884531bae00b426188c9118e2f94396808087f737540298dd900fa0d047b78dcd068637441818dd70d6e1a0c6e984c31b960fec40e87eb096a134c6e281050e621b9c4cd899d11a2235447f89711f5614dc6e3849b1c011fae417861b103a061c1a08f6f1b9a0d0c6e88dd70d6e1a243418dd30986139c2be87310dce266c4cf88d111b2245c4dc87eb1f461f3a3f5c0050002164c2d081771e1617fc0f18ad887f737546e5818700a60d047b78dcd0686374418184531bae130c46488c70fd615f440f88fb0c3a13845f28dc5061a0cbc1fd481f9b96374c269881f1b8923ee22988c90e5a3dbc6e68dd70d121a0c0028dd30986139c0e78be5061a10e41ba8387070a0be42ff89451f2e23546e3890102063e3a21cc3e108660a6c15f80568607375c6e987311ba6193c6e581c50c8e114c6eb868309860c0c40e861b105e1b9c4cd88d111fe24d42be88eb1cd2134c6e28fab1b8e07cc21a843906ea0afc77848eb9f2e07dc6e3824f01fa3e3a181cdd30c9e372c0e2864708a63dbc6e68dd7005a130c3a688c9118e0206186832f0fd60c0c04084e11b8a0fee47483e105ca0fea474c689000a000c1ba82f9119725241518f9a87f70aec1f043039bae1a0c26184d31b8a1d2c16f843903e6371c1638a6c8103139c0e2857d0e960aa416f8ed307c210e40388387060501f66ec8dd700a61adc6e98dd509862a9403e8dcf0102183c465873107f52386344868306223de446ec94311a23b521fdcdd7104e1adc341802d000a00046e984c30dce266c4688917126a250c7bc8dcd01f237441fd84e7096e12d425c8e131c2a11cc02684911b8e164c0f5817e87f71d9c34186e7133e23644dc899b11a2245c35b8689005a070c7ab8d450efa371c07e87d31dae3c9a07cce391efe134c1528dc4810337646eb8dcf00a6374c6ea84c301f2020430d884f0bde17e42fe84e70e62070c4138683005a1b9c4cd88d1122e250c6a28f7901fa373471c8f57040e092a040cdd71ba61cc46eb88271a561a0c0168dd309861b9c4cd89a311a223844a188fb1ef237343b383531ba2) (q (ReplayFast.packedGroup 6 0x115e6e584571ba1117e6e7845f1b9504466e581111b8d1d0e6eb87431ba504666e581191b89047e6e5811f1ba504566e981151b8d04266e281091b8d11866ee84611b9d04766e2811d1ba50b2e6e882cb1b8d36f66e48e6d1b9905860b08dc8918f231c6ee47978f2e37621f0c3e11b9d0f7e1ef8dce87bb0f746e747078e0e375a386c70d1bad36a66e78e491ba11bce3798dd68dff1bfc6eb47018e02375a598c0bd0a0601ec59840a7814e3712154cdcf05523712158cdcf0562375a155cdd70556373a156cdd7055a3712157cdcf055e3712159cdc50566375a093c1271bad0ae636f839b05710c7e6e6831f1b9d0c966e683251b910ca66e68dc906523762191cdcf1bb20c8c6e6431d9bb20c746e6431b9b920c6c6e6433785de1db41cd8336867b0bbc0a0839b0eda0cf23c8c7911bb10f0e1e18dce87af0f5c6e743cd879a373a19fc39b02821db419f43c18782373a199cdd91b9e0ccc6e443d587aa373a197cdcf065e37221e5c3cb1b9d0bfe17f8dcc82b305646e44301860237320aac1551b9107de6e881f71b9535167c98dd088bb372c22e8dce8387372c6e481c31b8933f66e58f3f1b8908d611a8dca8393373c6e281c91b9533de6e78f871b9119d66ee8dcb0cea374a338cdcb1ba619c46ea41139b96371c0898dd299e7373c6ee8dd31c2e372a400c5a50eda1e644004c339bb6373c6f98dcc986337fc6ec4c278eda16946f545678ace374a3adcdd90eb6376a60fceff1bb51f9e6ec87e71bb516762ce8dd48713373c1c48dcc8633373c18c8dcc86a7376c6e883531b990e0e6e78dcd07063742605cea31b9112862508dc88e0b1c146eb444b8896375a384c7091bad15962b28dd28217371c6e2810b1ba5158e2b18dd28de31bc46eb46f78dee375a29ec53d1ba514ee29d8dd28a7f14fc6e945398a72374a2a9c5531ba515562aa8dd289c313846e244df89be375a268c4d11bad135e6e984d71bad1be637c8dd689cb37142728dd689b7375c26d8dd2899f374c2678dd6815f02bc6e245518aa2374a273c07b0dbe140c27340a5814a371226acdd709aa371226ecdd71b8a13746e94be99c4e375a26ccdd309b237122a7c54f1ba515362a68dd2857b01ec36f839b057921de43d879907ce21da359c6b31bb12f9674f8dc897a337546e98e1d1bad0c263b0801d00360dd41bc83090646373a5e0c6b9176b21746f64bb3904e3af25d8c0170d7a125a5b0c12f03ce06040ba4b1184c20b3a583c12f03020c824b1c72d0cde258c2af84e91bc12b7635c885d0e492b661a8834b051903c60788dc6869b0d341aa828c954b04c418a8a87124e0542543c1310eae0c5417b459d8b3a376a472c8e512292a161868315060d29b61618b2e940b01b414c4a019baa258e396872f0ad219bc6ee49279332242a2ecc5d91ba923ee0368292871f37341c78dd091df04bc0a5817b11d73d0c48548e9803a006c1a08347060f0c1c6e648e7808e04bc0c088e183ca05da46cc6b91e3d23561a68dcc91a33dac6ed43e587ca373a464c1830b7922961a0825891171cbc37347c98f92376a435c5130a0e35aa3e3c7c71bb520f639788250dd11fee2a187fa8f9b1f346ed481f861237323f5c6b90d1d1f460c585bc8847108c6e8470f8d721cc473e43e387c6373a385cddb10d63742358c04700290ad601e86b108fd078603682c71d85049e6e782b51b89048e09382830245075e0f085e903ad112e38786930e15112600d8025016109b6224826d089503ae07580e500551f3e34c869f0f8d1f2e3e5869b0f9d1d9e2d187b909291d3627c849488b7164c2cb84e30931041e0f181c3049a092c22d81071b7a374212cc343069237346ed82591cb513d63b0879687ff0ffc27a8bc907e62ed227ac3f507ee2ec21ffcbd117820ffc5d944cd899a13d4260470386a60c1237ac6a509062a3a13fc27f050a0ae2367c2590276065c18446bf8da6150c3a544219b9a108418344398bae10e2322cc3102d234a22f1c5e31b82222c6db45e3913222146dd458f97d622145f444e38d7e376a269c1e301ee371c2698acf018a2be2269c0c1017e331a229c5d10873150433b440f93be249a05cc0b91b890c860238f5c846701ac14b41c585c211aa0aec40f1ba104de70d8dc680a704ec09e85fe800b001c0028757062a37a2026c053009903e612c87610d49020e1bd88d112860be2029c58f00a6020c77e40f38196022e48088d5126e0a4a041cdd900a61adc34486831ba637540418ddd0fb6022c6e7882309c61ac46e280f31c26373418884d281e71bdc37a86f10e6a0a7c647408b9bb2020c6e980530d6e03cc1a08f6f1b9a138c35884d109be15f41a18dc51ba203e44a7886d10d6022a07ccdd9010603cc2be80530d6e1b3c2d0870281e737546ec80831bba1f6c6e9864d00a61adc07986b101f2253c3df8a8716221a9207ccdd51ba6014c6ec80831bba19340798dd112c6138c6e286b10fb61adc45285a10b3e3cf456e85e314c636a43b186a481e71adc6e984e31b8a2c1c4a7886d10d61ac426884df0afa022e04585fe8107014c35b802d1ba63754041886710ca21846e880f31b9e03e41a0834319e6373207cc4c302b903ce26884df0afa04da041c0530d6e00b407983410106373c07c8dd10686373474d86b11c261b6460540f989c638d2041c0f30682) (ReplayFast.packedGroup 6 0x376201fc03f1b9100ee01d8dc4859f0f9c167474f90f6140c3a742d5817a0f9c16a42d1817a0b42169c3e7017a0b4a0e3cdc9038e372a0dccdcb037237120dec1bd1b9106fe6e481bf1b9d07466e481d11b8906ee6e781bb1b950f161e28dce839b373c0e68dca8397372c0e58dc483ab373c0ea8dc483a737240e98dce8383373c0e08dc482b7056c6e4409f813e3712453c8a71bb922a645d8ddc909722a46ee482f9b9e20bc6ee482d9bba20b46eb484590f61db41cd884a9067373c4198dd8905737744158dd8906337644188dd69083375c4208dd887930f246e748399b9e377441c8dd89087373c4228dd687b30f646e748359b9e375c4218dd887b7373c41a8dd6878f0f1c6e740bb8176371205bc0b71b8902c60588dc4816b02d46e242039bae38a46e2413d827a37320abc1571b9104ee09d8dcc826b04d46e44139827237220fec3db1b9d076610480bd07ce080a0a0c209017a0f9c0fe407b828201ec10481d883af050403d839b0412075a3f2cdd90fca376a2a0c5411ba517462e88dd48ab315646e944b1896237522abc5571ba5383e6eb8dd91c1e376a3b2c7651bb51d8e3b18dda8ed31da46e6476b8ed637323b0cdd90ec2373237ec6fd1bad1d2643d86df0e911d1e43d86df0a061d1a3a8c87b0a061b7c3a845438a86374a2a3c5471ba51abe6ec86af1bad1bee37d8dd68d571aac6eb47c38f86376a059c0b31b8937be6e48f891b9d02a60548dc4895737bc6e240ad815a371201ccdc90072371201ec03d1b8901be6e3806f1b890e5e2558dd485af0f9c05e82d685df0bbc1cd839687270bbc1cd83e7072501e603d80bd00f10b366e882cd1b8d38467378dcc827f0bbc0a0813e895f12bc6e944ad9baa12b46e94de79b8e379c6e944a98952374a3a5c6df0a061d2a15dc07b0dbe0aea423c87b0dbe1db4423484990f60e6c3b686df10911b6e36d8dd68db31b646eb4e099b9e388c6eb446b90f60e6c104846a8827104c6e843d187a2373a1dec3bd1b9d11a643d820907ce11a245fc8bf1bb923064608ddc879f0f3c6e7441b8836374211bc2371b9508fe11f8dca882b10546e8444f9b9e113c6e848b1916237721dfc3bf1b9d119643d820907ce0e6c232446790f60f9c1cd820908cd0f4e1e98dce848b09146e544519b9e372c2288dd0848f091c6e54417882e3742461c8c31bb922e645c8ddc883310646e8424d849a372a128c2511b95093e1278dca84a7094c6e5424b8496372a2b4c5691ba5157e2af8dd28ac315846e948cd919a377241fcddd107e373a41dcdd710763772456c8ad1bb919ce6ee86731ba922d645a8ddc88c737746e584631b9d1cf66ee873d1bad1f8e6ee8ddb0fc6376241bcddd1bae20dc6ec47f39bba37543f98dd88ff337743fc8dd490cf37446ee88671bb51fb66ee87ed1ba9381e6ee8e4d1ba101f66ee807d1b9d38067038ddc9bff374c6eb8dc51c22377239fcddd0e7e374a337cddd1baa19bc6e944318862374207dc0fb1b8d19966ee86651b9516862d08dda90cb37744328dda90db37444368dda83f737440fd8dc690d337444348ddc8cc7372c3318dd283eb372c0fa8dc68b37166c6ea46619bba19846ea465f9baa197c6e9485190f61db41cd86df10a1213643d86df073621322c8c5a502821db42c8484f8dbe0e6c3b6884e848309046e542438486372a06fc0df1b8d036606c8dc6847708ec6e54121817a01ec10481208253082428180bd025104ae03d8503041204aa091c20900f6140c05e8122824b02f4281807b024937ce05e807b0a0638ea2a4c5491ba5045e6e581171b8904366e5810d1b8d15162a28dd2815702ac6e2455d8aba374a069c0d31b8d02860508dc48ab7156c6e9411b9b96374c08d8dc49bbf371c6ef8dd28147028c6e240d781ae371a087cdd3021e371a21ac4351ba110ee21d8dd083bb01ec1cd820903b90e561cd83e707290e661f382ef07310e4617783e707360e420efc14100f60e6c0ef41db8736050410481da8dbb1b7c36e40ef81de371a280c0bd0a061402076c0ed1b8d03860708dc681bb03746e340e781ce371a071c0e31b8d13ce2798dd289f3374c27c8dc689ef13dc6e944ff89fe371a27dcdd309f6371a07ac0f51b8d0c2e1858dcc860b0c146e64437886e374207bc0f71b8d37866e98de11b8917562ea8dd48f1b1e346ec457b8af637623c5c78b1bb11e3e3c78dd88b0337642c08dd48b1316246ec458d9b9216346ec415f82be37223cac7951bb115d62ba8dd48aff15fc6ea458b8b1637222bec57d1b9115e66e485791ba9161e6e48dd90b0e37522bbcdd90aee37523c9c7931bb1160e6ec85831ba91f2e3e58dda8f8b1f146ed47b38f66376a3dbc7b71bb50d6e3cc82ef07ce0d6a216c42d1ba1235646a8dda86bf0f9c3cc82ef06bd0bf617e8dcc8817102c6e8434b9ba20d2c6e6434f9bb60d3c6e8441f883e37421a8cdd106a237321aacddb06aa37321abcddb06ae3742214c4291ba1107620e8dd0885710ac6e8441188223742462c8c51bb937ae7048ddc9bd3372c6e38dd11cae37120f9cdd11b9607cc6e344fd89fa371a025c04b1b8d0d761f3879906b90d661f382ef06b10cd6177839b02820cd219dc1410eda0bbc19d433985de0e6c3b6814106710ade03d839b056d11666ee84591ba11d166ee87451ba51d066ee87411bad))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c441849f0cb625ac4e9898c81b3061c0768c6b042e2fbc1118bb704562ad406c805d15b214fc054855518ce048463682dd0e3230fa56cc0ed18d6085c5f78223176e06441158ab501b22b64633864103fd376e6368c6518e21b842254ad981da31ac10b8bef04462edc0c8822b156a036427484ad0abe030c0ff863d092103b656c8ddb18d203b46ee85490ab2318c2d784910cde174c0c084e318de1f542c34ddd9bba03b402e8ad902520bac16e8c6d187e3a6c31b860d0cf206045f24e9b97de082c0628bb718ce184c3198a018cfa28026eec0ed1bb631a406c8dd782d62fba076cad9156a087c1098bb717de184c31b8dd7020619e40764dd795b22ad410f8bb704262fbc0c88ddb18d2007c00b8dd7016a03fc7224dd78c6e153429d8c6318ce07fc09b4ad995b2375c7224dc78b8e31a2076c0ed18ce14446e34ad9847a2fbc56c8ddb8d92171a6ebcab51bae3a6c6ed4dd78ce21b2672286c9168a061c6ee8c6f1bae19d445e8c6d1d362fbc0b58c69091a1224633850f18c53a6e00f8017047208f455a8101016137762dc85b118c612246344dd78d9239145a281871bae090c11c8ab51bb72fbc0b580c11bb331a42468c669baf2d140c18021002e05841b887910eda09f436a86d118c631b42d78c69091a1ed4633871518e51b2663586c918d237562d58b448d9331ac2448c630abb16d45a2455b85ba0b42061c6c109c613b436480c3156a1574635855b18e2212c405887110de190c31d8bef18d2031461f81730856314a364c4ed0d82138c63988550e421d141688c3e8ab7181440e84f10d821b2434c869101862ad42aa82eb0ab61c343a48dd518c5030e06180c1187e2fbc16f82d5085d37564568c6f0b661b1c32a898d13a625ac24f805b1689374e175812a9ba322cc45e8c730f3a31ba6e6ce45092d372e1eb8bb69b931d6c3e34dc78ba2318a6e2cbef0c66082c5db86130cf2171c588cad917dd28063198b4517de082c5db86130cf2084c55a87311622318c28d8c650152048c06e80e3094630fc38b8c7310f62802588cb4517de172c56cc16b18d128063968ef90e0e229c455883718de31ac3eb852512c737f4631487b8d32171c24b47fb90122592184cdd9061237321a6cddb069a37321f3c3e716211f3e6ee8dd51ba6258c6e247039ba22b646e646df9402374a367c6cf1b99041e6e58ddd1b92041c6e2442188423742266cddb1ba21c0c6e6439b8f9e376a104cdd3099a371a0e2c87b04120e6c0e242b59b8a0ad46eb427f8dbe0e6c13f47678dbe1fea075c0eb1b8d1d366e9874d1b8d13d66ec84f51b99114e43d8452889311246e246bf8dbe1afa37ac6f51b8916962d28766887321ec21c4e7f9e7237220c4c1891bb503e66e680f91bb1384e6e68e131bb5373e7858dc891a337644688ddc8e73372c6ee8dc90e72373a43fcdcf10fe372273ecdc91b9a376c7ac8dd09c7337346e88ddb1c72372273bcdc91bb637347ad8dce9cdf373c6e48dd11eea376a736cdc91b9a376c7b78dce81b737246e78dcd1bb2036c6e84e699bb6371c7d38dd09c7b371c6e48e3d1b89396e7ce8dda9c4b372478d8dca929f37446eb8dcf1c4a376a281c87b0b4a140c4a7405380a6373272cc5a510f6140c79e4e579b96373c6e88dc51eca37223dfc7bf1bb51bbe6ed8dd10dde37320dbcdcf1bb2376c6e481b71bb9152e6e48f211b9501366e485a50a06013205ec209017a152a547ca8f1b8939567528dc49c9b37246e68e9b1bb5392673f8dda9c873c1c6e2440d9bba373c6eb840d1b9538ee7538dc49c6b3abc6e44e159b9238546e64e299d8a3712713cdd31b9639546e24e239b9637246e28f131b8d128e6ea84a31bb538767748dce9c373bac6e74e179ba23ae46e74df79b9637246e88dcd1c86373a439cdcf1b923ad46e847ff9b9e1ffc6e446818b4a082443d85030d0108e611c8dca847b08f46e5467d90f6140c104867c8cef169443d85030ced19ee43d82090b4a19ea33fc2090b4a21ec281867e8f3321ec3cc83e710e5080610483e7040119e62d282090a0619e2103c3e7017a081a0ffc209017a07fa102c20907ce02f4102466d9bba19b46e5466b9baa19ac6e546699baa19a46ee46679baa199c6e942498492372a459c8b31bb922ae4558ddc90e321ec1f3879910e121e61f3879910f121d643d83e710e921be43d879910dd109e2138dd083f337440fc8dc683df372c0f78dc690c737744318dd090c3376c4308ddc900b375c6e88e591b9d01c60388dc480ef01dc6e3407580ea371a039c0731b890e366e8838d1b990e166e883851b9d0e1e6e883871b9d10be2178dd0884b10946e840e581ca371a074c0e91b8d035606a8dc68f7b1ef46ed47b58f6a376a2e6c5cd1ba9172e2e58dd48b471e642d285a28b3316646ea459f8b3e376a219c4331ba11db62d2876d10f620123fec87b0f321db43fe480390f61e642d28802915f22bc6ee48b7916e377245ec8bd1bb91ee63dc8dda8f771eec6ed427d8b4a1db43cc887b04f91ec63d88dda8f5f1ebc6ed45d38ba637522ebc5d71ba917262e48dd4917737346e48df71bb11d763ae8dd88ebf1d7c6ec47898f1237623f8cdd50fe2376a3f7cddb0fde3772196cdcf065a37623facdd90fea37723f4cddb0fd237623fbcdd90fee3752198cdd90662373a193cdcd064e) (ReplayFast.packedGroup 6 0x15442aa453f80c22d1405e8c6f095a146e03085b70b7231ac2a08c62817b016403080bd02fa31ac29d88b71bb505f65a285b50b56146c63140bd817a01843378c6b168a0164636805b02fa127629f8ab5045612742aac65d0bb6196a24ec6c50aa105f663686c500c219bc6358c651bb6180c453855518e501660308eb10a7a150c2a38ab518ca318c63580590c0605f42ae88ad18e6189c5a2822b0b6a127432c455d82fa01842a38eb10aba18fc6358ab5168a08ac12885cb18a618443da816f18d1184643b81f3085e3a4a2e5c42d10ee1eda2aec0610a86318c2a38c6b02fa15747588ab518e621645a2822b04a207cc2e48c6902de314c2148e928243048432a452998de31ac396806118e6220c39f88c70d52207437445258faa1d5477d873e82fb01842a18c6318de1b1c2a38c6b0b6614f463286031d622ad402c85250c7214a42ce817d0aab189c32a8551931a274c4b5849e82fb1ae4030873f0b26150c63186c70a8e31ac2d9853d18ca180c7588ab500b21cb42748a3f18e61c8c42589ab18e2271c371891b132a1a3c3cd849f09f225ac02389d3131a1974115821b02f914a6441888d18e631c4405886f0b391496030854718d6150c6318c6f0b661762287c26106b1058e4eb892a81bb037406b802a81871d7c292408d802e007c058407f83e603c2030c0c3168a01840468ab500fe058c63485290aa101fe03f8b4500c2030c0468ab519fa15542768c66811b0234632850b0aaa319a046c16318d214a40468c6682c716bc0b240c3968a018402e8583018631ac31586728187058c5a280c318ca1f7c28c861118c5030e2e58ab500c2030c28745cb8a42145463280c318cd058e2e38c6b0a52319c5a280610a0e14546328551156901fe03f8c650eba2d14030850f00fe31943ae8c67156a0236288816480ff1d746338b4500c228fc28585070a0a2ad46358c63048608f45db8bef00fe02343ef86310b96060c0b1816702d215f400a8c530b46235c3e289c718e624e439082928fbf2d140308c670a0e31ac2858ab5047a2c423aec5290eba18446328c69168a0184631851d0a322ad4635823d1bad1d762948c69168a018402e80c318d611c463185af0ce6160c315c5d318de1f5425146238c7e1402308cdfd0aab31942948c690aaa31b46ed851f18d618cc3088677168a22dc2d88c6e8aab14a463485550c66188a2aac52918d21554311cdd518d515563068c690cee22f463785b1168914a62aa8ab50a52319428e862a8a53059431186390aaa2ad4293852918d631b472c86c9917a31bc2dc8b448c57120463145558aaa188e2408c630b8e31ac28c8c6501862d122aac48118c618e42aa8b450b7231bc3068677117a22dc4578c6d1bb631cc25a85010c4518a60ac802a8c47038c38b8c3e8aab15746354551968a1544287c47118ce0174631850f0a1a31b463582eb092a1af43a788bd0ce616e46374551968a044c2a8805d092a1b042ad8e928187030c55a852702c914963ae85fe818714fc32380c30c721904588451b890231a2105c6170b221e32061c0c302cb11c463140c3898631ac07e806100ba16d4286852518ce030c67e80e101c6093461f81a5013223cc4ea806b134e24d425186b9058a1c8c14b885301db0dd421b40c398d6143463380a3896a1402030c623156a03b40318c63014631ac10b85190a1a2fbc6328c6701c2190403040a38c462ad4076806318c6028c63681650a36143c633863300c1028e02e8623156a03b40318c630146319c0c3855518ce030c24a40a38c462ad4076806318c609d414186330c5218340c3867d0b8e174c45988a918d231bc6398c711ba218ac1b386c7100e1f7c4e789df13ba217c16a8e9280c3188c55a812301da018402e8a3d0152028c5db802b0416050c5f7462380ba28f410f822b020604145db8c6b00de061c2e88c630a3a3194056802b0302055a076c0ed0c4631ac10b822317de2edc0708c670a0e144c6328c6d1ba602a2311c0ed0a360bac095862318ca18a4633850518c6061c2e8462981c23712311c0a9030e2edc2e8820b18c62fbc0708c670aab04dc6e3451b98da059430781870ba2318c2878c670c660384500416598da31946ed85090a3618446338c630c661552076c05d024604a417582dd18da30fc0768c6b1d3618dc0b28c651bb6146c3088c630aab19e42e841658c6e048c51e80a5014600ac0a1c19903fd03b6111851f176e02a463240d98c82093205ec5d518c5017602e8c6301b203b4635848518ce141c2388c6480bb03640768c6b008a28fc2da85270a3214342928ab518ca319c636805d05d603746f980bd01522edc12681e3091a31a40b2806d0192240c4e388d7002a050c5f240d98d9203642568c62846b234c00a41218fbe26344e989d081b3016c24d85550d9203640768c6b0c4608d463785d90d8e048431e859d093e31cc4b589d3131a196c4468c71101621ba311c6250c46376211ace450936155436480d901da31ac314865b0cae1814303860318e22edc6328191046a17243c68c6902de314c1b68ddd18da159c443864118e6081c2164ddd8da214f43fe8ad989c61242314c05b0d9212764c689d312d612722aac6c901b203b46358bef04a218a4089816b02d207ac6348c53091a12246338c63018a016c61f842b18e604842e48c6e8243)) (q (ReplayFast.packedGroup 6 0x1d8c76d46019f8e0bda2edc3750869175e25e85008af338043824555897a13fc03a85fe8a8701bc01543b1876237f229cc2eb0e9d0ec629483671d76120c240864d0a863b6c3e686d50a720ec43b686190b1a1e445e58ce1028a2da21d8c6d50c7e193424185390eda1e343c787911a561a9467084bb102a1cd443a8d2709961d3c62d82e907620f742bd83850bfd14e632682810e6a14e22a1cebb0c9a14a43ad87db1a521efc36a876d1a5a0a041b98d07111214e63a78d268a5318cc75d82170ba114960e480b68a3707cc12444cb85ca1d3a259c1270e190fce17582df01e10d9e75d848309021a8c76d87cd0c7e0d9c1f98a63042e175a1f9c64d0ba90d9e12b86970d42219c45788ad114e0b145318a65148e1cc429582cf0e0e0b8c50141658d5e1c120adc48102ca056c2a0854309f213dc68e8d1f110e226c4478d251a0a348c405887508320d9a0adc1650902056c3268d1d0c66085e306867682b7056c0b2848109060fcc10b849f8baa1f321f9c5d50f95085e3b1863f10e905962418481042e1f343e58d211bfa059445983f31a3905961f98d1d115611c40b243f38b6e2d9a10bc481042e18fc43388af114e22c44568d1d1a46341468f83f30a7213e468782c90dc2326c22582d905a50fce28f852b1a1e2b6c25a850101c6038464d83f31819085e3f787e30fda120c2408edb1a4a1a7c34a8763183e1d9475d815b042e18cc46088b7117a34140b283ef07ee12d43078d01181a06742ff42179a4a34743278217093e22fc68283f507ee326c60682df05a603ba24fcd231e1a118c188882719be1c1c111c25d066d085e45c88b51a0a347c1f783f70a3e34046068d0f0c82067425a861b0bfd059668f8d230d2a1a7c24f8d0e82b7088c240815b02ca0eec39a82171a3e0b7c1b3c2c719350596240822306ce056c24181650a36347432586490c9a219c70386ef1db61d8c25985010be2190471784350996347c398851f0a56343c56d806305ba04945f444cb90ce349445a82df1a461d2c403885f13c2276c4ec82ef105112ce32688671a4a1924325815b096612d468785210a3e2b6c68f8063116a0bac6f98d230e96201c265885f12da277c4ee451b82ca18cc28085e5097612d433b8d0f10ce22dc45e8edb1a46347c34a849f8dc21c121b3c49f0c9e347431986790bca1402111c48104460d9c24fc15b07761cd410b8d1f05d20bac5b38d0504522b6a111c48102b6120c24282231bf90eee3f688670f95088e1dd81f3044601d406b806f15b6127c433864d0e6a085c68e8d1f0a060b94687808918b1127e3778edb1c5e10ec3b182ef08a10eee0b281f3057e0b2c071821710ce1f8c70386ef086a1d5c099837505f625144a489d7135e246449d8299001201ac0bd8183038609221b3c18716cd088e0f980f10222085c4338e071c5d085e39a874f1a3d05963e687cb1a421d6c3ed886682b71b5436987cb1a3e1cd44334121858a0df414c40619db61f1c02ec36d0daa1db202dc6d910e9016605e81211156229c6358c6f00b216dc5a2405980c202f4090884b1156016402d84ad0abd016e05e8121114e31bc5a2884b18da1b0c02e898d13a625ac030805b02c901765a2805d00b2319c05e8121115631ac312880b00c228f42aa86550456085c11186010c062ad45f78bb718ca064432180a900f6056c2bc8157005612e42ff4121968a01841b3866f18d60164633862518e2181432a898d13a625ac0908c6f12c61b1c02dc05b093d0d9e0908c6f00c22d142dc85b718c631ac2a685571bb5048605e88ad1bb6059402c80bd115e126c6358b4500ba16d42e48492817b016428d8b4500ba125435b86110bb602f4635851b18c62d142da805918ce31cc3168061147e17246378f15118e1b1c1b3873f103a189c29486a9133626844ea89af13222554292868f02421dc43038c4d0776372a313c0bd0c22176c635851b18c62d142da85c9118e185c63783670d8e018441c878b0b0e1e4c3f08c4d13a2051418789d3176e1b3c4c681db0aa918465a2805d0a36016424945db98e602f4635888318de146c6318b450b6a17222e5ccf704a5169608980f68aa31614149453f93aa2644347451b80c23aea24ec56b0b2105f60cb8394817b01646338c7300c202f42ab871518d902f603080bd0cde31cc02c8c6718c61c543648c6c817b31cc03080bd18da155c24e88550b8e05f224ec061017a31b42ab8c6318e6016442a817d0c622d1402e85b918de15ac2d2417d80b22b6205ecc7300b21c546334059817a0164636806102fa127463586710a76152431985c70ba6376c55a8c69168a31bc109888117de31cc4058875085a146a24ec0bd00b231b444a888f110e31bc6388c730f1a127429f836d0ffa1eda29fc17d017a0164636889518de2d142e48c690a3705bc629449d82fa02f402c8c6d112a31bc5a2805d0b921754365849682fb12740be8c6a893b127463780bd00b2018429d86330a82183433d8ddb18c6146c2b58c690b5e2d1205bc0b7003202ea28dc78d0416309c3568ef90eda211c4288371102233dc0fe449d8a362d1205ec05918da01845a280bd18de146c3378c6b0a7e318c02d849d168a02f4637851b00c219bc29f8c6300b23c5431f8c6b0ad2154410b822317de2edc070855d832207fa2a8c05b00c219bc6358c6d0d86) (q (ReplayFast.packedGroup 6 0x7cc327818703a602cc41f81050f8622f43828731098e2bba3e1c0b30f7f041454d479b808e1e3e163806d0a8a1e2e73580d08ee319040f186a3090a00ac09a807d0daa13a421180ef008e07fc67b8771116a22f416f83e10e96049c2e5806302491dc615f86950d3e01b4068890113ae24dc149829b01720a8c38443b381063aec24084830d8e1f2c3f7875d090a380c03e86950d3e39b40ad84e9093610d471783b30ee2074c67b83c91e1a18cc33c43b380fa10d471782bf0daa1cb445a82df0e961c340938659056201ac49b893913ae271c4d4890111ae1c9c34584a7051a0b347d583b28ee30dd43b88e01078e1cc405c82a3098e31e23b8c2bf0d4600ac3e587d30d2a1a7c78687050c661cc43b884fd01c6373c059866d098e041457747718c8e13a4023806d053224dc4eb890112fa03440b985ba8ebb020c03e8ebb0dc71b2425e806709d214042f886330c8210d471780470a8a0afc03c89371bde275c48080d101960794365c0fd049d1b2607380e91c5d1b1e3b1870b1db51b166f780b28d871144129454586ea3a121d9c1330d61057e1a18e6c8107120c2428481010636cc60f88bb0942393476d87cd060e205c36a83711bfa1db443383b302be38522a0c0391c7a175c70a4083810637f21c5c2e90e9d020e0ad83430106120c24084e907161f343e5869f0d2a1a8c3a9875b0f86208c75d84458fb6214c3268735113a27944f489d5138e269c4dc8e490efd0e2e1c5815b068604cc041848309021f4c36184451db610d43a9875b06ea0c4441182f9129a257c4df8780888b1b0c3e9838b02b60d0c0998083090a13a424d88530c7e1c2c22285410c9a1cd41bd8545114622741d583ad0d8e26bc4a482f90d121c8c4d889a91312275c4bb89370a6a1b1414846c7935a25d449d87290a6a1b1614b82bf058e03f403380f08a8b27944f589d5135e269c4ba87290a6a0afc16380fd086203c40d082ee8a8315042a282508d871b5404183730c931db4702438b82b60d0c041848309020e2c20d87cb06e611621c5c64101060e2c10b85408717056c1a180830c8211140f984811d76193428085f90bca38144118845071511163288445030e2dec2eec67f0a8111663e58edb0daa1db43ad408382b6120404183430775020e24084830c5a0c443ab860302b612142ee87d30fde04cc1a188671db61a7c34a86a30c921b0c36284350106381c46084591d760d9c16646c5857e04cc18884e903c603bc02386c51d0639c2362c3110eae020a361c86702661fbc3e983110eae09ac219845901071e0c04189b488b322e436a86a91d76129c22c46498d461a5434f81330daa1f4c188875709061214274849b06ea0be44a28949129a275c4d7895f135225f449d89bf0f061e0434186a9103a3aec25386c304d611647178649030e3b7a22cc8bf1182381c22c8707030e193c146825d16b91b0e34a869f057e1964383865d8e5a1c9a32cc2bf06ea0a6c14846499a8a0bba2eec48102b61f2c1a188668b2b0c4412a833714c10ec670383678c9e061c0d9c1e5166d056e2418481076218b432487d3036622bc45e88b71db61a7c34a8753183e04cc0ad831105ee25344af89bf0f061aa432e415b8902120c32483b1036622bc76d8c1f0c8e1fb43e9862d093619640ad8481090619241d881b3115e3b6c60f88c10c060d9c2428e030056165403a80e901ce38bc162839906fa32622cac36702b61214701802b036618cc2eb8eba82b7120424183b10c0618b432487ed036622bc76d8695183e1d4c34f88b7118222f432387d31d76056c24d85dd0b2a1966543894513ae25f40c185c48b2b18cc2ca864b0e0a162c39886791a663424698826d100e259c42f896913c5192e31984b50c1e373a2eec64b026617741868659026a061c67b839907bd17762ee82f68c970c5454385dd929225344d7895f127626fc3c186a90e0e0df470441b3876219243f684810906180c1b38ebb090a06cc60f8edb10ce22b42ee818316d22dac28f847116c918a6015830b00ea0e522eec4a11c0639b4726802b076706841ca41b3876219243f787ed0fa61204241862d02b61d5c09981b306220bdc4a6895f137e177419c833704ba18a45a18781076631fc58d46298b561e0462d8c7f07662f2a2eecb590b5633820d9c481090a120c1d8862d02661d5c32487ed06ce3aec0ad81b305ee25144eb891912021774314864f03162da2314c1330eae0bdc4a58989122625144eb890109d2118c0c18b6902a6053c23881a50002000c0198b65049a094c67e85211c9517762748e0300be118c39c85cb03c603f4070804702ea03242d580670c5233820d9c4a7076219243f68481090618b475d815b061a0c54701859500be118c67b87390b96058432080e108e20664103864b0b56341c5e58d1104da18244b0896513be263c4ee892503661774433885f1a59192e23185cb19ee2da45b18b651636192c136851f12ca2dac4c78df3124a06d202fc64f00bd1926240848307623aec0ad87cd0f961a7c34a86491bf9196e46e82f68c93192432d8d29115622cc69787310cbb11c4382465b8b622da445588b30cb311c45b587310e09195630685908c9316ac2d48b6c8c5b1d6c3f187cc8c570c5454380330c4f252c0a786259312244a308c70107c9181e46d80148c0b1404073460390c2) (ReplayFast.packedGroup 6 0x193c1a0848509d20d3c1d9831105ee25144eb891912e20c8427f806f02aa1ac41118b5d125b162c33c41558622193c0e886790b2a2d740aa802a8d6302e405884c301fa14ba1d9c4a71bfa020c1a78357093627442be81330eae00f40c3864f094a0d04238858b00ba01f41d98103008e079419086b112590ece03e88671bde13f427f806f0cf20ecc31480b9105e1d9c786405d8c9e1f6c02e868117411ac66f7813313b224644eb894505ee0bec186837503fa1ac44edc2a9051927660c3864f064205d427f820f0cf22dea4e8c133030e193c1a08a87062a25144a589d7131224644be891306421714727814f09fe1f6c0d580010c4201f40ba820f11162dea4e7ce03007a26e60d48962932318642c8498f85560ac4146498d90861c324b6c30d062a0c447018cf702c125ae1be87ae92d31aa43ab8377104e237417a496799ee07244b1c03315491b8612682490c8e03f429a86e10a5d2556319888a924b183c33c491580d6048245cc2c500d63bd2302ce030c0a00aa453c06b1ccd222e30686789113118c2e5488784a2193c0c3885f966e2dec10c8a9a909718fc7098829902a21d2229c60d08a518a601c86288fc3208444547c385921cd442c87288f3700e470a47718536130c05c41b3836629223b2c1eb008e04cc1be806d05860bec0688e5f12891d4e19782af04bd1ac619782af03f9195607e810304950ab6156864985660a32314cdef024e02e2301c7350ca614d224fc1f304a1116603486b0888b27544a18e1e884306940a5408388f2020a1e0c315183e2a1212cc757062a1e0a0adc7ed07760f043e640838906120412c875b0c5a1acc76d87cd0c7e020c6d98e130976205443a87910b12014c2104083810637f412c848309021d6c3e68edb0c7e3aec316864d0306056c24284450b12114c5118b99005605cc24f8b36888b3aec6fe864d030615ec3c88589027e114c0cf8b5d05e22dca12ccdfd02b6120c24082590fa61f6c3e687cb10ce0f061a18c1e84b337f40418183094a129c75d8483090a120424d8259061a0c5418b8db3183e2a1476d87cd060a04f431f8375102e0e0c43a82c5116222bc45387ef08ee164470985e50c321b7428083e505360ac41558291051a24dc13589d701de25f476f824c84b312946fe8ebb0106120c24082590ea61d5c3e68db307820dc43f78307027a1e6a1e0c481090609643a98edb0c7e1d5c6d987cd094a37f475d8083090a1db443388b1115e0f0424f802b027604f410382010b22038430c82528783120424182590ea63b6c3e684a51bfa1db445788b110ce180c04187571b6618fc75d812f090a126c23b8e13097614041e0802b00a618643b8824d00661f0a1e0c06f01ae00cc3e1825084b337f404184a51d7604bc0ad8483090a120424d87e1088a0d0c12c8db3183e0c2c0158edb0f9a205c25e863f06e21db424f8501116218a403780dd078200cc3e18248888b1f846fe80830306129475d812f0906121424084e9093611143e58edb0dde1a8c3b2802b097a11643f7820b0b22178430c860d0a021924364864f1c0d19262e28b5d12f625f419c833b13aa275c03e825d128626dc6d4878288b312042418edb0eca1f2c041865508b1111643384450c92208c40e8821029e053401981a517d2049c05d853908951f866fe80830306129475d812f090612043f08edb0f9a20a40a7814d006606943b888670ade1e6a3b8c48109063b6c31f87cd004a020c6fe8183094a3aec0ad8343027604f43cd8603115e164423885e50166140407087710c9e3c72414c48109063b6c4298dfd1d7613a448589150c9227544af89a7137e1e0c3418dec8fc3307c3b287df827e17a42c8477189fa13fc67e87710bfd1f0e0c5864f029e1714040c08112191ebe03682c305311e6e3b6865585020dc432687350e9e195467a477189c202ca324c91512be26fc48589d5134e219c72487db0f0518464af89b2873300040a741b3902e0e62041c15b010639b41a181b28c0b1904073819b03b1127e32084bd0c0906ce75d815b090612040d98edb0f9a18fc43386d5093e1924326873505021d3c10b8610893f120424181b3093d1d764ce89d712e106ce0d988670f5e18fc3ad8ebb02b612046fe87db0c9a162c33b8ba102de369a371c4fd0aaa0ece6e783b28d8f37bc09387090a7202da0d9c4810f9606cc2ea464b88a2186e0f9824c876739a42ff8385037e068a0d9c4810f961a8c2418ebb0106121470181b308b2193414083730b160ecc24087cb0daa3aec0ad84e902ae186c31986411cb6093421a81e50f35186e24084530e6a1d3c308cda502de2e7a0d9cebb1c061a8c041848500fa06cc1d9c6e3005506ce1d984b50986020c03e84810f961b543ad875309061b1c75d8e6d09d2126c096864b0c3610d471783750366184441f8e01078e139c39884490ee203f471d4611898613a4786872d05be1d743a586108367074c67b8dcf0c9e061c0d98e5a8ebb04b418682f90e72251432789d712e214b230dc48109061b1c1d9864b096a020c03e8ebb0f961f4c24d86411b9e186c786872d0eba14040f9477192de25c44ea89d71286267417c830d1c351d7626184e90c9e061c2968973138e25fc2e243b3810601f424087cb1d76380c3b286950d3e120c36384e90eba0ecc0f1877108661e6c27e80e11cd2)))) (q (q (ReplayFast.packedGroup 6 0x19263548757068218ac0fe83e1061a207432d462b86ea232c17d4605893613a4041805d02aa0364023822f08b21114080892c88b31aa4099875706822a1c18a8945129625344eb898912be24644b88913137e05d40a6878503c6069441384510dc11116117808302aa0d3c1ab813300ba1294253834108e2070c01e86a90eae111408c8ed1051a09543a98311104e196a222c03d0eae02ec059829b00ce009c23b844506220dec7d782f6888b1d4c4ed422f81b204cc0418341045e18ac117810100d20364099875700ba129c6fe8083068211140d28cf706220bdc4a489af11b623e43d9810118fe2d6c50b8a9108b22cc40478b40888b08bc06c808302aa0d3c1ab8471088916ae3ab82f705f60c34188837508a2263c0fe4445894a129c08084451662049416e82c7167e2d3c0488b16888b2a2454a8091151a263c2228311152108be02380d9010605541a7835702661294253834109d200f45f4806d055a08bc5438315128a252c4eb89891202244c0a681a5017603f4780422f894e129402e808302aa0d5c1a7803d17d2070c324802500da011c099834109d20b1c30240d9810605541a783570266017425284a71bfa0d0424184e90936060c4a780d909fa13fc2d58969098e1cc40ab86a90eae08bc4b7897113aa275c4a1899d05ee0bec373830d06220dd470b45ab83e6380c3ab896d05ee25244d7893b0b5627ac2288cf7049127ae0358e8e8b57044406e8255051903664a78dfd094e1204274849b00d2040406c84c70b5611c4263810115d62cc41518c768b57011c2d5816b0a5e16c678280c881b3253c0808069008e37f40c181330eae017425380830682120427480d9034a33dc18882f7128a25244eb89af1202236c47c80c902d616c43d9c4c3009a02522d8c101026631fc6738a5f15aa1164598808f18a103664a7815500ba129c06c84b50a0218cc320824b049a115c09240d99df2253c0aa805d094e16c46f98b31024a1c2422b84bb0a0218cc06c45b180ba16c43198641049516c66fe8183094a3be404184a700ba04cc0aa8357069e253c02389eb02b200a408084830902140425d86a50f6628041888ad50b622b5a500c451131e172c1f2870908a622a24f5c10100d21d5c1a084e912da0bdc4a289e393ae240478049e19be609424a7cdfd0306055402e8083090a070c4a781f300de33f407884110491253e238894f00ba37f40c181c3094a380c0418155069e0d5c09984a7068213a439889e1004a00a405980b902321d9c768828d0ea6097418882c705a2325a4f0c7310d52070c3ab849b12da01b416382f7128a25244a689d7135e257c4b8893b137e08bc14986e50f09253e023805d1bfa060c0e184a51c06020c0aa834f06ae04cc253834109d22fa403682c70c0a0094324c0b30172046432446058386380c3ab816112da111417b80bb128a03f44eb890101951116111898e845f14c429680fd0c8e1934703825282ab04cc02e8083068212141178445150e0c544a2894b13ae262448c8913029e05340008033034a05540ba444589d2020c1a0805d0c0a04cc3ab8e03129e11124e8c4711719253e48a837d0a1f24e47e382fa888b1d5c0e1806f19fa388c05884c317d20a6c35487310dd611144cd422f8106273c099805d094a37f41a0848309d2060c287860509fa13fc4a78969098e1cc43a58471090625a40148dfd01060d042408d7d0b5616c46c18d8508ee162c0ab815908a61ecc45b88c11b9e08bc352881907bd273e138828106b125a677c858b0d61253e3ab896d122a3d9c17b46b18052373c3b18f248c0b1d5c3b2450f8306380c274850f08e2388a287c75706821d92117c31112d105560f181eb00de33f412480f106d6143a02ecdfd0106193c0c38155020a01741a981e70c0a04bc0d48033029608bc0b1c163121918166d98105090a380c2508e150c0a2a2c09180d680bb020c6fe8155020a061c327834109d2126c09989d100ba1ac2496c4c71529017604183411bfa05542538133139e126c4e8892d030e12940f181e509fa13fc238805c925f1c2c4a7405d820a017439884c7171a2a54175874a80bb0414327858b0cf201745118a9b10ce04ac17580e301ba0b9c171844b1b9e204421b492d820a061c32784e903ce1ac61d984ff125a188654d80e1166d0ece023806900620c820aacdfd030e193c25284a701060d042418485090213a424d803d02aa36cc1a9835511aa079c497812f076617144bd898112fa27544d789d7122e25d448683210c42053c0a584ff00de0c5c0d2802b0d6204ec4c7876704021cc459c43b3983e061c32784e90fa61f6c3e3863f10c2278427e83b293c3079c583810305923b8c066492f9b66128471e860502060b0c5458b2f05ba04a21d9c1e71b661404037802b0276014c100860d166d05566fe81870c9e020c1a0849b0eae04cc4e88155076624bc2618be90d5227644b7897113aa275c4a1899d05ee0bec186831106ea1cc46f783e3103a1b9a4ecc4e90e6214b2497c3b303ce04cc01e84e913b2278449787310a6924be4b7897513aa26bc48b892f064208bc03781a50171278607e810313bb01bc05a49d98eae00f4274876500de0b1431480b9016a0c4463f80e316950ece099875705360df417d8949058a26bc49d829082ab126c0418dfd13a204cc3ab803d030e) (q (ReplayFast.packedGroup 6 0x1ac1be8121126e24e44eb89c71352251c6f686891c0a04c417d41c78eb6214c42c81c6839700ec02e8483090213a424d80690202072c22b80470e6a37f4326853512de275447f8f00839700ec080805d0eb6020c1a08483090213a424d82c90396131c398853112de27544d387c30e521f8c42987c6831327544d3403b80ba120c240836709fe00ec398818908ae1d1c6fe832b8c9a114c159ce0503e3060c5cf418986ce00ec39884ff09fa01743ad8083090612046fe82b30fc61f1c43084a503e211c401e857b0b1217fc195864f0cf20622195c06f19fa06e4059418986820cac0c442b39bfa0d9c01d873109fe01743ad848310b21d1c32686b308a636ec5408f1710e907c64e7874a80770d9c03784ff00ba020c2418485090213a40f88357069e115c39a803b0c9a129c252803d17d238141568453030602d45cf81090e9d00ee0998457069e0d5c357806f0eb60d0424d839709621f9c15687c7085a10ac07880fd19fa0424301828d12de095401d825f13aa0c34198894306f60bca0f8c48300ba1d6c357836700de13fc27e80830682121424084e909360b141be8dfd08061f8c41b87c70f2e214c186836917d2381415981310e5a0bcc39481f112890ace357816508961a841598127066a00e42c686b10055100e42c87350c9a1ca44d889a9135a26244eb89af12ee24dc4ad852d0a6a0a442048403098603f410c829b088214922a5c2df0e9d0d9e02e875b090612042b684570e6a0d9c3a38dfd0c9a1acc2a586330c823694617816b173d152e39a854a8dc312d41638cbe88af1d6c3f188670f8d0d9e370848300ba1d6c04183570902193437a86330c8218fc3e386d50f660d9c08c845704a11ece39a82c70e9e0b4466946f58c9a1cd416385010bca12ec33b8e0f14a62a04371c2df05a11b86241805d0eb6020c023834f06ae1204274839709621f9c15687c710a618fc43385010e6a12ec25a84bd03c2383c07e801d01691afe0c18453173d181630984388adb01743ad80830682120c24084e91bfa072c39886b30c0a1f1c2b687e28c0b0b2427488530e5226a44eb893712d515b6398864d10b21d1c2a586330c7e36ea2a5c50108a612ec54086f488f726c417ac98912ed072e3ad86af00da0df409089371272275c4e389a9128e1f0c3f188370f8e1e5c429830d1bda1a2417a41c78fc61f1a0aac8350895017602e8eba829b07ac0c38205165d03662b687c680c31d5c1888e5080bb37f40418483090a129c02e80d906a60d540aa81a5029a072c0e3812f030600cc0a58911135e268403086a9098e3e2a030c155034a37f402e80d9090a020c2538353029a120c1aa81cb038e060c09780330296242c4ea893509fe13f446a8c1f1b6612942408ef91c261b6403582c51bea0a644c781cd06ea014c40f8c3307ae11c42258741109601820e3c4fd01060d4c25284851c06385467b81c70dc203a415284e7098e1cc41628cbf0ece31020e5c1a509d2011c0f580690202032448488ff1202257c4ea89d7136623cc49b847b098e152c0198094829b06946d98341007a07240e581c3025e060c18b814d1216275448b85ab00de1806015813d0b2116ae02381eb02e9055604180d906aa0d4c02e84a5094e37f4241849b02aa16ac27e84ff0c0a1aa426387310d7e18046fa88271a8624fa35fc731098e060c37181110d7e2742371c731098e11c458f8b8d152a1d9c0428b468c0b126c2418dfd094e017406c808306a60d540aa85ab0c0a37d449c89c7121e1b84097818300660c5c0a746e189063be470986d9090a380c2be8e150cb7162c2aa46059df2126c2418dfd094e129402e80d901060d4c1aa81550b5613fc242847911aa0d544c78db30c0a044406e834d05fe097a302cdb30c0a0bf417f8c330056117c07382488c0b23541aa898f1b66097c1a6845f07ca094c42186771c0118062be858b1ced16ae274804703d601a408080c9121224044af89d7136625e449b847b098e1cc4298447b820213a477c8e130976140416487c305ae37d431986410c7e2aac6f9840c82ab036402e8dfd01061214274803d02aa01bc67e845988e202ca0aac353183e0d0402381eb02aa04bc0c18175067324744d789051cf108be0338f4882ab36cc2508e1500ce0b0c068890113ae24dc3d7837506f2302c40f40d980ba020c1a08757026605541ab834f045e0ce406c844506220bdc224c949135e24ec4f54445834a259a06cc08300ba05541ab834f045e0ce40f981330eae0d04274849b01b21aa439884c7088a0c4441382a505ee11ec374444588a21114298852d01fa191c127444592de25c44ea89d71286267417b830d1c390366041805d02aa0d5c1a7822f0672036409984a5094e0d042d58949129626bc4c4893b1226111418a8033029d1116041834f06ae1294253857d13d611444c788050b1613fc371433983e612942538485007a01bc67e80f1083a0b2c768828d04aa00ac222844904be072419c81c2888b0acc157876704ba1cc4188837b19c908be06c815502661d5c02e8083068213a424d8047045e11642228101098e181467b854b0622180447b460588e21812324c75705ee0bec186831106ea11441ef4605845e126c2748083094e01740aa80d9008e116422284c700d20d3c09986051662049413c84570c920c441528337189d) (ReplayFast.packedGroup 6 0x114c28086330c8218fc14a862190ba07ac6164295852a0724228824f02321d2c3e088391e190a5638782a100da0b1c1bd89b30b0a0a52229c481007602ec6fe8597018616241ad803d094a1cc424285fb0be612d425e8e05148e04fc53e802a86b707940c38b171225030e01d849b02660d1c05d8dfd0b2e1cc43ac86b9090213a406184c70b5225dc1ad8e651392270c4d789d7135a25d44a28f1f15b61fec17d88531c0e07cc076435b898e13f42cb84031c0a060c5c440c38076126c1a380bb1bfa165c39886b9090a13a403780c30fae39944e489cb135e26244d689831e3e1c9c265885d057e33f403f40c3807604cc05d806f09fe37f42cb8731090a12042748589122633f406181c9128e07cc228824881870d1c35c80c310ba0d6c1bb8d25154a3402061c1f301e20afc39382a106f626cc2c28290817700ec1a386b9090213a405d80c3008e04040348dfd094e165c2298e65139226bc4828f0088a713a4099834702020ecc03486210b2e114c41a845111a6140431986410c7e278452448d38d5e040425d84b51c0a1c340c18b311531114e3ac8ab4876707940c383b2888b00544f188d2818700ec09984e9128e00ec1a380c31bfa1d6409985970d7239944e189d7128a0bdc188849b0fae272c4c489830996111417d8375061a13fc228864903fa380437f827d08a6280a265c64f030e170a061c03b026613a44a385891bfa02ec27e84ff090200ec1a3859716361d6458f8e05030600cc41a8ef9094a04cc238857b0c4e0c345a080c30bfe1b64265870c94c33be427f84fd004e01d42c48a60968311440dd838507bd189e31382f6899720d436c8387103605942658862963f04cc55a4ad5861e06bc0a44ab593d60dec28749219d2a27aa05dc03b068e04cc3ac86b909d2126c6fe803d17d2165c55a804715aa01b41638b1f1242060c70281c31cca02ec4e480fd135e24140654921808e05ec48e8921135e257c4d68905130a1c9c0658b3f8a5616f258fcab5007637f42cb83470d7212040f28187163e2c5e3208b34956b2fa4242803d1bfa00ec55a834702661d6435c848109fe01bc58f8cfd03e6388c07880b5057e2c5a58fc5970936193c0c385bd12f627544e08e65163716244894b178536049c187837b05ee3d9c1484b11870a068a575c30f03560bdc493814895b71ae439a8ad790aa1c8a56ac12700da0dec17d8f671d092ad609989a0954b205c43c4a9588a210da4bbc2bf0e4e01ac15185518aa226ca2d4c7310eb21ae442e834511b226ac4d889c7131227144bb87ad0f4a16a42964a918066062c70c4a8d861e394a531c07d1e192986061857b0d4a297e36c8554927f044416580f08c2324fc3088bb494931f045244a578d721cac39388550e5a292641b8e071e19291e3a58767023202d251fc37b147b24e47e382f8942f27544d3870e94071cd43ec864d1b6d2806171812a93b7381c78a47c18e6a19343e049d99c0e09424e8c2dd04a114e639a865310aa36ec29c8b08939f26ac4cac9c7132926862748947868a1d645e089ab138e251c70f499388120bec7e38958921324244af89b31bd925b632085010bf607624b3c2c70d1e033472f899283670b141be81b314ad253e098894e91eb275c47a494f8eb20d144a6c37d0a1e1eba49dc7d704b226d44ea8943068e2a1a2e2c64f03161712489c64f030e19e45cc47fb8c9e27622c6c4a119ee16321bfce95136906c61bd837f03621fec13648ff8ec236cc3d7837506f20c8c40f48db840e04ec0ce830a8063040c0f28030919736cc3b088ba837b070c0de81fe819f040c06745b18b6214c2425c1031083079406448058b1217fa3d9c29b02a91bd630c80b28de31cb414d870686bf263c1ee435b86b609cc1af46bf906a1e5a358c0c30d491a8618681fc83a306f40e885fe8cab162c03885fe8c430d14099804703d6165c0648ee302fd181670386731199180e6d9830d062e0e0c71b45dd807212846f7858d981605822b6cdb3071e1da4185452988c60f92258c6d506da200221cc1a901290cae0e18654807700ec75d40838542149202ec29300aa1ba201dc05d0eb6120c240803b0d66384c25d832b01061f8c3e388610db9020e19587310902120c02e808300760d4c0e386b31bfa1d1c326884b0a5236ea195c483007601743598e13097637f46d9875b0106121424086d906561f8c41b87c709ea18fc17f857b0b1211e428083678aaa00aa195c353058a071c3598735109638140c18b5717560b7c1f341cb93aa23fc73c403b80ba120c24081cb09fe0d9c22b87351bfa00ec3a3832a80771204241805d06ce115c6fe864d094a072c39a808309fe1d6c242803b0f8e10b4702858d07e61afa01dc481090601741b384571bfa193425284a703961cd4041834f06ae13fc01d84850ada12c42618e05030616341f981f1087218144208b27089606bc4c7458d8c9a1cd406b845303e20e2c44344b18396120c02e848106ce115c6fe864d094a129c39a8083069e0d5c27f803b090a13a424d852d12de275449a89eb131e12c41f981551cb20aca1f9c3f30e9d15b632681e303e604142ee81870c4112c602e81cb090612041b384571bfa193439a84ff004e114c7078e0503e2060c3788b8a86cf00ec02e80830682120c24084e9038e0d9a201c61509cd0e5e226872886cf))) (q (ReplayFast.packedGroup 6 0x9ba01ac9d300691a3e4cb868e84df24cc137403591da00d200ac8df0029233e46b8014900f233c00a462f8536049c03582928c17138c24cc49700761262236c9f5003a1a5c23f8ebb007627dc28389f90a1227ec3068dfd0d3a008c24c86310cee22a44fe850b13da19e412189ef0c1611bc23688b313fe201c11e89f1031a18bc12389f307ee0ebc13689610bbf277c4c385de8f9f1cbc3e741b186fa06c2315c62b07050cae080832a8d6301dc35843b381fe0eca46dcdb311b5189e09886268cab01cc32a4b438b2e39fa58fc12f186127064e087e68f571ae43d5493f927e049a0adc34102b5217e42f825091ff25ac47f422f845e01ba36fc7310dbd1c3e276870e89671abc25949218ec224824bac6b912e91d4e09987ea807f00fc3a945958b2a36ca301c3150c051f0e27687c28fc31aa43f041c790ba071a0d9c1b31b6513366d984cc963733dc6fb4b17807a389a575c1351cad1d9e369876690d714344354ad7807a3952552c03d1c852a6601e8e28806b00bc01a438d82760e32185cdb306152a366d98e36860b36cc18243079b660c1a53ec0391c79082603b820890e70d0c708430986fa0c22419cdb310e5097e12a825e84d7095c135481f9b66207a2c0cef917a115de19187611b661e5c2c08577106617fc0298389103d29862f084e6896720d42594a57854201b47c14a498bfe01c43fd4a478c7218fc3e34a178daa200a502c0ff0125280e0988a8c92430c8c49049e386d20d624f0c2a304652766035809a939f215c3d249c18fa61fcc42b87a6934f04bc0f181f3030205da358c02700ea1ac247cc9af11f126760d6810501311f4632787d0932b01b4163894505260a840e4498383c627624bac72f15ad251e0f2800a8f571f6442a87aa928b02cc05b806705361a124a1c72f0e4524fe14d8f82926f36cc183830b061a0dd41dc493599fa02ca1c6cdb307190eee1a983ba92431abc41a85d50f2d238e4718014923f275c4ce438d86a60e34185491b932a1a3a48bc911029d244e0f7824e8d8b01bc01c86c4920b00e471148d39242242a45dc25d06691fee01c81d101651fae1bb87bf86860bca3d9c18102911b264f580b68d8f36ec6e0888d1b8518460988aea8a73179433b44858312266a241c2530c9e062c3df447b88f62362240c1050a7100ee01d8eba88a71ae4036861102410e0614989eb0f65036e01e802a81771acc07c403b81b602ec01d8483090a13a424d83811bfa165c22987d7090216a450b897a8c430d042a0c1e3086912062748e031c2a019c2cb86b90e1e0b1c4d589a9138e275c4e289371cca0a4c150887e88a71acc07c84bb0a0217bc36e438181b61cc405d803b0d721214274849b1bfa165c1c087550d521f5c22985a912f625f44ea89d7134e27044db8f1f15b61c9c732877d10a6217415f8341104e0e0c03e843288a71aa427f87310d7213a470185411c2a131c15186eb133626744ea89d7134e27044b88f1f15b62ed473287fb10a60d0470386c8870313fc6fe803b0b2e02ec24184810d6603e4702838110ba114c40a8878870337f405d80db09fa13fc01d8e0509061acc07c84a509021b740c185970e62179c1c7881508a621541c081f31c0e2e6c21b82cb0e950e0633c838088a7060c5ce43a390ba1ae43f589cf1bd9036e229803b0d7213a40238dfd0b2e036c3aa87d7074621741a481eb05921e944e489cb135e2624482891f1c1a03421d1c4531bfa00ec2cb80db0fae011c35c849b074604bc0c185a912f6275448b89351382239c0bb817b1e6e078c1a0885310aa381c295c4351c5e0dd415f8a048747114c6fe803b0b2e036c2528047017636cc242848109d2380c250802b097a14042f8806709423be43eb87551b661ae424d82c700f22fa429589d7126e26dc14c829306ea0e8c34f8873103e0c2c1d28c7f09622f7a1d1c29b0e1a20743c083a30d8e3802295c9a9120225f439380cb0a5616ea06dc03b1bfa165c22980470176120c24084e90d5e03e425d806d058e140431986410c7e188425280db025e060c1c08a57149226ac4d489c713ae246c49b817b05320d041ba84350716381a06dc4a10ec236cc19488bb01b6207c20e840b19963254656864d075620dc667465b8386092a30dc9c7138a1e922a1c9a900d63bb2229c0bb00761ae42428481093637f42cb84530fae196c79b8e6510aa21741a087690a86162c2cb86190c1a0e04703861a8703060c1c0454389fe13f46d9805311a604bc0c185a90c0625f44eb890d029e00b4019854291a713fc27e80531b66380c2be83668cb71f5c2cb8db30d7213a44e489cb135e26244d689830b52380c250802b176a2b6c2be865b0ed31b643b4838f105a16c6431881a8b53060c2e04453807637f477c84a5094e13fc27e80bb090612142408a6101f21b642cb8b1b0b121d842cb8db300a615ec01585ff1c06010c0c1845310ba21e45ce445383de36cc1c6830b127e1c0a1adcdb3007a1624029802a852b27544e040ed8302052a061cfbd135902ee01d86b909d2126c3ac8133068e02ec3988dfd0186011c14a84c7020201a42d483b30a6216c44b781e313aa269c4a18f1f15b61c9c17d88531c0e0afc0764295818600ec1a380bb1bfa165c35c84e9052a39944e489af135a1c3a14ac0c3007602ec6fe8597094a1204274858906b6) (q (ReplayFast.packedGroup 6 0x34c435c8dd514ae24e47e3891b00260be26eace451bbe01bc24a8de7073a1a7415f80eb052204b451e4dd389b211fa688c07916d600e44e78def1ba61ae4354875702660d1c5f2859718e227244e58f7b0d1e1de4006817b09b2061c688811b1289374e5b184e3092212542c9801f008a3914099806d058e374426c80b29ba3046c6a1818703ca372e4818ee102ed25360998343129934c627184951c8a04cc0368a3d1d092dae03c89cf0d5234c45f289cf05461aa4035807916d6165c6e545b1870e16c26e5c6b90eae04cc1a38c711392272c7bd868f0ef20a4c006817f02f60afc16381e3030e16925b5cbe5139e0a8c03580790eae138c24884950b26005c0108045009e391409982c7052624e449e8e951f8e3a2c4cd8e2118e6219c03e8dcb068232b467b811d05a210cc1ba8b6a9b9701f4151806b058e0a4c49c8ee10c56251c0bf811d03c60b4421b4dc7830e05da6e2c72d0acd348e03e8d229b4f377c7054d4381fa046c0f280c69a6327ac49c8d29839e2752691c7ed118d1dc637387710dd1348617282b89a23377c3624d058e5a23125b5cb6b05f1333e0f480c6939f380c5e84833898603f405b476586861d920e9c1bf03a617fa3a2c7d5139d1bde0d28cf7020a02520a6c6750acd01e603c8e04823b047c33a87450acd01e6419814d17ca1f5c3aa8079023a0a8c03586a90942209c66784950d221a6c37b8f3b0986380c23f4ccf8fae1d5472282c70526355c49c4833823a01ac03c82a3029a2f942cb8b4f0d7220cc43f869b1cca12544e48e451ef61a125a7c6b910ba0b1479b8ccf052527b6261847e930f18c42d146f79336267c74a81cf052e261c3bf414d80f20474151806b0d522d8c2718491092a1684022804f1c8a1bdc16181eb05260b5c49e8e95029a3a2c4cd8e79018e31cc27680fd0cea159c2b0872d09861baa37bcb6300f20d4c4f68e6e80f3381477c8be50dee165c701857d08fe13442618bd1169e0474035829f19be01e4722804d058e0404680c09719cb3a5c14940798b2e380c08e84a11b66124c0158ce100f217c42d14ce18d7201ac261804d0b4618ec318863d19c20a4c14b82bf06ea10ec07b834101fa399404b88fd1399338635c8939127a23b45638b43012e026c42a80fd020a0694703824e99bf1ae442e8df5199e3cda37bce031df215f423f84d109be2f445a7811d09c6384c24884950dee16840278e45053e39f416384ed05ae310a606c7d70eaa207c185830d06821e0c6068e6498cb3c0c4794b4f823a1284605806b17ca380c77c8bd108fe137c268857d169e165c35c8c65092a1a6c419881f10ba0b141ba8b430532333e2c289cc98cb1ae403580451c8a21fc163810109da399463280ca969f138c5a74ccb92ae1022656c1e501fe031a64dc93319330b1456e4c9786822a3264ac6a90fb620843be4c778226093a639c6a910421cbc3744c718b2e3992637c37513c131ae45080c698d33b2c5e04c6780ea3852632c3fb1399318e41b84f498b3073c3c349ed8d52047415288270942307c183830d13da24e474a81cf12a2266c49b8f3b0dd206b426184c70e5a157c33a87db0f0d213e30b884e899f133c2604c538fda19cc2ec4c518d121e1202acf3b00aa27b2627c5ef0be20e52626c06b1d32026a619c2c90e5130c64cd82950f51303646f89c297df21543d14bdf8e7e159a5e8cef909ae11fa5e5c1870692079c7328f1900152ede2718494928f061c4a34bb5823602da5b9c8270ef92dae1868160840b03f40654141840a17c40a0431b86360c941464b658bfa21d25b1c4e316c51b5e39e86d696c716742484b5b9ef63a1a5acc11b1bfd2d5e4768958968f01bc1ce48518e7e19bc2af484990a2179c42449ff80da031a08ec11d008a1e6c023806e823b00e45a589ff023a162c2be84e3168e2d3e24885a11ced2d2e72e8a8f0d2611fa08ec9ff09c612540278049003e307c01c84a109b211fc35686b516960c1c1a6811d016a0b942b14b4b89b200e418d8c7f1da204740594b4793ee381441389ff09c6125424885a10b2615f42c58a7d0d5200e439884ed168e11fc2618e5d0dce39f44cd899f059207ac0c48f431e06073c39380d10d1238343c2830d10e52d1e27687310afa162c3498a8f1cfa07ac73c8901123e2d1615086e894f70b7416a49ff97ca29f44fb8e050b2e17743eb87550d52209c3be89bb1f6626d414a86b90b16128479b87a910ba0d042b6884f13fe13b454c8aa50e2a136434a801f0dd20c1c63f8df093ff29ec34749fd9e12002a4fdc4a10eda0db418d830693f30a8402e49f797d20ad24fac7570622394a4f9cbe90c5227c67408e528873041421c441f903e107c183484180d203fc42049ef983e128403589ed1cde302c1628ef5103d27b6035829f138a0a5a4efc0ff03b207a455649af8eae0c444d749d782660d1c17b48e1830e23824eac7571ed1274e40e8f0c938f04bc0d280ed039127161ba8379136f0d4c72649af90461dfa4cbc85d132d26b634f830a932f0d243d64989963e38124c3c375061a207a4bfc46307be257e1ba87af070525764af895c9263257c498401593120052347c9af0d1d181e4d78606926726bc4d648cf938e233a487c9c712fd24364e3890e91db271c4e2423593ae08d246fc9d7136d235e4eb890c900f2754403426f93a6) (ReplayFast.packedGroup 6 0x3a4c0f18a9305463a6400d801902f203d407e809311e623dc7a1890d0016052418688e882f3078c15f842908460a4c1858939068e05e2549c69900d61a6c3488079030204bc0868e011c523a3c00d8019006e041454980f502560aac17587069527060406f842908460c2c1a38a929d2701ac3488079035200cc74982a31d323a6e7168e8301fa0afc67280929d3300cc23f84c3029638f404d4e9380d6043403c8e011c5200dc7168e8f1d060b2c0954e8f8d321a4439f84d70e0938a60d4803317a2390c7144e85921a052a741c017003203ea711c3530706388a73fc383061539de186814e9cd31f9c3e44e5f8706207a72bc761103d395635486e69ca70afc151806b002a394649e82929c9300cc23f84c30132390e0a58e3d921a23da71dc2a300d6154271bc8d7029538b600b8019073938a60198ddb0871388e60f830a9c3f0d4c70cc383183e0c1270bc759068e08126edcef913d931de3ea87550f4510b618683de88570e0c1918304843b385c79b410d80f2375c6988e450d722154348810d0e5e08740f98e27006601ac1518551057e03ec07b801900ee03f408984c7012e2b1c4d187e108fe1624273421d821a1cbc6988e450926164c35e869b1bae215435c8079085604bc0c08c7707060874191881f060a00941a08ddb1c3210a421680f51bbe1d1c5d54e19903e00940c0872f01f6388c16587491755376e0c0803300d606a41518551057e03ec07a81e301fa002c72080928aa31544392421d90421f543aa86a90f4627244e582950d1e1de44f2800d113a227c10e817698ef01e435c8759068e1eb44e18b03150e160a215c8550d7219440c5831917de3cdc3d5875906460d041c1830486331f6470b410d9a62391424985930d7a1b0434d86911bae215435c80791c3211440f98e270066376c1c18c770b360434716843506821ae43ea87551c3e3b2c3d4410d870607cc228886f1c460c7c18c8e29085603dc088810c9c5307cc2b68431004a0b2c1ce810d821a0a32711c81f060a009421580fa9c3f1f5442a86b9086a10dc1a582bf0ffa1c946b38735113619c46df4c77870607cc2288e290fb23cdc4e58f230c4a04bc0c185bf0296191c32681a518ed376e7228dd71a62124c34c8e1903e6389c2c9869b0d22215435c80790eb2388c3ac81f308a2164c42a86b90fb22fbc6ed89c9138624cc7bd8b0311be387a713c06f19fa0e726edc8350d72164c3ac8bef13862c0c4e5862508a200cc3ac813103060d1c4eb814b05f60c340d28dda9c3f04c418a8a870f020be41a0881d06ea10c415f87250c5e1cb43834e198b261af434d869100f2389c70f812f03023864716c8350646172427a4e1990aa1ae43ea87550f46272c31289f70066386270fc3831c3e1d54714c835064613d4182834b1005389e2c988550d7201e43ac8e1f1c470d1c3d689c31606275c543830d106a17243cb4e1f8d7219443ec818b17de385e4e58f230b7d119e26e80b688cb119414084669c23130c0594e0d857e03d2705c56b0b453826703824c9bff07cc07b4dfb9bf61eb26fbc43f0809371e0f18dc703e5281603481ad14092ad63ac8ab497df1f645f74ab582660d1c55a490780da0b1c393890701a137c6397872491c704cc02388e29bbb097c146407980f238126edc37507bd376643388d09baf138c698450f8a1e3a1a6eac44f06da10d2698ce45092934a67d989c8999f01a407f8cce94af04cc52b4d118d5234a44cf49af8d521f6c4d78ce1860631ca638c9bb1f661ba2635c7e106063252533c593132d295e0f5834302fd28be0968e2c8ee303447df84048ecb214c42a882d10351a8658189c31cc91206635891c85e320bc2d8420585f60bdc1ba86a083631aa4410873b0fb61df44dd8fb30ee101e652b80790eae1d94354873103620c441bd8827054234c437486b913363a5429f8011052d06c6240803914ae37bc0d884e3092a007c0228e4500da0b1c2768205016602e407e829b01e5081652b87650e6206c42718495009e39142768453058e01b403c8133008a007c5b184811bde00e4261804d05e2233c14d8903040a02c2229c2c714a21b8c53b41b1890237bc52b87650e621aa403c87570d7231c403682c709da1c3c22989ab136226a448d8e8b1cc200345178a7701963a1c3a3810300fa06c45334c7180f212040378e450072125434e802b068e1a4435c8def14ae1d9439886a90eae2f9423f8c71098605644e489c31f662c0c3f08e1d1c4201f23b2c9f70903120403c837b06221d5c4f58d3112723f1c4eb448180d6295c24082a3098e0bc237bc40308fd0bc63548a5700f21d5c39886eb1336267c74a8295039e0a4c14b82c71c8a125424986b709c6164c5f287d71cca0bc43c1448180d6295c03c87570902040416384ed0dee2d8c2718491092a16842cf8017003e008402281330eca032c497890312023be423f8e6109be134402685450bfe074c46781a31a8a048c50346f794ae0b1c03580790d7213b40808047068e032c5f289031d5223b473244819c8a124c2c984950d7a138c35b869100d6295c03c875702660d1c7018be508fe3994261804d0ad627244e185a31ef623e4581863b0c6204844eb82fb19c20c341ba829b09021bdc0fe448188a2120403e4b6b9a8a068a52bc0790eae2dac01c89cf0d523444188837b0542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158405a82e50e9219d2729c0a51d86209c354809d054205e4089814d0dd2029403c81af0066267c48683171c65027605281791d86209c354809d021a1cc472986e91d92266a729cec30542029204ecec30d520294413817900f200cc0d784c7054a02741bc8c4c813b131c0f9809d158e268c79d409d854a06bc019809d013603f400780090022394c07b4ed591ca26fa58ec7010226029403c89f709ae2f440d785611c5a19c411f823903e6060c2208b1c9d930a546eb8e4509261ae43aa8a669d87029403c89f7035e00cc76483171bea3b0c49c4ed3849a037c1294ecd814a0a7c4fb4ec982f207cc03c80a5062e3b1605289f7053e01e40d780331d7e23dc761c90d1c653afe0528079035e00cc035809b1d36376a119c37904653a6e0358e9a9d7b0b2c15c417980f2029418b8dd71c8a124c2c98d310d3a1a6c3488181025e06ac75f845d00663af414f806b029203f474c890b003600647168e9501ea37d40bc4ebf862e1d542c986110d7206040d58ebf00de27dc01e8511104e1aa4398802b08fe1b9c09d84e11336076c506853e9d7f06040d581051d7b04bc0198149122223e414f8eb980d6024a308c181025e275c1a3894b0c221de4000817a9be321646f84eb789860a6c05b4877858a32dc6b182df059d133e36d8077099d21c643b85ef10e10abe157828c9d6b164c0e3440583c6093a061c40501861c92759c32d0f2d3abe31a88749d4f0df47414ea58d061baa376c6a9104219343ed86ed1d4716ec79189a29d43215c3ec87a69cc7398c79b8e97852a25ea741c759068a0bea06cc56b01b138ee01b8e2d1d060b740954e379c6e25f26e9cc87150d34a6368874e99f7218443285fe828b2164397814499370a04095414d8e5a1cbc0a64b4b98ee34a43f049c189860b1403582a31d41244e74b809a8de3184c33c458f855202d21c4c389061515de0dd8912897301ac151805c88bb00f46e943198eaa160a104c933123905161628e3a814b12e469886c10d321a440528dd710ba1ae472284930de205140898209058a0c6408e8675059e15842b380f509b21cb403382a30aa10c661a4859310ba1cbc64c89ab11da265c3d58c7713821d642cd8576828b1bc425c8e450926164c69886911bae1ae405280790e62051418c845d0b05144626184c7007a11fa22ec7550b1e265a18cc731069221740c1831908ba265c79b87a70eb220e467d431981fa33f401984c7169505163988dd7014a0d2472284930b2634c435e86c110ba01e43a383190b3621dc0a28da11ae6144458746f18972391424985931a621b0434c86911bae1ae4052807913ee1bc40898bd109ae00642b180f50e860b3a378c06b058a00cc1a48c9b1c023a8c3aa8997139224cc7bd8c990de20a4a751c06b1d4a3a8c5e0851719313a96162806b1d462f0464c872d0a121c1c14d8d009d4721744d589a911da39843d3812119f71f4c19184f499370d2439a83190b06217463b858f9936272222ec3491392272c49987790016078c07b82bf15b9051639a80a50692217403c81110e9e34cc6d08d7306ba143422e836906da36ec6b18cfb1756090c0a2858e8633060c32683190f5512e672284930b2634c434880a51bae1ae425c807896970b1426ac2a31a0108763eb821c897321740f381810692002c3bc89cb132e1e9c3aa87590fa60c8c27a88390f56160a086c1f31c8a389a002c0050c4d029625c806f021a34c472284930d221a74052839d03f607e418184d48b630c3431344d580f200f45a5847f005618542b5813f00a50c0e34d869905e10296698869d0d22375c72284b9014a01bc0868ddf0e62124c03e8079007a11fc015856b098602ac0548e9307c207f440e8839061a1aa43aa878506061b9a056c4dd0e7e112a052c4b9024e0434700806f00fa01e46988e4509261a4434c869b0d3a1c342d884e509aa02941ce80f503f607e421185ff07c215cc05680ea814b0294054802b0ae63a4c1f04ea199ca026a747c8f7121a03b609780ec97bf3a5c04948e980fa218c1c384368a0b3be423f861509a217fa25cc8e90a0a07cc03c8033021a01f46988e450d220a8c25c8e831c5a0afc07e8113098e340225cc2a300d601e4019847f0c2a130c25c80f7073a0afc03b829309ce24f433a8ac7049e069404d44b989860a8c07e81131a02139c15f84b901f51c0633a811317bd14160868e0111d207cc03e80791bae34c472286b90d321a6c74784930b62164c38080191d0638b415f80fd0a0a060c2cc86730b3609340dd81cd08fa13042ff4505825e3a840d2806b1df200cc23e870d0e0a0a6c39682931a0224e4730890d121e26a40a78727061a141c28283df0b7a0e0c18a85829d4301ac74fcef9006611f40a5870d12220a6c47c80928e0334c434d810d1c021a642d88e4509261a740358ef903e601e4097807d1bb611fc30a856b09a21c0407b80fb01fa01d42ff859b0c62060c54981a504991c062b586151c8a01ac70081f3025e00cc03e82bf1d3e0e7403a85ff0b3618c431d81830b22093c20688c7034a1c043c8814b07ba242c1ba8e9505313a7e15f8e4500d604bc01980fd01aa00ac7498d0105360f840d281bb152617fc0c1859a9a0301ac6804e9387060e1409f4a938066390c04a48e980f206040d4812f0066375c6988e450d221a6c249859300d6) (ReplayFast.packedGroup 6 0x2ca08ec0790306012c163806d143e0294023812f00660a8c1498939127a24344678e8b0d0e32b467284c3023a005c010847f029e1a54359830d062a397a08ec04b008e01b41638a1f05460a4c49e8e8b195a114403c8033025e24e4467868d0d1623b47708183014a312c22d811d09c605dc0bd81e306820d1c1c18430823b012c625845b09c61b045f7811d05a1339602582c700da0a8c1498e95133601e401984d50dd6332e07e814c943f012c03c89f70066287c0d78913184f242c74a845580d20b1c22a4913825e244a50fc0a510a32f4400b84d7009627dc03480790066011c09782c710a22edc6138671030203fc50f810c984f12542498a5109c52ede02585610abe03f439689d690a3012c1638bd1002e135c62586b709c6124c2548bb710a2160c2e387d510aa1d542af87a30e5a27244998724976f3be426b8bd1002e012c249856b1896138c35b8699058e27dc03485a30bc218c4613855f106a1cb439f870d10aa28ae14d855088a70b1c1508bb6814b012c163804b014a28ac14d8bb708a52eee18683171cad068e27080af034617fa5dccea50e4d2ede39884ed00da0a4c74a8e61133626a4393868300ba1bac4138610966324cc303868b0e4d28ae22980a50e62012c276806d058e0a841498c831886398416f89a905a2013c58e462180da032a229ca2b007a029402584ed008e0b1c22980030c42212c06581c901fa2cc414d80030e62012c27682931cc226a43938b1d0d06007c70880569663012c276804708a6000c51582c70c42212c22880cb01fa072406881e3049e023424a849309c6171c528c6311c15188600180a50e62012c276804700f204bc48189011d163b8473089b10a8a1c9c39486b70d72214c2488b630b26060c470805102f611443104453809628ac163803d014a01b4398804b09da011c03c812f13ae040c0e4804b00f204bc02384ed0e62275c07e8453003e0234059829b09860a4c49c8e95119e266c34386ea88a71cc402584ed008e01e40978b1d1356233c2298a5104ca125258ec04b0e1e2eda515c0a5009601e40198101098e1352503c687100d275e065810d1d161a2c4d8872689ab0b1c26a4015802a24f2222c06d0219029605289f700f206bc019804b025e111447b890d12272c7c3f5c31702a111164fb810100d238c2052c04b13ee04040348079006613b4023812f014a281c22240a5809627dc0918451014a069403c80331226012c080806909da011c16387eb019620d448083e11cc21512489c9f702020a6c59882c7006e376c68047eb809604040348079006613b4023812f058e032c4818e8b1f8e24344d885630f662d8c70b838307c22b6c70047b3825e39d22b1c30d062a0e0c0fe40a58096011c052410d8196233c48140a5809627dc03c803302020294061c0690536024c1638ce4814b012c4fb810100d201e40198ef909da0b1c065890111ea02542618ddb002e00dc24a8df30d321c22025c0a5021a01e406181af035633f4037804a821b029403c80c3035e06ac0864137825e060c0a540c3818601bc2b181371bbe012a242c4851be1012e02580a51bae391442e8349073a0a841bc8de3058a078c380ce611995184635985108ac7030c09b8ddf00de012c04e80a500f2375c6988e451bce12a434d839d059607cc0fc842308521844185830500360c9c15c85628c230c3c3ac86108ac7377c6d389dd0c3a076a119c6b308b904de061806f013a15ec2c181371bae3914249839d02f318f42d1413780f2027435980c3007a160c0c1847f00961cc408480a9164e1d2c35e8d30821f0dd418540c380f2012c04e80a5021e030a089c12f061e1faa087c2a5006605e411940c3818602740878113098615846eb8e45092615ec4c38582822701ac03c812f0186029402582a500660274626809b06ea0dec6eb8e4511e623dc3b084a91e863a544868293057e03dc72481f3061a1eca087c06b00f204bc02580c3014a0a94019809d01fa044c08a809303ae0af44798a2b17762ee474a8807026e27ac0228d310d821af4087441f8eb2275a116c0fd020a37fa061c04b098e0294152807900660274035841f0135012e116809d014a01e4729804b034a06bc0d5806f1bbe1374380856301661cb400b8e2d01ea078c0f982bf0882216418480c28097394c11680a5163a0b141bc89131bbe13742b1872d0e861cfc22088590186078c0f380f71c4e012c1674913858a01e4019829f00d637d4489893d09862b1c04980fd0ac61cb439f88590aa12c761168b1d13ee01e40c08e989d0b3a1449c410f8ec201ac01980fd021e0454049831d11e63d0c74a829705260dd415f8e489d3339142498dd700d6029414f8079006604bc04e86af1d323a6c0fd857b0b46160a729c6b71a61244e6fa806b053e244a724c81f060a00941a080fb03c607cc0c0800a9c7b15ec4024e3b90ba0d242cb87a6845b08b4052807913ee06bc019809d1bea05e60bc8938845b3b34052807913ee06bc019806b045a3b140f9812f020a06040498e3d029108b676680a500f227dc0d78033013a1abc11681f31d7e107e0bc88f6845b01e4097809d014a0c3c3b0830d035e04140c08e490036107c71d4163825e06bc0198105087e06040f3822d02c605220bcc90d163d02760bc809d02263b0c729806f007a117426c86ad0ac6)) (q (ReplayFast.packedGroup 6 0x55c2d180b3162e13cc27c8eb1030e07fc6e7804711c20794508870b123a2cf459c87110d1d066601a8ebb007a01942b98593006a0094052823309d216440cc86f480cb00d40128021007a12b4052847f0afe160c27486a70d221a4c34a86b50d5a2f942ba82af0626164c2e385c90c72066403280b3016a1b7c2b4819305360b9409f87030f921d5427985ff071e0c1440d830d103a259a189c03d006a12b463242af807a00d4256847f0d22008424b8035095a029431f803d0aea2f9423f86ad09d215fc01285930b8e066405980b50ad2064c1728749027e218c2798052833303f408d8ddf11ce079408bc91d11420b1c0664035804a008401e873102b200d42518dfd014a2f9435c847f0afe160c27486a70d221ad43aa84990b36171c2e487670302045c28085f90332214c4378f1f1c0e18144d589a9103a213c0e7891f0f0a1ba40e4829b0ac506664ed8855108e1b1a08bc025004207cc67e80b3016a03c475e81c8806b0abc01281590e62045c01a81870c9e25545cf4117804a05640c1811682b300f47058e170d5a11fa08bc731171a15bc08b85910c1a00ec3b341178076184201ac035055e13a40128021007a385470281390386241405c80b3008e0a6c17180fd022e00ec23f86910d2a162c24c86390b460564126867710ce38ac76883571c5e10d415f865900da3a320acce07135e114201ac2af09d21cc4012812d004200f40cc8641069e011c28081ff007617942f9847f0d4e1a4435986ad0932127470585a31c2a06f40ac80b9016603f411e823b0f822f8c6c18cf50c123a0418982c7036a01b4491803513ad1f0614d87310c9a219c786881d058e01b402e4767971a2e7c28c8b84869f1904398802501c207cc05980b5030e193c3788b8b15362e7c28e876717050abe3988025004200f4052845b1c2e0abc1a781fb03e6061c3278b95171a2e7c5cd850b0cfe15cc2d18a9d10ce037c5d5872116a90d3e157803d004a029470b80210e622a945ca81990042116c6c7863d03fe15cc2d18025007a060c70a8e05037a1d5c35480b901660a6c708823d1b2e225c32685b70f6a3c3440e8db11c690abe01e8025014a385c01087311bf61294253847714ee121c3e085a11532389c5528c25172a060c0b48e1502b2055c68d8cef01720d5c1a78e8105b20aba44bc89710ce3c5254cc1870c9e222c5cf4a778042116c6c78a991c4e061c5cd47c18ade029423b80211bf60afc01e80251c2e1cc401484990b4618ec31887c11c621a9453b8e27030e193c5cf4a778d722a9453b8c250e4e07944d48e071d3a1e2478a4e318bde17b436e4e2d83062e52715c34f10ce1fbc3e44dfb807a00940528dfb1c2f1b4c7054dfb8042009407d8aa50e6237ea708ce07048e19346cb4e0b8e960b9417580b49bf70b1c6634d31868238ba350c6a1150d339636d8a8e9997072458b4c71807a319623f86910042125a5efc4e11cba17fa5dbc4e316d7391424c4b4b8d721d645f741b390a606cc2f88b6485af0b5c13882d291d701a471544f1809602940f5804709260b24278891d114239c2278c04b014a07ac0238493059213c45b18e7110a33a2c4d88bc089e3012c0238079025e060c2784493809613b4052807913ee2f440198017092612542c984e310a206bc097804703d60d2448988eb02fd2b86098837d068a1d646fd8e8295b33ecc4884a1f9cc21582502c06d058e0a84149498b80d20a7c5ef84548a4b049c292485b9d2a158603482c71f0111be7008e9e871b1cbc3934137983e0e3200ac069002a115208ec7a102e902960528a1f026e136408e8233104e1aa42b0885b08ba1a44237496798e21e1242dc45d0d2208cc03c84950922007c42d456189b201e4119831700962a9456b801f0b26216c2e38b630ac21d5408d87851d9e239a42dc183093a186430b8b1703562caa09bc11d143e029403c8033035e04dc4898079035e0a9402580690066011c097890b12223c0c47c8fb31082026c04984c301fa158433a8a07107904de08e8079035e287c152804b00d200cc0528967098604dc5b18a05131619c42b080fd10b6024a502cae109521a4400b847e826f012c08e8079035e287c15280690066011c097818309de04dc48589111e8623e40bb80c10125262e0198a051c82239a4b3c04b023a01e40d78a1f054a01a4019809b10b723dc32bc90d122504de0d78033026d177e18a87570c4d069e0348033008e06a407f81a71081157e42a8b4a89e305dc277c5930b2e2b62264c1bb16d509b62d1863d0499069e6328094823b287c052811d034e00f4119845d09b21aa4348826d08df012c163806d008e01e4097849116c6171c35c87550ac22edc07e811b000e07944b3426d834e012c163806d0096011c03c812f092234c424a41a780960b1c036804700f204bc01982a3052624e449e8e61119e3a2c4d4868b195a032c6658726823b012c163806d143e0294023807909e213bc08e8b63034e136456b85930b8e15846a1811b12063b8447341a78d72012c163806d014a011c03c812f00660a8c1498939127a39844678e8b158e26a4343846f195a11446728671098613242b0855f01fa1cb40498725034e216c42a85df12c2262c136865714d1047602582c700da02940238079025e047401e8233154a136456b8d31893a007c2c981d51ba2) (q (ReplayFast.packedGroup 6 0x6f42ea86d5065a22f46c7852307690cb639a8d8f0e9e0a0416f880319860b1c5db41f7830638120dec32d0076175419e864d0c9e1b545c883d51b1e22b445a88bf1b2a35340de847908e235d42908af505d607dc3058bb70fde060c00f8021009e37cc14681c3017209740b041f78baa00ec6c98b9103061b54702880109620dc468b83ab19d506f601d8b910092018c3058af504a6094442e81f303ee04040c181bc87ab147c1dac4711ae90cb619e8507065a17540c1847117110cb636a85d50a0e144c32684711c0a35f445a88bf1b023524196837106da1fbc6738d0f07570eac43f433d867a17540c18b98867b00ec6c68b991c0611c46bd850b15fe0cf41b68d1d02d230a42768e45176e034c1a38e14867b363436a85d51c0a0cb640084ed176d0c9e4a582f280c30d0c03042b98c3e211a120c06f00ca24120d8c131034a0724187837b05e6249c0a941478dbe029e032811b00de01cc01e80a708fe1a4424a84970c721402053c06500de0b1c24d811b00ca01bc07e804700ce027c09780a7028e240c55280ca828f011c0978ee1121e05dc2de81e30c8e193470440a7808e07ac161848102ed01960ab803d00561a7434b8db308fe04c424d80650dbe0ae407e8cfd008e01b405381eb0586120430440a7807a1a5c34e8db308fe126c15c80a7017233f4036811b0482049c0d8803b08da36cc50d8a0b143a051c28388e3130a16f20d8c0a70232046c0318db304aa1a8c34e803d14422854193856b0eae127419d81b10bc2168c715432784aa095c50a832d094a0a32120cdb304aa0c3c50a88bb06de286419e8a1514161e4c1d78a28814f36cc30c81c9014e09041878a21142a284c50c849d0f260eb451442b9826202cc05a81a503920a6c187837b02a6242c472890d133226144a98113083e0bcc17c85bd0b820ed41a0875711323762032c03d02ae00ac34b847f0dbe288415c86390c7a18c45078a2303ca193c03242b99d76193c4458a22846f06940d5893482af0ea46fe8051806a00940968021007a1c4405981a502ae1b7c0c182370c12246446b814b03d62a941648050846f00941d4803d0e2202cc01d8021073a078c07a82bf02ae00d405a81830dbe0a6c0d2812d046e0d24005891d12323dec46b8ead029508de01283a9007a1c4405986f5007600841ce80f5006a02d4156815703061b7c0c984770ade08dc1bc81c91cb6080211bc2d907ce1d8430c83d503b608e411b82b90f221f8c1828441072a20645bc87b91c250ae615c844116fe2dbc5bd888d11060e544088817175d0ae63b082b90f2620ac1ca8304857313d4463832719f60ae4672476790ba1ae457047118752126c01a80210dbe1c446ef8cfd03ce061c32785bd12f63d0c00583430692396c09d820111162cda388c0210dbe03f401a8025025a00f402381eb0c12247445082c313fd1b7e2c985970c1518260f5804714ae05dc0c18e14875300d40128021007a11fc35986090dea02e414d86df008e2a941d446df804a00f423f86b30c121bd405989f7006a012c6ef873102b21b7a37ac56f1322055a36fccfd01c2079c0c38b388d8f30bc6108519183918264fb803d08fe1acc3488035004218242514621921a240a304c75510ba1ae424a849709d2164c4cb89c91266228478f87cf0e450f561e283d50609181616188fa875307ac045c2c300da022c73c434f8d52275447889f4855b15bc0c9813f02ad00d601a89f71bfa0ab401a89f7093600940968021007a0d3c3ab83a90c5227cc0ab837b1292252c0598f7b1e463a1c6ef8905030e193c01d845b0b790ea62b787de869f0ab401a856f004a008401e8e150b22186430680b901660a6c09380fd09560d3c4858f030752011c5528563858e18821d4c1831bbe33f432781ab16490d3e07e81830f66054c0008003035633f455282c71d1a3ab2156c0350ade27dc24d8ef9004200f470285890076160c0c1845b055a16f44bd897d1d2a235c302813b0ec20d3c3e983a909ea18243ec883687530094096830d0646053c0a981a5035602e4059829b19fa0b1c756434f807a00d42b78e050b0627dc24d8183004200ec22d82ad0b7a25ec74a897d11ae18143b0813b121e27a414a834f094a162477c83a90f22158c39a86090f56215440183411146227414083050e9e3a4c1d58b5e8c13138c30585a1099a384c1c786db0bfd0ea63b083a9103a20dc39a889d10a6215427183530f911816012813f032602e4093893f000639ea1d4c18309ea0c34191830102a62dd41d48bac8b370d1c3ac87a88ac700d441b80210b0615bc3c487e30fea1e442b188bd02ca1a644c384988ac7381401a89f7004200ec2c1834f094e0ab4252845b030615bc77c8029004a00f45c58b991726142c28484870b46312c54d8b9f0d4a18f407d81090de60b346ee42ad806a27dc010849b1c0a00ec2c1834f08b6060c323864f0c9a381c15687d30b8225ec6f48f03008e2a941638b870a421882156c83713ee12942538583004200ec22d8e05030616242b78ef9118e219c43188690b46126434c869b0d822a3c386879700a60ab41b4834716cd0d3e01a83139d7627da0cccebb046501966ef839c806b019401a8198855f3aec05241999d7631c2032c065006a00940968021007a164c2b981991c2a381409a87570d523aec05286390b16) (ReplayFast.packedGroup 6 0x3a5401981bd090e03f419b86b308e215ec2c4878904162c7c35281a5035e025c26380910db20a4c2ff82c50c621684228826c812f025c29b829b05461cb42254337807e04bc2ea81bd0fa6126c265897b12fa3d0c46b88e71522060c244806f08e20192198c18b0c9e06a40828a9b151218c4378432f93661caa192c463049d0ade36d84c0834306841ca8487103202ea143c5890ced09ee186841f065109e62f685f30b4500fe01f8e0484ab168c3f1422380d627bc09084351c5e0dd415f829883a70a6c1f0417989da041e0368eee81ab0b242768bfc80bf118c67b824e807f1b542ea8e03037a122401d803f04fa2004258858b05020a1c13d837106e6017c2b585a30be218f4318863b110e11c4083816102f2070c09282b7053e074c06a8c550a0e315a06ac3470692385406a8e2e83a72fcc62d8169169105e6327818703ba2d7404f84aa820f221c37a871102560932072c6a916e5017e528887f00be1ce42b58178807f1b542ea803b037a1ed413c83310fde03943278477007e095c12a810708c6172c031828d05d6044417182dd0232103416382a31475041e6d98255066e0c4452e84710a0e296a02ac4c700a900fe13c85d501ca193c19887d30daa06f401d87b90f6a1ec435284890f76074c08384630b96018c67b87570fde380c01f8949137638843258223061a058423887111be60cf4206422388c61d5c3c186a9075e103201fc73903c633dc23185cb1ef622847d9803f00d6088c090864a844703f423180471be6049406380c9081a3c3416e82c30a26141c3548e1d078610ca01fc0fd19fa046401f804700da0a3406382bf04d5041e099875709120c44111837b05f225245818f7b12ae27ac08381c304a610f470383430f5e10040378e0c84470c443ab837b05f225247bd89eb1d0e33f20e9ce031cda12841858e151032068425f83950b1638e2072c3310fde09e40de87b50f721eec3d885d500761f4c24d80e5116a22fc19281d30b2a088c27683ab17460cbc69543ab875a209c1d586f30df61a921d6cb7b1a0e0cbe0c38343065d0eae1d68c8d18b62d241f88187065d088e1888d9b1a9e33b41d6822319010cbe1888de903e6112419741d389361f4c2ea81bd00761b543d887bb0f721ed413c833101ca22d445f832502661d5c1d58343075e061c2658a2317262e94512897b09da1c8438d8e951332396c2cf853f0d4e1aa431786a5125e36a436d81d2875f172c67b873900c60bac2b5864b0c7a3514092874b0b162fa4314892f00e617fa1d5cd1900be34b427685cb0e721c8406f8c9c864b39b42508307064a0f545c98d9b1a9e061c41383af075a1d045eb8c81056e070a072c279037a1ed43dd87b10baa380c244803b0fa6126c1d584a106160ed407283d589da29f44f78939121e16ea072cd191b3a365c70a81690e2e06846118cc50c7a108c10380e4875709e40de87b500760eac1dacb93173e1c545d243ab866209e40de87b50baa1f4c24d81870eae16ec4bd897d1332237c19e840d06221d4c3c08e0713a50cf63ab86a913aa1df423189d2866309e40de87b50f761ec436a85d500761f4c24d864d0eda27ec140837106e604cc2dd897b1e861d3c39a8b9f1b2e36ec6938331030e05b427688591b8e0932198cb9f19ea061c1888cf684f306f42ea8631042e17540de86310c8e1ed43dc87bb0f62380c24487d30936230413c859f067a162c33c823d0486058423b830d0b760cc44bd87570266266417b82f90686176a19ec47102ae162c1da4279837a18c43dc85d51c0609e4012833d0cda0eac1dac029117a22dc0de86310c8e1ee43d885d50fa6126c1da84730d4a12dc2738968876b0ed435484c705461cc475186ea876b3be44b486db0e090cf609c8025030e19e42f385e50c1e1fec082892d12d109e60de86310baa222c46081bd0c8e1ed43dd87b10baa1f4c24d827904920cf467b432f8eae04cc197433d98fe16ec183897b0eae04cc7408999065f0be43a985da84f319b446088b70fde06f431886470f721eec3d886d50baa380c3e9849b03c60cb40b0856b061a16ec2388477094e25ec4be8e9513323c0c46f83310eae04cc17b827906860cbc0f9826b00da13b402382bf01a10cc670a830b1c26068440c84bf0bfd09e613c830d0eae04cc19b82f70f060d0c35482ab1b510cbe146831b04ba1b24197432d8de208e20dec03b0daa175419e81bd09360cb42768bb706621cd450b885505021d3c6d7863510de179c33b43318baa1b5403184ed1c8a126436086990d222edc0de88b7118222bc45e83311ab236bc5ce8db50e621c643838cd101be061c616824302d22f8469283af06da263a198c8bd118222dc03186d50e2a1c8442e8dad1aaa2e6c66682cb01be30ac0b482151a3e090c1b684b1083a2f7414683af06620f7a196c647065a22dc45788bd1b2a363c38b873119860b741da804f05a239121dacef901fa126434c87050e0e130c5f4829b0a5e25bc74a8ead1a010cf619e83b50d6606f42ea86d509da39145db84990d320f5450b88b7117a11c438287311602142c6be43d585021fd43a7873510aa2c046d7850b0a0635f21dac33d037a191c2ea86d50fa6126c2768bb7100209f41b888b7117a16ec3aa86b912f6260414a87a30e2a33c46d68a7f0ef61a3a19ec33d15e90eae0e18458867b)))) (q (q (ReplayFast.packedGroup 6 0x58c4fb42b18ce619bc04e80710d5206843aa86b910ba3c7c4d58ee117ca0e8c006834916c106f670081bd13ed0a1e01c86a90dce1bac413829b1bde02c2051c01b0a0901c632386730cde01c404e80a317c9072e0238a568147040c0f48181008e08c40e58928813b174404e866e80e317443378071013b13a4276804a80e319cc21f80a3050e2f9415888ab116e20bc2e886610ce619a401e815708fe1a4434a86970aea171c3e38071013a01bc06e80b307b202d2038c1e900e217fc039802b008a082c05c83d70792253c40f407180e2070405c802b008a082a158c4c317ca0a1c339843f01463804455881d0ba219bc72e82b100960b0c06789031dc22c1c0c083f1172d0c6e39886e70eba14ca158c6610cde1404354866f0e621b9c0d0899b0d7221740c48722850f19cc21f80a31c0222ac2e886610cde19a41438be5098e041421f843d00660ac418d8337067a038407183ff07b20a8c62683ed17e10cf62638aa115e60f241ec83ef05462aca19bc10503d2048c55689df03222a8218dc1050096048c57442b1820a139c2fd84b500f6012c0918aa2850f19cc0d48be484970df411dc757062a04c417c420b8536022a051c6730ba219bc32380a3037a01bc72281a10d721d5442e89f70d521cc478f89ab136226a47e388ed121a0bd448f82471b9a1a4434e820b0476092c1a487a484971ddc2888e4f044a14ca11dc7310a221b9a105c0390f3600ac1be8a2e837b04140d0875510ba06f410589ab136226a447682f5158e39841238dcd0d221a6411d872d0a66130c6ed870d005a010414d8eb884770b1411d42478d72299a11dc6910d32229c383420b978206820dec731098e11ec29941a18b3a2eda051c6730cde191c08182c9019e3c0c4b780a303421cc426385328343048c16481e9020613c44b682d71555028e33786730592033c1fd89b31e0625bc081864701461cc4394853315ba214c28887ed0b3a0682051c6610cde13c4051866f0ce60b2406783fb1366240c770843f0cc213c40938501089612f439686290e520fc458341a18d221a543e340df9df21c12069c4a10636207a062c2e30212131c22540a7814e2e7c2838b94814f147c71f403f9c0e146a013c5d5037a00ec01f83370016009c05380c50fc611c40c184890fa6126c2bd85890f221e242e085a312f617c431e899904a2092c2318e0703be044c03281570342207a062c5d5037a00ec01f83370016009c053812f03061f4c24d85a912f625f424e8f4311ae1864125825303c6118c0bb83170731029e0c1864d17262a6c28584711715009e2ea803f00160cdc0c181bd0fa6126c32386310b8625ec4be8f4311ae009c01980a7042e04bc0c1866d118209240f18177008e034c24e87e2814f04bc0c18420804f00fc2ea818309361f4c32385c312f63d0c0de86310daa002c19b812f0912029c120804702ee078c06282490c2619dc4578026818b23041b9876d050d029e2ea803d007e060c24d87d30c8e170c4bd8e951e8606f4318800b066e04bc244803b1cb222bc46080271c4e01bc0f1832d01ea05dc05882bf0012399a013ce951e8604bc023817b02ee0d040f181eb0a55002e19b803f0baa060c36a81bd091200ec3e9849b01fa018c00580c505ba049405380a909862fa401386470b86260478884ed0a5d009e023812f03061f4c06f802703c607ac70440df8c9a1d4439d8b9e818b011c09781830fa6037c32685c312f63d0c0bd81770682078c0f5820b16a603145c9420b8c62091c33b8e2f0bce21bc3da40df81fa060c3e980df0416191c45785c3130213b4788853516a21c5c5cb420b8306082c0f58a6c841704bc0c187d31c0e09340d2820b006638dc2d4420b830602a405340df808e04bc0c187d303c6009e0bb8f4312f616a2005c5d5007e018c0de86d5090e0cdc0c184890076126c67e81110066009c1d6897b12fa3d0c74a88d701be03ec0f181f3047a08ec069800b0f6a0d0c19e864d04161ecc186831705610cf65a98b7b07ea2e9206fc49b0daa17540de803b007e0cdc03183ad12fa235c67e8033022204bc0c180df06e2052c06f8cfd0306069419e8631042d0cf6769837306790eae318828686e325ec4cc87d3075606bc04b866d093a1acc3f187f506e20c3420f8322875b1f4c2d443ab806604bc0c18e36867b3b4c19e864d142e2cdc59287bb0f6a06bc5b48ba507fa114219ec097117e2c945908513164d0ac607d81e301a6002c3d887bb0fde229413583051da2006c1468c6f0562097a105c20b0c9a060c3e987e3067a03ec0f980d306923b744e683aa867b191c67e803301be0cf21b8ce95052a0dc41a483ab90ba1e9a1b8c2bf059a01ac146829300860a6c12f420b8fa623944c285a881a7078c0f983490015009e01f833719fa00cc0de85d501fa060c24d80670032034c03a8077004e191c326820b0d66025c1b8891111ca23e44c280950986173a04bc1a5035e025a1b8ccfd00660cf619e81af163d0cf60198463049a09b60d28b1e841704bc0c187d30b5225f446b87b302960c5c0d2809788c60932013c027004a019c01f8033066e04bc2ea8183037a1f4c24d85c312fa235c04b87b302960c5c0d2820b04fa12c42318a85049a15c44c3420b804e00943dd83c0812f00fc2ea818309361f4c2e1897d11ae260447c8f1112f6) (q (ReplayFast.packedGroup 6 0x1a4424b8491003e18cc33e8242832318cc280416585be1d3c13b82d08287070c05941418e6a36842a58cc8812312b404840c3803e02d2048c091028210ec0ec843f0ce22f9415a85811df203fc0d48033018621ec384409180821cbc0a081430122076421f865f0ce201042e985c702ca064454e821504422abc2ae8aa6832308a410c82c716722d545d3842f110a2eaa0b2cae316fa084c1638c15196210bc2148d6310aa1f2a0aec78b1d0d050e2ac85490149024621f8671012203fc0e24091808219c421f814103b210ec0b284170836065c048815d0cce0b1c0a1869b0d3e1a54106875b01f221541bd8ca8828710fc0cb82c7008219c40a081d90876059420b841b0122057420986670cbe064442a8ca906f6050c1854191882e05740ff85fd0bee17ec09b819114920dec0d58bbe838b0104338843f0282076421d8165082e106c0cb809102ba197c1638ac315a60dec42a813703fd02460e2821f07a60f4405b80ff058e02dc54f8ab101222b2210fc44b024e0b1c07f8ad110fa2b4a0e2c1c50896049c16380ff159d07161e983d1016e03fc5778aa701222afa0cbc43f058e0104397814102ca105c0ec843f0cbe19c45678b55043e15745e24165828210ec0ec843f0ce201040cb82bf083210440b281c50d522084397827300da12e402e829b016e37bc1e983cd1b8633e442a846884e720844248c37161a084c5d441c5832e0b6c21f81c505a1083634a87050e12203442283d0838b05940cb82db0282104420c843b03b219c4020827704e6099423582ef038a1a5438283d10e110716020819705b619c4139846b04ca09dc0b281410822106421d81d9087e07143e488550faa2c4c61d80ff041a049c5f683d308950bbe21f867100821a7c0e287c910aa1f540f28c3a838b01042e687fd1db505960cb82db028210ec0ec843f0ce201040e286af05a209cc235883502aa05941e5869f0ba61e5a0e2c141032e0b6c208841900821cbc0a081d9087e19c4168826503ca30e442a875b1cd1065e0a081d9087e19c402082c7032e1cbc5678c0304262d520cbc43f058e0cfc0a081d90ce201040cb81c5082a0bbc42a87e703ca300c4408c0485df079460441c58d5e10fc03682c7028210ec0ec86670cbe19c40e282ef05260a6c0aa844b0e120dec418869f0db6014c18542ef887e19c449e8e8b03ca10fc03682c7028212b4052804709d203420e2c2c703ca2fd20cbc1410876076421f86670ce201041ba840b1d0e3a544a88197077a05520cbc6af032e0594225869f038a0dbc3fb8796832f0dd421e881d106211ec24083b7053e02dc0cb81db05de232a240c1a5035a02da23dc43d05360edc0d58586867f10fc163814103b210fc33386710082079419f447990421cbc66b443b8a9a14ec052433f955603fc601872f09ba0cfc23c80b707a6211440588110db22034604843b17ea1d941bd835288f3049c42281c5101620441b5843a867f301c2258823024d07662ab85470149050621f865f0ce2010416481e908f2050443a85fd1016076423d833f180e20842408aab01fe0f0a240c5590a9213c223dc1d903d2110c1648480828301043388141087d11e60208671087e11ec0a0c14108f111ee2c3843f0ce207a402084430592197c43a85fd03b211ec240c2d717ed11ee0f482c9067e0604597447983d2216422182c91836302419fc33f05b609cc16a447786fa0c8a1cdc829073511ce152883c88df153429d804a879f155c2a3804a877f0f3c1df881e871304ec1c4446d902e21d2234c30d062e0c5470c4449901621d221fc5d1084713e4025442180d61076019812f0469100630784e687ff07cc54a43f589b2055a1f8cf7b11fd0fbe34b802a848702e412180b487b31d543a243d582660d1c0bf43c38ba227da0cec19d040d0eee19b85fe876b131c6ed43af9aae27a21d6c6e70dd2130c14d82a1039202e20afc34102bd0e8e77c870886e3307c76d433f85b611a219cc7e71b910cde1c284c8856301b440341d7867205da0cac13105ee0bec187837500fa10da038c6a90b0500c601888e68083160c03886610cde19cc33481bd1bfa02945f28041062e06ac2e382b10a0206847228dcd0d3a06040eb85d31c9e242c19b81db032a064c01543378d722c8c5068b290a7e1e743ba8b2d11562caa0ebc1ab062e00dc01e8043020a075c58c8a8919360cfa158c6730cd219840388be5008206ac6fe80a50bf613f40ed818103fe079458a40418cde19840388dfd014a010434c84bb05610106334866f0cc201c42c18be51bfa02940de8673066e0dc434884e3091e0e8c2808041000b1adc34e8181075a27dc01e806f0d5200ac0298315068e00121d6c181025e139c035847d1c510106337867308fe00f4020810500d604bc0c08a93098e11ba1d1c0711bfa02941b886910cd219bc5f286730bf613f425a810308fe00f4020807b024606045444371866e19bc330807117ca37f405286730302171c6e68499020607942808017003e01242fd85f3096a14140ff873116722a2c6f98158867b16742c9812f062a0d1c0b1894b0ef205ec0008626866f19bc33080711bfa02942fc8303056314042e38dcc837b1d543ab859d0775058e099841f05ee138c2ce815a80e301c42c1409d8ba2012a038c2b10c8e19cc33785d1013a01c45f281bd062e) (ReplayFast.packedGroup 6 0x104c55e40d3813e00ec005873115f22bdc3a383f311520b9457e8ab90dca11c4574409f8076002c39880d309da027a069c03b00161cc472280d300de116c07a8027031e2c2c2db8a9c81a7193c01d800b0e62034c0c780591bfd034e263826480b3002c1f9818f05ca0a8c1628ab080a300ec005849b0e621aa46fe8051098e06d472280d30e8e0fcc174818f05ca03dc07a806705461bac02c899b13463a5417a829705260fac11681f30c9e14da069c051098e002c39880d304cb11c457740d380a20a8c02882650a2a06d472284c71bfa1aa401d87310dd6267c48780d308b6126c46440d38d52014426387310dd6267c487899b1d2a099428a81b51c8a37f401d849b08b61bb42dd87d708e212942538a7318f2034c48d875713dd034e38f871b197e362432c82d910ce105c06983431a25099602884c700761cc41de81b500a200ec00583f3031e0b941518c4315720b1411641b580a200ec005873109da040404fcaf9031e0b1c56540518076002c028806f09da0b1c04f83f3031e0b945658c4302060a840e48471016d027e238805100de0b1c276803b0e62331c16b806700162be408182ef003e00f46fe86a9132a3a542c2899b1366015c39481c910a602dc22d829b004e31cc374881d1189014601e8dfd0076002c398809f1c8a076407a818f036a0974238805114e203aa12ec03d0986142c0ab8a0901d506d601d809f0016391407a818f007a1cc453a802b08e2055a0c7c2df07e5027e01d84ed013e051e276803d1bfa00ec0058731098602cc0ac8af9020638b40e1409f88e21cc40ac8d7680af1aa44138b448017015c276818f01fa126c398803b00da0b1c66382dd05a20984205800b0a6225bc78180cd02e2032a005c05709da00ec0c78731058e331c16e82d104c2102c02782650932164c0058d9f06c6018c094812505ae29d426184c5006a37f401e802b1c22028404f8d5119062f6414e82a1088e259440481b50306051a0f6c81d1caa20e20c7c2eb07e5015e2388731031e131c02b82e305d610420c7ce45031e04241f9806f19fa1cc401a803d00561a746fe8b6b0c9e0dbc540418f82120fcc0378731007a055c722802b058a095c1678a54831b00f40ab802a80af03f439884c70546063415f8d010066015c3548e04831b131c1f9873100c604ac1518c79007635dc2758cbf083207cc61082c1057a0aec228825d1a9633a41b2844712c2103c0f6818f031a35041e28bd288331cc41628cbe882f1f145db441583062e32208c2a318f1102e398840b05c60bac62e841105460422208c4ed0076346a205c0630e620fcc01d8d1b09da102c095841088272494020441180de39145328dfd007a193c0158d2702ae183c05483930d022f3431a86310c6e396c6998d1f181e1e741078d2f11823422205c731022233f41f984c708e2344a1f9c6d30e950f46276839087971abc19186be878700cc56a43bd88e235da1dbc91d02ed0ebe584889b161d0e4e33c804087230b2476080cc86df18c4445433f8092128a177c6a91c0e1144410873b13f1034e60f8e4d06aa034a15acc1f103d09ee3e987db0cea276a139c3910bfa0e4a124c1eb13fa1eba121c3751f720e0a114cebb00f1088630e84e70385087e46f8b03061a09ec20f86a90fae1d5460588270efd086641c83de842b165c1a48ea0842714842de420d9bfa27da0ecce45168d065e2748492813b1ae442e82c90e55024603686848083160c04e804101221cd4323819707861aa441087550faa0ebc0ec41df8da61d3a0cbc197034102760cb81a10082065c2e8804b0c6602440ef84c70c1a19f42e385d31bb6006400b8583013a1cd43ea8bb1058a07cc1f9821483bf160c020819703421ae42e8804b03be164c2cc848b0abe08320efc197034201042e8804b0c6602740488be50426077c16281f283bf065c0d080410faa010404881970ba2012c31981a11b9a2f94109866b025e00cc35e8e4509d2027439a85d30aea08541f9874f071601d406b8555058a092456d81a503be26ac1c3890d02a20c343a382e507b60f7210acdab174e05ac61a421390aa19f40d485e70c26183c4378bd4841b01040cb81a110aa1ae472285d1009618cc274809d057e024439a8647058a2b6c4d589b111da0bd463b85330d5e03f4082866b03e603c452f86b083b321543ea889c813b01ac0ec8293053e0a8c14d8299032e0104048873503421ae442a87251356062447689e5013a18cc01d8ef90b06215435c83750e6a191c3aa87d518ee1e9444e88a30b260d041f4881d087a37341f086990d7a184c383874f0cfa0b2c0f98430813b065c04e41d9832e16144d981d909d202720ecc1970082024456d81a0832f024402084ed0ba20b1c03681971df207644f68017041a0a4c2c289b315b6128a106c1971df217440ec84c30ba602444f680170b060b1c020829b09e218cc0c884a30bf21b6c42a886f0faa1c240b28cda83b3065c1e1809102020b1c27680410e6a191c299896f03123c0c56d88eb038b0114251419780da0b1c04884ed032e040426382a309aa000407941978ba20244229806d058e010439a858300e2208402e829b032e03f408181c9016e02342618e5d0dce06444cd81891639065e03682c70082024439a85d100e2160c410805d053600f42bf84ed0c8e0c6c26185110b8e))) (q (ReplayFast.packedGroup 6 0x64428085e10bd618e4320859109321b1c00f804903ca04620a1c00b0a221ad435686950d22130c26383a9007a18440a38007000a1cc42f685fb0bca17cc25e859103f6012424681190c9e07940ff8679185d04660e180b302320a346de8e2b068e05842cb83691a3d01c60038005001603f4080810302b617942f984b5097a01c4308803d0b22050a0adc1031c0e03f4003800503221404320888680e3040c08080fd000e002c39884b5097a35ac65f80bf007a01c461082390165056600384b5097a05620a3c2d7023b0b240038731023a07ac0c78c02823b0b2400384e9028e1ae404e885d013e26a452c8e9d023a38120a3c7470592001c002800b03d6051c246815b031f190410385fb0a01056e5ff8bf90b5a169c60288bd1801051e0f582c9000e002c30586390a0217ec25a84bd040e07ec5fd411d8592001c27480050e62070435b86b9019a051c39489b11d160472066c2c90b2603340238183025e07ac6e5414790a600140c1812f023a240c77085ab06820d0c1b8411d83d6011c003811789d239e2086c1eb02ed0336274848d0c7214040238183096a12f44758064813f18fc43c85f90a01001e002800b09de012c27680a500f2011c0c1812f03d6075a002c00b000e2d8c04f811d17ca00140068147013e084428086410082033422881c90499033600282c70986001c2ce84e30422140431f833909da040c0f28117019a056c480891f0fc1027e00380050b3a138c10885010c7e0ce427680410016027c4cd810d09861f840c785d8821b04340028007094607ac10885010c82007c020800b0e620564363410d800a001c25181eb059208442808641008a13b4263806902022f940068033146e04bc0864211800a001c251801f067e010400587310bda17ec25a811d03d6081c3638159098e04046f98aac823b00140a380070946007c1638017001611fc35a8be50b06013c01084ed00821cc4711805902b204741088cd30a3232e2108c2d105ba163a08ec315197e33a416882810675016639884c70239004e31f8641086d003625a8a610a01001e02c86b9028e001427680410e6201b4163870f136226a47458e610ac2160c74e8013001a001c06889d703c603f408184510392093a0e0c73109da011c0dec1eb120d045e276810303ca045c5834059800a051c2768731059207ac04e885d069226cc1c8895d01fa04040818407087a01620c7c7d30fda1ae404e885d06921d5430d89aa828f0014067c00b08a5027e00282c909da002c39881891e062b743e180cf0b3a314a038c73102b22bbc2938d82800b3914038806b0546002c025800501ae07ec07180e109d21cc404f4071831e0b14005804b000a035c0fd80e101fa13a4020807119fa06f40a3858317ca070411680a9030228441088a0c845b1cc40ac8a72838303f45378a39063602a44138a3300fa083c53441bd8016012c27487310ca614cc4b7818912ea06820a3c1c100e2051c4cd853f031e0b140de858283830014084800b00e2063c162804b01ae07ec0a384e90e621bac373829b0542207403e822d10a6219c46c89ab0382246a116c041118e3c343fc874a838301f40de875906460e0c1ee418f8016012c00280d703f6038c07080fd028e13a4398818f023a26ac4d889a900e233f448682f5123e14cc37386530382246c2c18e9d0fda1d5c3b9876f180a1e6c1088e4e838328d45278211015228b2002c00b028e012c2748731000a0afc07481fb023a01c40c789ab1352243448f86eb05360a840d08583007a0a1c74e80b1000e271a0c7c00b009613a43988727028f1ae40d0411d854601ac1498e950b0a266c4d98bb8800b01c4005804b028e03c4320873103f6047411686eb0dce0a6c15182a1103a160c01e82870fc202c40e481c1040200f42c1857f009619040d0807d0302063c01580050bea218c1c3813f07ba0bfc21940058eaa012c25a8bdf0ae600146e6422d8b061aa4375829b054600f44ee411d828e047407841fb8986131c288803d07520fba08ec07113360624005804b09d2068435c88d917822f944cd8f43023a003418c853e823b04bc0f9818103c604744d3418f83421a746d98b6b0eb20cf42c141478016012c274873100ce039c03784c70546027e03886eb0342020e15184c71336268c0c48e95158e25d446c8bc1052e214c1ba843700fa2674703400b801637f202cc04100a30724129400b88e2020c02c809f020200f40c7810309da014401d800b0e6235dc0a38521003e365c1638995198e161416b82d113661b04130870f09320eac6ec408380b2027c080818f020613b401d800b0e6211c41638cc705b2020c64141b580da0b1c1498a0505360724058418f813e13b401d818f036a0b1c2388cbc836b0fcc1728059013e04040c7810309da00ec00584c3016e072416382a11885027e02c803b0016391404f83f3031e0b9407a806f00ee131c11682a3058a310462184010a2a311204fc05900761cc404f85210a2a0ef204fc03b0e6207ec6cb809f098e06d204fc03b00160764037809e83f7016428581b580a21cc423880d3882a381204fc637065a00f422c40598076002c398809f01a613b47228059160a06d41ce80f504ca131c12e41b580de01dc263840115dd0166722803b00160fcc0c782e501ee03d403784c700b20a8c0f981fb156e) (q (ReplayFast.packedGroup 6 0x4142998971123e3d32041ce45000a1b7c0058e050232033c3988a7d01061ae43eb8bcb0b3601f44e489c31f66087c70d408394fa001c002864f0016391408c80cf09fa13fc5db859f010620740998e050eae01bc354800709d21cc407380fd01c2038c299896f12e2266448f8e210dd6219c03e8e2f06820a6c10240e79c0a1d5c7018731020e02c44cd82a913323884433807d1e1a231c368874a810738143ab806f000a193c3548e03000e13a439886e70636266c07e89990d8a02c4710807d01062f9c1128d5c81071384037882f078e17fc6e781f90345017e0418cf700bd020e006800b1c0a1aa47018e4502321cc441386e7028634444cd8e951c8a001c2748e1500ce039c074808313dd017e006803f0286001c067805f001638143548e031c8a046427e84ff000a1cc415186eb13363a544cc86f70d221a5c5b5802b027204f441f882f1b9d017e06b80e700bd04f62318e1500561d5c09685a3027a07cc43386490682088a09ec12d02be28bc17b8375085900fe306800b001a391408c800709fa13fc2748731007e380c70286a9027a29f470a806701ce03a402c82a30afa0b1437580831cf904f6005803f1c0a1d5c3548e03000e003427f8393019e04f44598e45023213f4398814309ce11fc356874b05ca0b7c1518c7d0dd63104521899f0e3a246a0a1c00d0286241201fc007001a13fc1c9813d000a051c0b58bb703fe1274002800d19fa060c27180cf027a22a445e88b311a2075c1a081b1007d07fe002800d027a05ac0c18bb70b3e138c0a3800709fe0e4c06788a9117a22cc00584fd09d21cc4273803303fe07cc24e86b30eb6234423f87971c560d0400d801900860c3419a8627066e1a242ff897711d107fe0c183430bbe075e359875b11a2278c3cb416b828e001c27f8393019e230c45e88b30c8e002c722811909fa001435c875902d61acc0eb84e708fe00640ff885d0ece35b42d68d8a83ff002c08c800709d21cc40f9897701e238bc07e83410a6606547e3897283af1d6435c8131019e001c72284e90e6201bc67e81d703e603c415f872713563f1c4f881c9007d075e09889a1000d05ae3ac86b90262001c27480050e621aa43eb831504b226d44dd818913323ecc39382f902b70a3c3754147819e230c45488bd1166002c7228119000e13f40028db3028e056c0b5840100de00f4300416b8fae12742cb8d7e82b7033c45988bd1152230c0a3800709fe002c7228119000a1acc27a857b02b611f40b541c186ea31320b5c6df0306168c5c4415b8ec21acc6d9800709fa13fc7228005001611fc200806f06b600ac2d183011b9a1a6440d41479b66002c7228119000e13f40028bb709c6167c60f87c9028e1acc27a832305fe0bf40ad847f00561004037415b830611f45b88b8f07422dda0a3c591000904f600680cf000e13f427f8e45000a1cc406984130c1e1004037803d027a2edc271859f0286051c6d9802b00a616440acc8610d661f8c41588d105fe13d20a3c183007a01bc2c886b30eb6289c01586a5027e17f436e4143801a33f400384fd00de002c7228119019e1cc4702822114fa041c3ab899b1332388401f413d801a001c27f80d3082613f42008cfd00de002c7228119000a1cc435c86df027a381453e81070eaa1f5c1a38c30827b1b7c01e806f0306051c6d9802b027a050a0a3c183068e1a842bd81438b462e6a083c2871c09034e0058e45023200143988d6b020e034a08cc4c700de07ea083c00709fe033c3068393000a002c39881071c0615f423f869116d6168c5c685b91b0a22dc3dd8d871a26209c0af816903e63082083c49d176e165c6be40cf800e13fc0028217000a1d1c32687310566001432687310e8e001c41080cf0c2e36e2067ca810fb620846db8db904fa211c4248bb709c61ed43b18811101e1eec6dd86a510b21ab43b6844f1baa03bc219400d800e00140058731001a1d1c32680131ae201c42808639038101c6002864d0e8e001c00587310bf2179425a8d830c2220844238db8802718cc29c8190801b001c274800500161cc4038800d0c8e18cc0c885e50be612d425e839302b205842638533143e25c2006c071028e001c00686e30026140431c8641020e001400580cf0e961b345d8847e819f0bac4434013800a004c0ac84c70202033c3a582eb058e2b22067c10105161b446f98af10b662bb2009c00b02b2131c0808ae705d6033c092400d80e2051c00384b5001a14043208119020e1b8c009410787620012067c28b0e95004e00386410c7e004c717834106ea011c00384e9000a2d6c48e8947019e072436581068233001c25a85010c8218fc31c8071028e00142cb84e308ae1bbc09983b10dc61d5c320863f002638bc1ba83410a1d01c6003800b0e62046403881430a0218e4320815b1ade30740b58b8482b7001c08c8071028614043988005032218e40ad81c19b4a16bc5cf415b800a1cc42da85a71735050e003800500161cc42f685e50be612d425e814302b6058607e8101007a11fc05986b30b22070a0adc731000e12d42ad8aee80e3046400387310dc201c20a1c64f0cf2360a038c14700e2001c00287310322140432081430c9e07946174143808e13a4703801306ea041e16381068233051c003800500161cc426184c70c2200f428883a90d221a5435686b50286) (ReplayFast.packedGroup 6 0xb5c08e8d3f1a76317c447829f1a7a1374085880b09f621d208ec44110b2313c2368d63017a223c14f8d6902331374408817d016d041e1bc8441058a216465b8ca101d3313c23640e780821a042f0867e81c3396402040db8a06010206bc5d50acd034e2568b62819f135c1d140af85b62742055c11f08be0bb2054cd6705b6336a04cc28505021f6c3b68dc11b7e336c44d82db1acd01c603882dd05b60b7c1d78ae480e3335456982eb05ce336444d8cb680bf0a14140876d0fb62c4c16e8cda80b3112c1e480b680af14ec2a684f080a3205c757403f89ba004e2b4803b0ac900360238e468017090c18540078cee0102002c005000e003402786c1093218e4005826b0026140408e827906ad004e006804f0d82002c1358007093218e4009827104ee1d2c002803f0c1a0e4c02b82570e6213f4069840100de00f467e802b01e215cc11f81ef0b4617fc67d87bb06aa231409f882b105e3444143400b8026003413882770e96001401f860d00ae001c360804f093218e412b800b0e62098402884fd01a603a407782cd080200f401585730b460164607834314fa014c2c8813880b3016402f85ff19f61d8c3e48d3311820fdc684405f833e04ec1be8d0280b30d0c1fe816900a621845d54051872614042f984b5097a344c0b08aef047a30840b48b8c807f1cc402b800709d2017c02c80fd0a6625c448f896f1332003402786c1000a09c413a825704ee1d2c24c8639007e0144071826b0682334c06b81f11c0a380c70a86a90eae04cc0ad82fa80b300340278005007e1cc4003827104ee1d2c360849900ae09d412b863900a2016427e861509ce01bc02f801303e22a647028a7d020e3444444405f8e620014006827104ee1d2c01f85270b6a2a74002803f0c9e1cc4003800d04e209dc3a5804f0d82126402b827504ae18e4028805909fa100c67e40599b0616d45c640518a0212d425e8d830a4e2bbc092871101b5004e003800d0d82013c24c8639000a033c280801300e100fe02b8007001a1b0402784990c7209c413b874b000a002c3988d6b00a2396401f4057800e0034360804f093218e400581fb0bae0462028c007001a09c413b874b00161cc46b584b50806003413882770e96002c3988d6b000e1b0402784990c7212d4280800500ae014453e4057800e0034360804f093218e413882770e96002c3988d6b096a140403784e9000a015c32384130a5a33f44b8891f00a2041a02bc007001a1b0402784990c7209c413b874b00161cc46b584b50a0201bc12b80051ae2138401e864f005633f42b985a300a238146e7810710c23444231882f1e1901460c18b84807f001400587310e8e19346b8400d800e001400680cf007e017c02b8059013203bc028807d0156118a028c00701de001406780a90156001c07080508157193c0c582c516a502a6070803d00de13f427f8e4503e607e4327818b0dbe01945118a9b16f61384015822501ce2c9204cc05f000a002c006803f00b201bc02b8e450232033c00384ff09d21cc404c80fd01c633f4327818b0a6601944b7897312e225e405480ab03122664486891f126207b409e83e507c20c340a98143058a23a41c2838317be02bc0a3c59f176d050e600820f195d04f6002818b0c9e10f403e81e70461026602f8005001a00fc02c806f00ae391406780f10132193c09e807d08c20b3a09ec0990316217a04cc1c90649016602b805f007e003402c80cf034a06a42318007000a026407084828133033c04bc1a9012d016602f803300ae003472280050132060c0a18059025e052a02cc00b0232001c274891111f204f407882bf00b104f6033813c82870014006805f030600cc0058e450232078c36f812f0296242c4888f4311f205dc004813d8546026a057c00709d21cc435c875911b21c9c429885d057e34c40ca40998016391408c800709d21cc407e8099028614ca04cc0fd0016391408c80af122223e404c40af8016391408c80fd000e02bc098803309d20014398813d0a62050e4b888f501330a8c04c413d8b6a052a057c7310546026447b88fd121a269405786eb0d520c8a057c033000e13a40028731013223cc47e8e9512f2269463785310dd616d4354814b0ec204b440f405780be015c0d782a5006600340058e450232001c27e8083015e0c5c35986f7003607045dd40af835e0a94019800b1c8a0464719891111f22762041c1af006604c418788d302a1015e02f80050016003401f803d00de033c00384fd09fe3914398818300ca13840418cfd027a050c0d281b9015e015c2bd85ff054215ec36f81470b66149c56082551575051e2bd86df148231d4015848b0b460ab40ac4143827a00340028e45007e017c037803d03060194270808319fa002c39880b104fe050c54e8527170904f600680051c8a00fc02f806f007a060c03284e1010633f40678007027a02c4002873104fe07c40a1c2e50e9504f6722806f0306019427086df007a13f427f80af027a00ac1508a44827b06e40734057862e015c56c81528273138c0ac40e7973215ac37a82ad0916168c0ac85fe8107060c32781ab14462c94015819303b5017e006803f0016391408c800709d200143988e050d52017c3278083104e1b9c18d81051a2229f2041c00b1c0a1aa4722811901ce37bc04140e7800a193c00384e90e62))))) (q (q (q (ReplayFast.packedGroup 6 0xfc397805100be0b8c17282d900e2110402c82a908da21d41628145194a205440586b706fa11e405d407180be0b6417082e5007e1cbc1628cb080bf014401f80050e5e017c038807b0c8618fc04c82c9022a03da04cc09905ce0ba42698c02813332c45fb8cab05d603dc0608ac480f701c402f8051007e1cbc23688750bfa202c16280a900f6026441080ab05d20f7423b8ca0815708040f38c028133026465a40a9807e1cbc083882501330ba466b407b88be0f8461f82a3039101c602f8051007e001421e8443023e026402c846d10ea205440582c50546051461e80ab188d0166221843d0bde190c31a863f049e03dc16480711132224c0f58c0700b23012038c0f7159a30040608cc480bf014416e82db00f6110c220807100f61104221803f00a20b7416d82df00be069467b8033015211b443a881510161cbc151814518c2323c055c6b706fa208405d40a985be0b7400286350c7e27042b2407b807e014416e82db05be017c39782a318d9017e397809915c6017c05481c900f6358441080ab08da34ec23b83dc8157190c31a8c150436356a03dc07b1016356c43a821b0c863052054c8251ac2202c30f884c80bf02646368bcf011a02a4236805f074a34ea054c6430c6a18fc60a824f03d22d1a04cc4430882015c038c05f0c8618d4127405f88da21d440583e080a3216401f872f00a2017c16e82db05b20b7c6c48b0f1922358c0448057016d017e0288859007e001439780710132017c05b805701520b2466c82e9196d02a60378de68133216401f872f05ca02161628cd880bf017c01f872f000a216403882c5189202245694071822a0bac1648cd880bf014442c82c51981016615c878c80af110c22081c880a30b1442c803f000a1cbc140827100a2336417485530a9e14f465b8cd51132224c66d8cdd00ae2d8c1ae8349193d015e14282810eda1e32028c859007e001439782dd05b60b6416f8b0f1922358c221805108de14ec6d08057018230e202bc23917d6021426c405190b20b6c01f872f05be358c220844305b2324415182d703923b4a01fc27110b20b1401f873500a2016402b805f05ba0b6c16f82d710ee110c0fa8c3907da13fc39a82c51cb607642a18adc80bf2164162803f00a2016402b8735050a09c466c838b0dfa21dc66e889319aa18cc31b805e80b3014404c803f0e6a0b1442c828504e201c46248cd919820e2c175810710ee0164569407180a2026401f873510b209c416e82db05be2c3c43b8d891922110c22080890a49015e14287350152050407080710076015c29380aa815302a407080710a2a02ae6dd82df19a902a605482dd05be2c3c2858d888153336466082eb0a162b4a02bccbb05be35ca028c09900a2015c02d887510163be43864099850a0a0c1408271131e0b8416c810680af21c401f82c50c8618d431f805700bf026401f4051807e0144321863f00be026616f82eb01ee07ac06a405f80a218fc321803f01b621c4162805781ae1cd46698c03198e194c26984ed0221014601f80db08da016c43a880b00a2015c16c8ef90e0d015e01f8735058a32946698cd706f2194c449845f1961014643a881300b621c416f86f90366138c352403f8e8600fc02080510556015c31a887500f6179c225867b08de0b5c0554057807e015c02882ab007e01043a182c510b20a14140815500be1db43ed80fd1926362c05480598112110c2924051807e1d0c42c844106f2016416e82db05b20b5c237844b00a20a7c05b807b1a7e20440be407b8c6a1122028c0bd00a2317a02cc379007e0b1442c810705c20b9c2328663048a119c14f8c3d08da312201fc743058a216404c82db05c20b9c01f807119aa312466c888f19ba01641bc829f023232a202cc2db08be0f4c1138bc8807f026417382e105b61d0c162803f08be0164067807b06fa03a4622405988da0164321863f01ee03fc0f48aaa80f7026401f845f10e20b9c17082db0e860b14067837d183e03a456680af09b61374042807b178503a64388c1f0ca203a422584db09ba03ac03dc3cd0d9e207c03d84a081d70f8c60581a9178a223c5e340e990e2307c1df80210945033e6518ca51586223c1138ca707a62efa01fc09905ce0b8416d8743058a0de40748c3d053e00fa04cc8590132033c22083791abe03a469c40cf8132135c057c2ab0e860b1442c844b015e0f6c43a86430c7e159408a82dd023e07a460040998e860b1404c80cf08da190c31f84d70aca045416e811f03d2110c5fb40d785ae396a067c2c510b2135c057c07101fa1d0c009405989ba016204cc10b05561d0c1628859015e01c407e82ed05ae02646b18d3f14d6223c1be8d6910860f6c06b80cf03ea08ac5c040d781fa306c10d8250819f03bc26785670aca014c23a80ea81330b5c42c82c500e203f43a1889b1126178c6a38dc307da20d461c809901de035a057c10b05561d0c067864301f6110c05780aa81f71d0c08582ab019e18fc16280fb19620b7426b856481f71d0c08582ab019e190c31f80fb10e20b1444a888f023a04941be8ca118260b7456f821b015d049660f830b103e1edc1eb8cb3182e0b740f3824e81f70b140108025024a02ac5fb81e901f50496012802105ba0b5c1ce411d9832359469e83f90f6e342a067c05b019d042e3a1885908820de408382dd05b2) (ReplayFast.packedGroup 6 0x42e2718045008e1d32077c0fb00b603bc4e489331d76065c5e040ef8eaa03ba083c7610796285c49040fb807e00cc02d806b0546051416286b70d160a4c0978939119e01140238ebb0e9903be42b87d506921ae43d240eb8b2605ea074c68b0e49038609883c2819f033c01f80db1229033e0708689007e016c75d8859122a065c06740e18d12051401f40db92723f1c71040d5858a216402d8d37193e224444982d71a660f3c69640bd8eb61fa4759407180e21a2c05e81eb007e01a4023805b10b23aec16480d709d2034c27780d500f1035e03480d112020fec20e89b31d22273a038c0bd03d600fc034804700b63aec42c82c901ae13a403840d780b6034c277807909e204bc0c18df1041205da06ac033025e060c30383b6817b016c27c80bc819f11346f640cd80d604844f740bd8096016c75d40bb8542181205ac4e900ad021602b80471cf2240473080598f5e25ac1ba8c1f00b1015e150808a807f016c02b803f007608ca01fc0cd016a021405e82c91be226ac77080bb008e015c02d803f01a6033c0f58183025e05d40bb86df09de013c0248873095e0c72067c131008e034c0f58183068605d2066c085017a1cbc02d803f019a13a403c84af0e920b4c06a40cd810a02d405e80470e5e06f205ec05b017602f205ac0bb00b602d405ec4f91d76375a05ac0bb00ae02d4042872f00b600fc05e84e9019a013c16a80d50e9212bc03c84ef0306033a06ac1eb059221646018cd90c862d9410340cf807e033402782d5004202f427481eb0592011c02b808500b6033c03c812f02ee0fc448e40cf8e5e12bc24487491999033655280bd83d60b2402380850e5e216439489b11d1639e205ac6b70eb6016c02087e701a612b4251859d148e0084027833907361f34057846d01f21e5440f4057810a015c05a89a9123e0a8463940b5816a021442c805b017a37c44a182bf059213a46ef806f01ea005c26c89dc817b0214397885900b602f427c84e9186502d602b80850d520a6c41e899b1d2a378a02bc085019a015c14d8c73058a121202bc0cd010a02d402b82c51be1015e274808510421cbc42c80bb00b626a40c4891f13ca1f842618057113e1f6c06940b5819a00f442c808500b6250c4d889a91d16247c6f087e10986277405a80b7008e08bc0f381c8819b00f4042872f10b2016c05e84e909f2011c0f5820b072203f46198085136226a4745891f045e1f8426180b4817b1a2404280bb00b6034c64a80bd13760a6c7d98c72817b0214410872f10b231ac3ed8c950986237c02b89e7113d015e02d844300ae2ed205dc08500b602f402b872f017600f41628c99089a033205dc6b9017a02141f583e9017626ac47683d906121ae405e83e9010a0fac05d89ab11da0f644d48e6106ea016c221811b088200fc1be87610646207c182802507ce06d46f340cd8f5e0a4414d8da6818301042ec40bd817a02140f58857059202ec4d9895d0692101a02fc4f900bd02f6037805b1bbe215c1a484f903b2379c02581e3057e12b42038b57042902ee35c8df08153137408d8524813f2d6c4ad408580b60c4a038c90901a1016e02d8071010a068204cc043063e097a042c005010a0d2442b805b008200fc39a88711a5a34cc3a781df0da2343469a8519111a345437e8d36810b026442b803f06ba09dc13087350e9e21c404240998512027c1b68098813f0a2442b805b008200fc04f87350e9e21c42f18d62813f0a241b5809990ae00fc39a874f10e202a203dc6af0eb61afa02dc07100b613a4326803f10b21cd405d807b013e138c5db8e5b013221d42f38677017a1f6c060409980e2016c39a803f09d202ec03d809f1cb6193410b8098813f21643ec88711b8101ee038805b1c8a13a402586df004d016e02d809f10b219340388871019e01ec0668dbe819f00fc694805b10e21cd442c864d00e202646d080cd8c1a13fc33b405b80e2016a04fc0710fb2016e72d821700e2396c04f84e310b2193401f8005058a03043a78277059e3354529805a81831cd40028a810132016e02d8e0e813f216404f80711cb62edc27187db0c9a00fc10b80bd0f6a34a404c40bd8e6a001401f8a831b7e36dc3de805b0e9e1b34352409f8fb61934038827d00f613fc43882171b7d01ee3268d99013e368a038c071007e1d3c13b80cd00f612d431181eb007e2164164818f05aa302203dc071007e077c03d409f8c6a19dc2f3879880f700fc038807b017a215c066874f0592027c13b86d105aa336c65d87d90a320302066c071007e02ea05ec03f00e202ec05e847f002e380c25180cd0c1502f601f807100f602f477c40c18082335205ec4c70ea200f425286cd08fd01ee01f807100f602ee00281df09e101ee038803f000a1d3c42c82c904ee1aac35e82d51982293431f887100b61a943b1887480e301ec39a80c100e202ec05e886b1aee07ac0c78c2081831cd403880bb0a4221640f583d0817b1cd427682c905ae00ec66340718082085c31a863300e102ee39a803f05920b4c66940af86b21fc42ec407b80f612d442c87350a0218fc32081eb187101ee01f807b00e21cd427682c910e2365c663864d05aa098c25140ab868604cc3ab899281530d24699409990b21cd46dd407b81b601c642c873509da368202fcebb009501662508c0b103d01462be85fe807f)) (q (ReplayFast.packedGroup 6 0x38140308b03058a255c08780ab03d624120dbc1510afa3aec00286550c5101c601180a310ce214c2ee8ebb000a00ec038410f83ce37da038c37914fa011c0f5807102ba13b433a8b588147219c08780a3037a0b24023806903d63aec27681b6837b219c011810f014607ac0348047059201e427481b781a237e448040a3821e028c011886110ce2edc3de87c51c06033449c8fc700c212841858e4518ce0e52087c8670046028c087815f8eae036e06d80cc821f219c011815f10a639b408781eb082d045e73080cc821f128460582b5019a0b141ba870081473814011c0230fda1674014c0411bfa1762011c4e310ca219c429818300462edc30582c9008e07ac0278029005a307c051834111b61f3445788b1166e2cbc59a85a714f62ccc4438eba8147060c0f582c9025e16ac48e89191142235c0a7800300662b5c068402d825e00241a18a87190e16aa014c02103d604bc18688730b563b844ac840906ea0ad418a80088047218443288670b261ef43e287b50046028c24d8e45030604bc271805f000a000477c801d005a009401486a50db6019c02986191076137c0c6860d0066043c548814f061a0c5c23188cd0de60f92087c06b058a242c4728e95130a37d414c82930fa2118c1ba81d2805b0b1401680678eae0d0c18a8a310c4d00b6722812f1b660c2c1e0802b06ea019c0378299006624e4486814e803b0004097802d0036007401e83c1029e0b14035890b1d2a245408782988147008c3e287bd0b3e060c09784e310c22194433819d00023be44fb81b70146053c4858e951332045c0de88b9061504ee28285e90939045e00d8505037a04ea051c30d062e0c541c480a3060d008e3e287bd0b26060c0978867008e07ac086891d12323dec45088d7038e045c02382c9030604bc271849509e2005c0028023029e054c0018033034a350c0a889448047008c01081c0838f39cc75d410d808e04320e0c30d0782002418341bd849600020dcc73f0af106d601e81b4836f00b401981b582a211fa05ccdef007202e20d9c31506a611a2096c12d0266388a0d8c041103a20844338d2281e701b4079415d80da0b1c0ae41ab88a233dc2e5824d01fa392a0d1c131069d067672280050e9906560cf8000831f00fc41c87e30d6613d2004c18f033a2edc2c9803f001220e40ca834302661f8c3ad86b31c0a1e5c0c1830d06fa05ac193419f800a017a0cec18f059207ac1a184e306fa25ac49c8e611dc2255c0e58eb50811044e00280008013000400280090b263814089894b0ef2072c02f400986ee063c1a184e3176e071c16481eb001106560c784e3000200fc020859d094618b40278005095a02ba0c9c03300d2233a0c7c001000a017c4a78e0482fb12b42ec4161868a1d640b087ac8283165c2c3412199ee14a2004c409191225aa000c009129200040a0812102663a0a090c121000205f40048949007e20dc357875b036e1e5c186875282830df40004121800204c400489491d4e00040be803f106e1abc3ad8797061a0df40008131001225243df400182fa0024488803f0ec205041e5830d065204bc09080010682160c0c18153029e06bc0d58003058a0de40a889f7053224f474584e31d761f342448f5104810006090803f02fa0504194830d0012160c097891d1222060c2d5814f176e00040754121807e05f40a08329025e0c34004891d12220d240c78583030604820c7c5970b0505f600489c9007e1f4c3f98e3b0fc50026004858282d704bc3bc862502430e640bd4009824224cc5e08197001213b475d4009926604845e08197193200242cb8761007e20dc0b583790796009c02f416b8e5a0b147bd8f61052201ac14d8be90895048600487611ef600fc35784e30fc6384c1e586db0db20de46fa8e8700de391472d835a80133dec01f88370d5e04cc1a181690eb61f8c1be896b02421e5c7228009061a1b7c179894b0ef207dc0bd41698d721d642cb899702c3270c5818e2082b71cac39388531a09056635c89751d962fba0a8c4d9000a2fa20a2c8f90287026c28e809282831abc63140138d721c9c395872d10aa004a09fc49b13ed04f673088df0f0202441d38e86827313a415741258136024c26180fd0ad1004e33a8012823f0c5c5d9411d90a63c3208cc18b0c9e16fa083c4df0b21037e26b8ef901be1c3416388550e5a28aa04ac2c510ba1ae4035897b1302062474a88f91bda32647b082930a2e14241ba829b012a06941f040fb8ec20f2a056ce01024e02b2077c7d70eaa1ae45f788551392270c10e893311be1c8c4478780813f02dc690856880e30b0c1bc809f1bc9016e0208103065500fe038803f00b6380c75d8bd100f2216439784e909f201a402381eb05923b0406840d590a20342038c03f00b601c422080d509d213e442c82c900d2011c0f583790ee1035e312893c819f06bc0978033184e052a038c0cf00e1035607d805b1d7613c2067c0d501f6033c077876107960db41ae810704ee09a413388030b92125a06ac0fb019e00fc03580d70ec20c8c41a83cb060e0c141ba811910ae0d2443882c501aa338c14c4119803600843e980fb007e01ac02d87e703061b7c1628bd10532126c76c40d7819e03bc60f803f01f6016c75d810b022a07ac1618bd110b213c40cb82d7003613dc06b830b033a28d208ac4f91bad) (q (ReplayFast.packedGroup 6 0x184017803f0fd906f62468489014906de0b5894a836b3be425286d6833b23944df8782830b12b45e84155808e06a4076862102a905f60be8dde81831f4c06040af807e1fb4251859d009e02bc01140df80da037a0bec0471ba102be02080ae82f315844ca411f8d52047a018c047006102ee6a18dde80b302ec02c40c585d603120bac2470b3905c6163817882db06bc11b414d800a05320b3c6b917dd05560348cac8273011c4704115808e212a087c59717950426019843881f31ae44cb40dd802a38e2014c6b910ba37b44d588ed132e165c1a487a50fa6164c01440d9808e210206bc01501b1034e1bd89c4814f307c2664061802a1bba024c0151db5011600a88d0806b00543e4402f802a1f1a011c7cb002b008c01f870b10da00bc2718015008a0184019812f030600d40d780a70d5e012414f830d0292242c74a89eb012204dc07c8147017b1b6c40240a7805e018401a81af025e00cc0118853033e011c03480a7100e242c48940a780d2001401f868708e604e4069899a809300bc0308035035e01140c1812f00663a140178035053e01ac011803f002a1d6c4f5829706a60dd41824035808a01840c1812f002a00bc011803f006a029c02380dd0d5e20d405e80d700f61ed43f2860b002e0124027898f04be0a343a184d702a9035e163806900660c3419184d702121cb40a780d70701042609c8b31122d037601780a700d2011c01a804500c2060c0978033002a008c01f88530e5e04e4069890b1336042473b80dc82131514163839681bb01a4097803302121c8c341868b046a240406e4109825e00cc4d589b103263a2c34380dd9082114413683df03fa207414d86e8814f017c01ac04500c2060c097802f006600543ad8023007e21b43858853000a1cd4326806b006a105c5db8e45028e164c3da807b07960c340a7890b11ca235c0c48985125616f424d80a5032e162427e87230e5215542ff86890d160afc1c281f90c4e201c078843102e203f421e823108a100d6011802f10a6011c01a4061802a3812022c02f0046214c0d081c5014e011439a8060808b167400a87e7008205f200ac02f0046214c06e80150342128c0e280350b01005608480230fb60054022802f10a600d2084c023002a193401f87db10da105c5db87b5021207cc08782170c89043e32687db042e2e82022c023007e0114023860b082e1ed408481f3021e2cec0b88b6c821f05b40b38c10821319340738187174100d639a81010069005606e8015121603a40178023007e00cc0d987b2802b00bc02f8069008e037401187db002a04cc01f80e9006606cc3d980f5900e239434389bf04b100560178023007e214c00a81a10fb603d44f78e6f136e01c474a829f104627142138425061a25444f283b9035a042427c85a482131cd4326889c81eb2edc2c9802303421f6c017803f006606cc09781830f6602ac472849b130a045432685be802b03740178023007e005439a80f5006606cc08487b312163a5422a8ebb1c46006c5e841098b02128a07ac023002a1cd406e80e99d76273a00ac02f00d2008c01f8853002a27bc7378071058e24e414f8823061a073c2a8868318a100560178069008e008c01f8853006604bc07484a30042388c14f8015058e1a2c2a840e9825e008c01f81b3005e00cc02388530f66242c0c482c701d20ac206ec02f00461cbc3548821015a067a069c189100e1a2c4a140b1992a3b543d940ad858e12e2055c5c10102053a038cc1f06a6128418340618202078201ac4ed03c100be0a8802300c201c442982c7005e0c4c39a84ed0e5100be0388023007e00bc4d48e611d0e0dd41bd8c1f06a600d418540a789d213b4069407180c2008c01f80710342391405380ab007627da055c06f01ea10bc5a340a7827e193467e810901ce061c5c180e70c9a1cd401d81df014e360a017c061005e01bc31481a11c8a028e0c18064805f008c01f802f010b13b409c402f804600fc030812700da0b1c0238853010a1cb439a87330e6e112c0aa80a9103a028c39586830d121a2c35d812d03ca034448189011dc2073c4678e61005e024412d82a7128209bc0c287dd02ea0d843bf40a380da0b1c02389b11d160794068408580c201b4163804710a61ca44d88e8b01a2032c07e81e50a490186011803f10a6001439784e300e204e401a8ebb046606d435488210d261a5c03082c71c461ca45a689ab039e32543c281b317c90186011803f000a01c475d82330d520a84030407180de13e46ef8de7085e0762030c83d13363a54048402390a6219c01180a300c201c40428905015a1b140558005022902ae00082c5015502b6482806f1bbe001400082c50c5202ae1bc8a7d03ce02aa042c0710046018403c80a30072218443288671cba02146ef80e3000a0b14272813f1496373c06e4085810a078c051807100de008c030803910ce079c0e180b1015a00140938a7d082e0de41a18273027e33fa056c46f0cb50216051807100460184430886510ce214c162806f0072021405884e3033a29f4000812706ee02aa042ce5d028e0742038c02300c201e427480a310ca219c02380711cba140426e81eb010901c603c8071021e18a405680730a01043e023807909d20de40f5815c80e301e427481eb008e0212030c0a300462184432886710a601c40db837702a2) (ReplayFast.packedGroup 6 0xcc009819b0fae1d542cb8183025e00c405f85a9015602044bd897d061a114414a88d70296074c0b38e00817f165c00987d7001600c40c1803303361d54097849b0d72065c05f83411cca27244e589c3126618940b588df15b6052c1868deb00fa074a05fc00b0006060c24d81970d72004c0cd85970fae00c41c18033020e0c343d980ef1216239403e8295130a3cdc08c885303e610d2018c06b0066060c0978317035e0a7c3d980ab028a2442009c01300060652009c00b000a000c009806f030602fa009c013106a002c2cb806b006203ec19187d303ae06a422881d28063000c0c18033002620d4357800b0b2e0d1c3ac813d004e05ec34d814316d618c40c186af106a00cc013817b0d3e126c03584710e1a0a6c0fa803082f716c43cb413d8eb20d1c00181830066012c27f81430b6204f20a1c69b0ebe168c5b5413d8006012c27f8013001620d4722806b0d5e165c3cb857b03a2168c35e84988227165c2e08e970b35004e00580050016000c0c1801301cb01bc05fcbe90137391403240138b2e060c0d7829f00d6004c018c033030604bc0a5891111ca23e44c2809b0426024a009c06b006604bc72181428017017c001c597030604bc023800300160d240f585ab123a3d0c450897b02261f5c2e085bf0a1a39e2005c0470b2e060c09780130936002c3aa87d7033617044bd897d1e860a54473817b02ee0d040f180310706114421a88530d723cda018c3170279002e00180050b2e000c0098027008e060c09786af00da002c41a80fb068e1d640bd89191606107c17d830d06ea11c43cb80bf0d3e12ca005c0130936000c0238597030604bc35c84ed058e002c0bd891d1e8624cc450897b0e4e2cfc2b1400b8006011c00580e517d20b1c27686b902ae1d841a0830b060e0dd43c98e87006216143cf832e806301b42cb80030026009c35c84ed058e3a1c01889390b0a23b44d981671c0e056a072c597030604bc1a387591d8e280a005c1010015004e00180050026066c3eb8003008e165c0c1812f00da06dc1c189f7006606741a0817b123a3b7430389cd01c90676036819b0fae1d540238183025e00cc083830d029e0674503890a820f3be41828a8d0ed6006c083847e836f072c4fb419b8b2e060c1a38315036e2a1a009c003000a011c2cb8183025e01b4009817b123a246476e8f7b13ee235c21089cd00661a2c34687a90fb220dc0a581a5035206bc0a78451061a15141ef401380060d041a3876113ee0404215800b806606bc4c540039d76165c0c1812f00060d242d58edd139a06e43aa80f88007011c2cb8183025e06e4001834102f63b744e686b91cc9000e0dc819b0d5224ec009800307ea117434a8e7e80071aa43eb87550b2e060c18b811f033a26d44de80031d2a26640b583f508ba107c1a08695001506e60098232833727dc009c0470b2e060c0978033002600fc1a4802d0b56247448c8f7b11ae237c477814f033606940d481af061a1d543eb846312be37ac1ef419b8066011c09788ef029e06940d481af061a20e44bf40e58d16399205fc0330b2e060c09783470c4e05ec477830d123a3b740d281a90c0e2734228868b0b360f7c3ec88388027066c01980470b2e060c09786b9014a021400987550fae1aa40ac80bf00fa03940ce830d0372074c0a5885b121506e60c1812f105e20fc6f589b51e8605ec27984f70682014c301419d825e06740a740e58b2e0d1c35040bf806604bc0d780e51daa052a009c19b00d204bc00980bf07060d1c3ac862a817f021401980470b2e060c09780bf0ec20c8c182834102f623bc1d9891d034a114449983df12ea20e205fc0850066011c2cb8183025e0d1c3ac862711de0ecc0ac830d034a114410c4013810a066c0198597030604bc0d782a5122601a4023890b1222004c7a188f902ee02fc049419b83721d54019859703061ae4163808502aa033c228819b10aa3aac0b3419b8e7e380433a819a8373135c77c857b17a2005c0c186b9014a021427b85a309321a640fe883501bf037c0dc41fd858e00cc09781af053e004c0a540518b1601420fdce0114c507de01e8184812f025c4b141f5834a06a432541f180ea2c420f7c7e302b507b63a088c483d3006403a85750a09062e26882b681032a4404085c4818b06a40c5847f152600dc062812a83cf11fc00d83371c7904c6098830f03b728fc4f541d99d12280a0cdc6b91e1a233442987d31dcd004e034890b1222062447c809b0126130c07e80ff0025047608e872a8093164c1a08048800f1834003409f80f219d470389cf03b2136422e81c302361a4c34a86b5162e027c127857d0b16066c25e82f10c8217fa0ecc05f00d2273c70287d700f213a433a86b91c0e165c0d584a1058e158449c858511da26cc7328b430e4e0d0443f88530e5a15b44278f0c8357011c2cd89c913862284581841f062206aa0e8c5830f221f4c09781d103ae06940d7807d07ca0f7c0e9829b06ea1d641a382fb12923dec7be41d7830604bc019814b11ca26142e085bf0a32149c54941d3834a06bc1c183de83a3160c0c1879100661f4c401864d06e616fc4bd897d052a235c4c481a5035e0f7c5a58382839701a40808183025e00cc18b81af0f6602ac54988e50a3226142df41c782020032060c0c10f4903d609880f5121507062ce84e3183e)))) (q (q (ReplayFast.packedGroup 6 0x1cb45f2802b84f61e1a014c0030026003c4db838f183e04dc1a984e300c200d42c985a10b3e380c07480270a09004e009801b86221d5c09981da80273814007c003001e00cc00d81b30d52209c00983530006307c27181c1006a1ecc3e98ed50f0d006e001800f006606bc00d83530052000c3ad84e30f2200d2014c003014e0dd44f08939121a262200dc5830306234c070401586820112009c7570261003e041800f0006307c1a984e30382018401a81830b261f4c067803100bd003e00186af010604dc27180611c2616842cf86d90179002e00a80038016000c35c8005002600ac42e800f1c8a29f427c84a902c1003e015800b000a000c01481eb008e0d2400586b90006027400d89ab1352003c0088ee11d3a05040bf402b8016001402f800b000a3aec0018be5000601e427480470026002c00286b90b2e014c3aa86a90fae056422e83f5013e1a540f2802b0f1e3032015c59b1e320f52009c00b000a017c009800b000a000c034801b005313a4114401b859207ac02380d48027002c002801b0026108a00dc00b000a3aea009c05300d2011c005800300f213a404480130082158415182c7127a03cc74580fd01fe260c0684013800601e42748069008e002c0028597013e079406c890312023b84730821f07aa251c12184a1192d002e005885d0d72000c00d8013005229f40b48be480530b1402381eb09da2424738401b80361ae40058001007e000c0358dfd0b2e05a466f8b4f021e302c700829b0241006e014800b80a61ae40058003003629f45f28be9027e1f5c48281870225006e02986b90036002c001802b0936004c6fe85970fae009c25384a500b60204028807d0ffe302c1c1835106960d7a028ce451c06385403a8769094e0a7c02885e100fe024a028ce451c06385403b807500a1024e70388690cca231a040c7d70b2e000c0998347156a166c4e589c31e462c0c2658cf70c91016e015800300a6004c6fe84a71c06165c01387d70076002c722801b1076380455a829f1c2a01d403b807f105a20ec2be847100b617fa03fc105035a07745548a011779016e434866513b61bfc63d8c8b0a0e3212015c00317ca002c001807909fe006c7018ef908fe137c2be85a316d61a740158303156a1da2015c4ff09fa39146e783668037006c029849b002637f442a86b90b2e398a00dc00b00a6000c03c84e90d7221542118adb135623b47548c768017014c00d8013000627dc5f48ea90afa055c013800317ca1f5c00584ed0d7200e40368047007635e453c8d9100fe1224323864f0a4200ac0e18e07035605c457d80a117b6354c1cf8b1a801713b435c80470006215439a8adb0016078448389ab03c605cc4768f3700b5002e16384ed0d72011c00188550e6a002c0f0890703c6016a03fcd91130e3662029c0031c09006e009810100da011c00184ed058e05c407980cb06ea0a6c14f890307f63f1c4d98adb00fa38041ee830d083e302a009c00301d1002e2cb86b90f5621547554003800637f4009819f0052020400289f70102001404080130096000c27e84ff00fe02ac03e8e0100161da40f4801b00a606040d4810500d600cc09780ed1526244426183b511f2010c01b80930536112c3a0873d0e05014e2ba857f00a60eea00dcef9070600cc025809703523a3c0d4810500d600cc084809309860ed414d801b135a1c3204bc383008207cc21880e3093d002e055800b0026000c0208347137207cc04b40ab80fe002c3aa8013009613a401980810d7204bc3ea8adb10aa26ac476890d18ee1e942c98341068e05bc5b583830d3639dc182407f8016004c02584ff1c8a00cc0408003035e2ad418b80ab0ed2195c14f81af00d600cc47b893901260a4c07e8105057e07a403f40ab8eaa004c02584e90d7204bc3ea8adb10aa26ac476890d18ee1e940b781488103108c009c06d000637f400980050101004e055801300160b0c3aa81eb008e000c02080bf120626ac05d80d115ba13a46e240ab8006160c3aa8081002607ac02382c9017e240c4d58ccf015502fe009885d0d720d2400188ed02ea0302055c09d15ba031c27480fd02990206009802980021d540cb80288027004c0028080812b0c5446e816281030204001820c8103004c08080690066011c0018041025e1ae42768005058e23ac4eb80f307f61cb439a829f1366380403e811c80271ae40238003095a02942748081012a0b1c036801303ca034448183fb1dc226cc4738b070f421caa009c0410025025600184ad0102029427b84f309d21ae40058047008200cc03482c7012a0a8c044856101e601f449e858501fa03fc7458ac71366034439381e30e5a093c0d28124812b00cc00184d71df206140aa801b003215d42bf83370bfe1b641ed80de811301a435c8755008e1f544ba8855135626c44d488ed1d16247c63b87a50fc231cc0b980890191020605284e90d72002c001808103ee28141bf811e810301040198069035e0b1c22a829f127a161456389b30cba0492009c11b03921b0a005c5830007002c002800300261f5c3aa80ab0b2e04fc2d4897b052a03e2001c00300be00142cb800300261f5c3aa80ab0066017c01f812f0062380405f85a90102118c04a40bf8b2e126c0cb8c6901f102ae0058005000602ac0378013033636cc7228be9031902ae00580050016) (q (ReplayFast.packedGroup 6 0x1a402384ed058e3be4701812d020201e423f84d1009a06444eb872d0e6a07ea004c0010022003c00c80090bba00863ab894c8013000400485dc803f39ac02c40199d76000c00882c900d2003c0f5804700f213a40688013822e2402008c00f17ca000400184e3002604b4007804701d23aec11986a908ba0b1c042869500da00640c381e501a2240c00f8ee1002205f200cc0030002003c737875700260b1c6f780a9023601b400c8cf2803f00040078def008e240c4808ee11cc205dc04886df0536023200cc8210e5e31ac75b805c802f397403980b2802b003c7024013800600040078e6f17ca03a47028757002e005400940178002003c074808500d2011c03e82a30ac20b1c079893d01fa03fc7458cf70cea1014068401598d632540478ce08027000c000800f1cde2f94702875701d20214034812d008e325439789bb058e2cc2008c04900a5003e001800f0382004c0008003001e128c00f801500da37f400889f70b0606c435484ed002e07043ab831500621e1439d89b513763c0c7d981150759005600180010022003c251801f002e07042c181851996060400c40118006003c0e08011002737f405740118006003c2518017002237f41da84ed034e002c0008101006601a40078041025e011c00282c713ae1cb439a840c8023000c000800f0946005c0e08583030a1aa40d880310e5e02b2007c0030022307c0c1812f09c60054007891d1ef622840098021004707ac0238e728043000c01e82c303d6138c02384d900da39e404880bb18960a6c0614013800604bc0c18011183e138c00a800f1232235c48e8fb31142004c01987b302962a4418680211d76000401f8463034a01a40f580470592031c06880fd010e13a40cb814d1c35008603482c3038d003e001800e802b000c00084e3002600440c1812f1c460d4c1c18061036600840128593002a246446b87b30066054403240158002002c023813902ee11442a04013802200040018323031e00040018e1e8023004c00a80110306006600184e3007a1aa40168047000a02140a882c71d76117434a806d00321f4c12c89b51d2a3c0c06880bb03ca05e200cc003025e00d401483411ba5004e0008003001600543ab83150022060c016812f008e01a401987b30026189c058890b0fa60d0403e8f431332008c11d859306ea15040bb4015802200140cc8003030600b404280110eb604bc02384e3058e158449c85851dc2064c4d980290d160e343f14013862a03d43d94011830600b4008808500260c4c0018001024e054401e8ef9008e138c00c80d7002a164448e81d51ef622844a280fd0ac5006600089f70076049c1638183004e1b7c5a8804f0ab6080a00ac0030002060c097802901ae1a7c4c68590802700040c1802d008e01b40088315010a0b1c097803302aa1ecc228890b01ea062415887d30fb61a2c700815a8023000441a8183005a0b1c0428011002605444fb81270966112c01d869916a2000c16f816505a20d5c02240138002000c163883500da04bc0238033020223ac22289d707f61a2c39a89b300fa07ba008c3130006000426b82c70d5e060c016892f000200cc75d80a508fe13cc27b81550032079a007c5ab00920432000c011000a017c00781eb008e004400280011d76004a008c001002238145f28015005629f2009c0b500f10006001802f0342000c007803f005e071400080130d52209c02a4013801e07ac009405580060704018c757012900be0088183005e01bc0a8809a805f060c097800f008e07ac01580051d760de43d78057127213a477084ef021900ae00781eb008e004e0088379062613b40ae4001801e000400281990023000c0098011000a0a940078ebb00be01e408581eb09d2022a008c011001e37d449e8e8b0026006e001806b058a307c6d984e301d2380c77c86a50db21b6c0e38bb71c8a385403a858b00a1004e0078df512722434009812f035e00cc3f540139c0a000c00881c10006003c0008005007e1f8c0088c1f0306138c022802f06f20d042c9824900bd0046007801b0011003e0018013005600441a988cb104e1aa4038830d183e003c2718a7d006a28143e98c59127100460018013005604cc01886a9104e0c443ab82a101a60be44a48f7b1f660a5c14886e900221c4c3474053830e0c82028c0030b3e16842ff402b800600ac02881c08057004c002805f0006002c0288c1f06a6004c002800f008e00c40d986a9104e13640ab808506160dd4743815d054201b4163893903ca01740e7872d0055014601881a3002500c60098005001e0662014c003006a00bc1a080ea8027004c007820c8027000c0098029001e138c03081bd0f3601cc2c580dc8053003c0c180e50006060c0098c1f06a6003c77c803d17d227dc0ab849b06160dd47438939121e138c03085cf0069004e009800f002b0c441bd81330eae0be44a58f2312923dec743806f1c8a1b7c014805f02a204fc00a402997d2028a009c00f0026381200acee51209004e0018183007a2fa400989a909c60c4c00a806f01350056001830f06f604cc16381d91d0e13b434489390e4e3f1c39a801505e5004e187837b1cc2235c743815300de05b2007c0030016003c00989b700e20d4c60f84a100d60a7c186832900521aa4413824300aa24e474a81cf12a2266c49b86e9035a) (ReplayFast.packedGroup 4 0xe143dd80510cda231a007c0030012000400584fd1c0207cc2288bb70b2639140a3892f001e19b40288555070a06ec5a080f107c210d418682bf05360d040b58e50800f000c004800108a22edc2c98e5b001a24bc32687350022012c013801303be001c00585e31ab5004e00481f30596044407b40118016000c004800103e6114472d8bb709fa001c00780e307fe0e1402881cd0c95003e001800900022edc2bb824f039a0142006c05f0013004c16180090022040c007806d0019003e0018017001e007c00940118002004c00a800f002200e4010858c802f000400981eb007e003c0088def0012011c09389f71c0213b45f480b708960574031874102523892009c00f17ca002400280010022049c004813f001e37bc27680130c9a1cd400b8f0312de0064419852c802f0004001800909da00441638127125e01b40078def0072011c06880cb022a078c07e845115d614941278017011a183c028860a8027000c0008011024e003c737806d025a37bc03e8e0107ca0f84186833306ea15143ab8a3c8023000c0088009001e004c01140118022003c5f2401180020024080800f008e001427682c702e223ac1ba80f31e060a6c4b78011093600ec00c807d1c020f8467b818702462a5a00cc64d0e6a14d2008c0030002002c0048005001e))) (q (ReplayFast.packedGroup 3 0x4ec0218037003a1eec0da8013869a11840f64011800e00240ca400f807e001e004819f0002000c0038011125e380c2c5800e802300240008135037e07e40f8400f8006002472d81470a0a17fc01d80770315001e0018009034200240c180e500060004004800d030604b4019806b176e164c77c80070352193c0828331001e38040a58a9311ca130c4c280c5093616f2007c73501ce2e7c175874f051604aa003c00900160004001812d006601ac5db8593001a060c22880071c02003c025849b004e231c32385bd12fa235c0a7830d036601ea007c0090002000c0058e0103e611445db892f09fa003c07183ff1c5e) (q (ReplayFast.packedGroup 2 0x1c00a8183001a0014033800b8012000c000800f0016307c77c8e0109c62edc25384a50b26009c01a88d506aa263c0098001013100560048003034200440038003002a003400289f7019a24f4745815f003500560048011000e000c000800f0016060c271819f176e051c72d8e011df2019c60f8e130db2) (ReplayFast.packedGroup 1 0x600240d08011000e000c0048001001a005402f800500161d5c06d806f024e054405c400d8022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529141 : (runProg 6 (evenMask 217) (s529141,get4 s529141 0) p529141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h35 h55 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u98 := (R Z5882 u34 34)
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3102,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u75 75),(R Z3974 u76 76),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1574,Z5217,Z1574,Z1574⟩,Z2329⟩,⟨⟨Z258,Z3269,Z258,Z258⟩,⟨(R u84 Z1016 84),Z4694,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1796 99),Z5392,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2487⟩,⟨⟨Z357,Z3384,Z357,Z357⟩,⟨Z1267,Z4890,Z1267,Z1267⟩,⟨(R Z2027 u119 119),Z5592,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2776⟩,⟨⟨(R u11 Z566 11),Z3729,(R u11 Z566 11),(R u11 Z566 11)⟩,⟨Z1470,(R Z5011 u76 76),Z1470,Z1470⟩,⟨(R u106 Z2174 106),Z5805,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3169,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z789,(R Z4098 u76 76),Z789,Z789⟩,⟨Z1592,Z5281,Z1592,Z1592⟩,Z2382⟩,⟨⟨Z276,Z3287,Z276,Z276⟩,⟨(R u21 Z1085 21),Z4759,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u99 (R u98 Z1845 98) 99),Z5443,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,(R u113 Z2517 113)⟩,⟨⟨Z400,Z3430,Z400,Z400⟩,⟨Z1320,(R Z4913 u76 76),Z1320,Z1320⟩,⟨Z2045,Z5640,Z2045,Z2045⟩,(R u55 Z2807 55)⟩,⟨⟨(R u109 Z664 109),Z3814,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1504,(R Z5048 u76 76),Z1504,Z1504⟩,⟨(R u99 Z2232 99),Z5834,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3018⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3201,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z817,Z4274,Z817,Z817⟩,⟨Z1610,Z5318,Z1610,Z1610⟩,(R u109 Z2423 109)⟩,⟨⟨Z309,Z3309,Z309,Z309⟩,⟨(R u55 (R u21 Z1133 21) 55),Z4796,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨(R Z1920 u97 97),Z5480,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z459,Z3530,Z459,Z459⟩,⟨Z1341,(R Z4938 u76 76),Z1341,Z1341⟩,⟨Z2061,Z5676,Z2061,Z2061⟩,Z2881⟩,⟨⟨Z705,Z3850,Z705,Z705⟩,⟨Z1532,Z5091,Z1532,Z1532⟩,⟨(R Z2266 u42 42),Z5870,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3041⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3238,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z967 84),Z4402,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1647,Z5359,Z1647,Z1647⟩,Z2467⟩,⟨⟨Z335,Z3326,Z335,Z335⟩,⟨(R u84 Z1219 84),Z4853,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u98 Z1968 98),Z5516,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2748⟩,⟨⟨(R Z506 u76 76),Z3614,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1396 20),(R Z4979 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2078,Z5748,Z2078,Z2078⟩,(R u113 Z2928 113)⟩,⟨⟨Z723,Z3882,Z723,Z723⟩,⟨Z1550,Z5182,Z1550,Z1550⟩,(R u109 Z2313 109),Z3078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3115 45),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z777,Z4034,Z777,Z777⟩,⟨Z1579,Z5221,Z1579,Z1579⟩,(R u45 Z2338 45)⟩,⟨⟨Z263,Z3273,Z263,Z263⟩,⟨(R u84 Z1020 84),(R Z4733 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1800 99),Z5408,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u49 Z2496 49)⟩,⟨⟨Z382,Z3390,Z382,Z382⟩,⟨Z1286,Z4897,Z1286,Z1286⟩,⟨Z2033,Z5604,Z2033,Z2033⟩,Z2783⟩,⟨⟨(R u11 Z575 11),Z3756,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨Z1479,(R Z5023 u76 76),Z1479,Z1479⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5813,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u106 Z2975 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z794,(R Z4114 u76 76),Z794,Z794⟩,⟨Z1596,Z5298,Z1596,Z1596⟩,(R u45 Z2386 45)⟩,⟨⟨Z288,Z3292,Z288,Z288⟩,⟨Z1116,Z4765,Z1116,Z1116⟩,⟨(R u99 Z1849 99),Z5453,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z404,Z3469,Z404,Z404⟩,⟨Z1324,(R Z4918 u76 76),Z1324,Z1324⟩,⟨Z2049,Z5644,Z2049,Z2049⟩,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨Z682,Z3820,Z682,Z682⟩,⟨Z1510,(R Z5052 u76 76),Z1510,Z1510⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,Z3023⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3206,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z824 u76 76),Z4322,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1629,Z5326,Z1629,Z1629⟩,Z2440⟩,⟨⟨Z322,Z3314,Z322,Z322⟩,⟨(R u55 Z1149 55),Z4804,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1944,Z5487,Z1944,Z1944⟩,(R u84 Z2661 84)⟩,⟨⟨Z480,Z3559,Z480,Z480⟩,⟨(R u11 Z1360 11),(R Z4947 u76 76),(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨Z2065,Z5719,Z2065,Z2065⟩,(R Z2888 u119 119)⟩,⟨⟨Z711,Z3855,Z711,Z711⟩,⟨Z1536,Z5101,Z1536,Z1536⟩,⟨(R u106 Z2271 106),Z5875,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3247,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z971 84),Z4535,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1657,Z5367,Z1657,Z1657⟩,Z2473⟩,⟨⟨Z342,Z3330,Z342,Z342⟩,⟨(R u84 Z1226 84),Z4868,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1977,Z5555,Z1977,Z1977⟩,(R Z2756 u53 53)⟩,⟨⟨(R u11 Z518 11),Z3620,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u84 Z1422 84),(R Z4986 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2082,Z5752,Z2082,Z2082⟩,(R u113 Z2937 113)⟩,⟨⟨Z732,Z3889,Z732,Z732⟩,⟨Z1554,Z5187,Z1554,Z1554⟩,(R u109 Z2317 109),Z3082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3141 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z781,(R Z4055 u76 76),Z781,Z781⟩,⟨Z1584,Z5244,Z1584,Z1584⟩,(R u109 Z2358 109)⟩,⟨⟨Z267,Z3279,Z267,Z267⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),(R Z4737 u76 76),(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5414,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u113 Z2506 113)⟩,⟨⟨Z387,Z3417,Z387,Z387⟩,⟨Z1295,Z4901,Z1295,Z1295⟩,⟨Z2037,Z5620,Z2037,Z2037⟩,(R u55 Z2792 55)⟩,⟨⟨(R u109 Z648 109),Z3765,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R Z1494 u85 85),(R Z5030 u76 76),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u106 Z2185 106),Z5825,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u106 Z2988 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3189,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,Z4170,Z802,Z802⟩,⟨Z1600,Z5304,Z1600,Z1600⟩,(R u109 Z2409 109)⟩,⟨⟨Z294,Z3297,Z294,Z294⟩,⟨Z1120,Z4784,Z1120,Z1120⟩,⟨(R u98 Z1858 98),Z5460,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R u1 Z414 1),Z3475,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1332,(R Z4923 u76 76),Z1332,Z1332⟩,⟨Z2053,Z5648,Z2053,Z2053⟩,(R u55 Z2843 55)⟩,⟨⟨Z692,Z3824,Z692,Z692⟩,⟨Z1518,Z5058,Z1518,Z1518⟩,⟨Z2252,Z5860,Z2252,Z2252⟩,Z3028⟩⟩,⟨⟨⟨Z141,Z3210,Z141,Z141⟩,⟨(R Z828 u76 76),Z4339,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1635,Z5334,Z1635,Z1635⟩,Z2454⟩,⟨⟨Z326,Z3318,Z326,Z326⟩,⟨(R (R Z1178 u85 85) u119 119),Z4811,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R u98 Z1956 98),Z5498,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u84 Z2672 84)⟩,⟨⟨(R Z484 u42 42),Z3598,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1378,(R Z4958 u76 76),Z1378,Z1378⟩,⟨Z2069,Z5728,Z2069,Z2069⟩,Z2892⟩,⟨⟨Z715,Z3860,Z715,Z715⟩,⟨Z1541,Z5147,Z1541,Z1541⟩,⟨(R u106 Z2279 106),Z5881,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3259 u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1008 84),Z4606,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5371,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2479⟩,⟨⟨Z347,Z3341,Z347,Z347⟩,⟨Z1236,Z4873,Z1236,Z1236⟩,⟨(R u55 Z1997 55),Z5573,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2763⟩,⟨⟨(R u11 Z529 11),Z3690,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u84 Z1435 84),(R Z4993 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u109 Z2121 109),Z5779,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2950⟩,⟨⟨Z753,Z3907,Z753,Z753⟩,⟨Z1560,Z5199,Z1560,Z1560⟩,(R u109 Z2321 109),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z785,(R Z4078 u76 76),Z785,Z785⟩,⟨Z1588,Z5266,Z1588,Z1588⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z271,Z3283,Z271,Z271⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),(R Z4745 u76 76),(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5431,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u113 Z2511 113)⟩,⟨⟨Z393,Z3424,Z393,Z393⟩,⟨Z1315,(R Z4907 u76 76),Z1315,Z1315⟩,⟨Z2041,Z5627,Z2041,Z2041⟩,(R u55 Z2797 55)⟩,⟨⟨(R u109 Z657 109),Z3774,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1499 u85 85),(R Z5042 u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u99 Z2217 99),Z5829,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3197,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z807,Z4235,Z807,Z807⟩,⟨Z1604,Z5309,Z1604,Z1604⟩,(R u109 Z2419 109)⟩,⟨⟨Z298,Z3303,Z298,Z298⟩,⟨(R Z1124 u85 85),Z4791,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u109 Z1906 109),Z5469,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u65 Z441 65),Z3521,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R Z4933 u76 76),Z1337,Z1337⟩,⟨Z2057,Z5658,Z2057,Z2057⟩,(R u55 Z2850 55)⟩,⟨⟨Z699,Z3845,Z699,Z699⟩,⟨Z1525,Z5078,Z1525,Z1525⟩,⟨Z2262,Z5864,Z2262,Z2262⟩,Z3033⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u55 Z3220 55),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4367,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z5346,Z1641,Z1641⟩,Z2459⟩,⟨⟨Z331,Z3322,Z331,Z331⟩,⟨(R u84 Z1209 84),Z4828,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u98 Z1963 98),Z5505,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u106 Z495 106),Z3609,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1388 u75 75),(R Z4966 u76 76),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2074,Z5742,Z2074,Z2074⟩,(R u49 Z2908 49)⟩,⟨⟨Z719,Z3874,Z719,Z719⟩,⟨Z1546,Z5168,Z1546,Z1546⟩,⟨(R Z2293 u76 76),Z5888,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3058⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z3263 u119 119),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u84 Z1012 84),Z4638,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5386,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,Z2483⟩,⟨⟨Z351,Z3376,Z351,Z351⟩,⟨(R Z1260 u17 17),Z4879,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u99 Z2010 99),Z5582,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2772⟩,⟨⟨(R u11 Z535 11),Z3696,(R u11 Z535 11),(R u11 Z535 11)⟩,⟨(R u21 Z1449 21),(R Z5006 u76 76),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u106 Z2166 106),Z5793,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2961⟩,⟨⟨Z764,Z3955,Z764,Z764⟩,⟨Z1565,Z5212,Z1565,Z1565⟩,(R u109 Z2325 109),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3103,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,Z3998,Z774,Z774⟩,⟨Z1575,Z5218,Z1575,Z1575⟩,(R u45 Z2331 45)⟩,⟨⟨Z259,Z3270,Z259,Z259⟩,⟨(R u84 Z1017 84),Z4698,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1797 99),Z5393,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u49 Z2490 49)⟩,⟨⟨Z362,Z3385,Z362,Z362⟩,⟨Z1282,Z4892,Z1282,Z1282⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,Z2780⟩,⟨⟨(R u11 Z569 11),Z3730,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1474,(R Z5016 u76 76),Z1474,Z1474⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5807,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3171,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,(R Z4102 u76 76),Z790,Z790⟩,⟨Z1593,Z5287,Z1593,Z1593⟩,(R u45 Z2383 45)⟩,⟨⟨Z277,Z3289,Z277,Z277⟩,⟨(R u21 Z1086 21),Z4760,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 (R u98 Z1846 98) 99),Z5449,(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z401,Z3454,Z401,Z401⟩,⟨Z1321,(R Z4915 u76 76),Z1321,Z1321⟩,⟨Z2046,Z5641,Z2046,Z2046⟩,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨Z665,Z3816,Z665,Z665⟩,⟨Z1505,(R Z5049 u76 76),Z1505,Z1505⟩,⟨(R Z2238 u75 75),Z5836,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3020⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3202,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z818,Z4279,Z818,Z818⟩,⟨Z1616,Z5319,Z1616,Z1616⟩,(R u109 Z2424 109)⟩,⟨⟨Z310,Z3310,Z310,Z310⟩,⟨(R u21 Z1143 21),Z4801,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1924,Z5482,Z1924,Z1924⟩,(R u20 Z2646 20)⟩,⟨⟨Z470,Z3553,Z470,Z470⟩,⟨(R u11 Z1353 11),(R Z4939 u76 76),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2062,Z5695,Z2062,Z2062⟩,Z2882⟩,⟨⟨Z708,Z3852,Z708,Z708⟩,⟨Z1533,Z5097,Z1533,Z1533⟩,⟨Z2267,Z5871,Z2267,Z2267⟩,Z3043⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3241,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z968 84),Z4450,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1648,Z5363,Z1648,Z1648⟩,Z2470⟩,⟨⟨Z336,Z3327,Z336,Z336⟩,⟨(R u84 Z1220 84),Z4855,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z1969 98),Z5519,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2751⟩,⟨⟨(R u11 Z513 11),Z3615,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u20 Z1403 20),(R Z4980 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2079,Z5749,Z2079,Z2079⟩,(R u113 Z2930 113)⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨Z1551,Z5183,Z1551,Z1551⟩,(R u109 Z2314 109),Z3079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3134 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z778,(R Z4050 u76 76),Z778,Z778⟩,⟨Z1580,Z5233,Z1580,Z1580⟩,(R u45 Z2339 45)⟩,⟨⟨Z264,Z3274,Z264,Z264⟩,⟨(R u84 Z1021 84),(R Z4734 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1808 99),Z5409,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u49 Z2497 49)⟩,⟨⟨Z383,Z3412,Z383,Z383⟩,⟨Z1287,Z4898,Z1287,Z1287⟩,⟨Z2034,Z5606,Z2034,Z2034⟩,Z2784⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,⟨Z1480,(R Z5024 u76 76),Z1480,Z1480⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5815,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3185,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z795,Z4127,Z795,Z795⟩,⟨Z1597,Z5299,Z1597,Z1597⟩,(R u45 Z2394 45)⟩,⟨⟨Z289,Z3293,Z289,Z289⟩,⟨Z1117,Z4769,Z1117,Z1117⟩,⟨(R u99 Z1853 99),Z5456,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2549 113)⟩,⟨⟨Z405,Z3470,Z405,Z405⟩,⟨Z1326,(R Z4919 u76 76),Z1326,Z1326⟩,⟨Z2050,Z5645,Z2050,Z2050⟩,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨Z683,Z3821,Z683,Z683⟩,⟨Z1513,(R Z5053 u76 76),Z1513,Z1513⟩,⟨Z2249,Z5857,Z2249,Z2249⟩,Z3024⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3207,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z825 u76 76),Z4330,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1630,Z5328,Z1630,Z1630⟩,Z2446⟩,⟨⟨Z323,Z3315,Z323,Z323⟩,⟨Z1163,Z4805,Z1163,Z1163⟩,⟨(R Z1949 u34 34),Z5494,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z481 u42 42),Z3560,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1368,(R Z4952 u76 76),Z1368,Z1368⟩,⟨Z2066,Z5721,Z2066,Z2066⟩,(R Z2889 u119 119)⟩,⟨⟨Z712,Z3856,Z712,Z712⟩,⟨Z1537,Z5122,Z1537,Z1537⟩,⟨Z2273,Z5877,Z2273,Z2273⟩,Z3048⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3250,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z988,Z4550,Z988,Z988⟩,⟨Z1658,Z5368,Z1658,Z1658⟩,Z2474⟩,⟨⟨Z343,Z3331,Z343,Z343⟩,⟨(R u84 Z1227 84),Z4870,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u55 Z1985 55),Z5560,(R u55 Z1985 55),(R u55 Z1985 55)⟩,(R Z2757 u53 53)⟩,⟨⟨(R u11 Z519 11),Z3654,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u84 Z1425 84),(R Z4987 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5757,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u11 Z741 11),Z3890,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1555,Z5189,Z1555,Z1555⟩,(R u109 Z2318 109),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3143 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R Z4058 u76 76),Z782,Z782⟩,⟨Z1585,Z5247,Z1585,Z1585⟩,(R u109 Z2359 109)⟩,⟨⟨Z268,Z3280,Z268,Z268⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),(R Z4738 u76 76),(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5416,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u113 Z2507 113)⟩,⟨⟨Z388,Z3418,Z388,Z388⟩,⟨Z1297,Z4902,Z1297,Z1297⟩,⟨Z2038,Z5621,Z2038,Z2038⟩,(R u55 Z2794 55)⟩,⟨⟨(R u109 Z651 109),Z3767,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R Z1495 u85 85),(R Z5031 u76 76),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3191,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z803,Z4171,Z803,Z803⟩,⟨Z1601,Z5305,Z1601,Z1601⟩,(R u109 Z2410 109)⟩,⟨⟨Z295,Z3298,Z295,Z295⟩,⟨Z1121,Z4787,Z1121,Z1121⟩,⟨Z1871,Z5461,Z1871,Z1871⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3510,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1333,(R Z4927 u76 76),Z1333,Z1333⟩,⟨Z2054,Z5649,Z2054,Z2054⟩,(R u55 Z2845 55)⟩,⟨⟨Z694,Z3825,Z694,Z694⟩,⟨Z1520,Z5062,Z1520,Z1520⟩,⟨Z2259,Z5861,Z2259,Z2259⟩,Z3029⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3211,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z829 u76 76),Z4350,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1636,Z5341,Z1636,Z1636⟩,Z2455⟩,⟨⟨Z328,Z3319,Z328,Z328⟩,⟨(R (R Z1179 u85 85) u119 119),Z4812,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R u98 Z1957 98),Z5499,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z485 u42 42),Z3601,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1380,(R Z4961 u76 76),Z1380,Z1380⟩,⟨Z2070,Z5729,Z2070,Z2070⟩,Z2893⟩,⟨⟨Z716,Z3861,Z716,Z716⟩,⟨Z1542,Z5161,Z1542,Z1542⟩,⟨(R u106 Z2280 106),Z5884,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3260,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1009 84),Z4607,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u98 Z1750 98),Z5372,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2480⟩,⟨⟨Z348,Z3372,Z348,Z348⟩,⟨(R Z1256 u17 17),Z4875,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u99 Z2004 99),Z5575,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2764⟩,⟨⟨(R u11 Z531 11),Z3691,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u84 Z1438 84),(R Z4997 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2953⟩,⟨⟨Z758,Z3931,Z758,Z758⟩,⟨Z1561,Z5203,Z1561,Z1561⟩,(R u109 Z2322 109),Z3090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3153,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,(R Z4086 u76 76),Z786,Z786⟩,⟨Z1589,Z5267,Z1589,Z1589⟩,(R u109 Z2363 109)⟩,⟨⟨Z272,Z3284,Z272,Z272⟩,⟨Z1076,(R Z4746 u76 76),Z1076,Z1076⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,(R u113 Z2512 113)⟩,⟨⟨Z394,Z3425,Z394,Z394⟩,⟨Z1317,(R Z4908 u76 76),Z1317,Z1317⟩,⟨Z2042,Z5628,Z2042,Z2042⟩,(R u55 Z2804 55)⟩,⟨⟨(R u109 Z659 109),Z3810,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1500,(R Z5043 u76 76),Z1500,Z1500⟩,⟨(R u99 Z2220 99),Z5830,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3003⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3198,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z4254,Z811,Z811⟩,⟨Z1605,Z5311,Z1605,Z1605⟩,(R u109 Z2420 109)⟩,⟨⟨Z299,Z3304,Z299,Z299⟩,⟨(R Z1125 u85 85),Z4793,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u109 Z1911 109),Z5472,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R u65 Z449 65),Z3522,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1338,(R Z4934 u76 76),Z1338,Z1338⟩,⟨Z2058,Z5659,Z2058,Z2058⟩,Z2854⟩,⟨⟨Z700,Z3847,Z700,Z700⟩,⟨Z1526,Z5080,Z1526,Z1526⟩,⟨(R Z2263 u42 42),Z5865,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3035⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u55 Z3222 55),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z895 20),Z4386,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1642,Z5347,Z1642,Z1642⟩,Z2460⟩,⟨⟨Z332,Z3323,Z332,Z332⟩,⟨(R u84 Z1213 84),Z4832,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1964,Z5507,Z1964,Z1964⟩,(R u113 Z2713 113)⟩,⟨⟨(R u106 Z503 106),Z3610,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1390 u75 75),(R Z4970 u76 76),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2075,Z5743,Z2075,Z2075⟩,(R u113 Z2921 113)⟩,⟨⟨Z720,Z3875,Z720,Z720⟩,⟨Z1547,Z5169,Z1547,Z1547⟩,⟨(R u45 Z2297 45),Z5889,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3064⟩⟩,⟨⟨⟨Z247,Z3264,Z247,Z247⟩,⟨(R u84 Z1013 84),Z4643,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5387,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,Z2484⟩,⟨⟨Z352,Z3378,Z352,Z352⟩,⟨(R Z1261 u17 17),Z4880,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2012,Z5583,Z2012,Z2012⟩,Z2773⟩,⟨⟨(R u11 Z536 11),Z3725,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u21 Z1452 21),(R Z5007 u76 76),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5802,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z2964⟩,⟨⟨Z770,Z3959,Z770,Z770⟩,⟨Z1571,Z5213,Z1571,Z1571⟩,(R u109 Z2326 109),Z3099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z775 u75 75),Z4010,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1577,Z5219,Z1577,Z1577⟩,(R u45 Z2332 45)⟩,⟨⟨Z261,Z3271,Z261,Z261⟩,⟨(R u84 Z1018 84),Z4702,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1798 99),Z5394,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u49 Z2492 49)⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨Z1283,Z4894,Z1283,Z1283⟩,⟨Z2031,Z5602,Z2031,Z2031⟩,Z2781⟩,⟨⟨(R u11 Z571 11),Z3732,(R u11 Z571 11),(R u11 Z571 11)⟩,⟨Z1476,(R Z5017 u76 76),Z1476,Z1476⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5811,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3173,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z791,(R Z4103 u76 76),Z791,Z791⟩,⟨Z1594,Z5288,Z1594,Z1594⟩,(R u45 Z2384 45)⟩,⟨⟨Z286,Z3290,Z286,Z286⟩,⟨Z1096,Z4762,Z1096,Z1096⟩,⟨(R u99 (R u98 Z1847 98) 99),Z5450,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z402,Z3456,Z402,Z402⟩,⟨Z1322,(R Z4916 u76 76),Z1322,Z1322⟩,⟨Z2047,Z5642,Z2047,Z2047⟩,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨Z1508,(R Z5050 u76 76),Z1508,Z1508⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,Z3021⟩⟩,⟨⟨⟨Z88,Z3204,Z88,Z88⟩,⟨Z819,Z4294,Z819,Z819⟩,⟨Z1622,Z5322,Z1622,Z1622⟩,Z2433⟩,⟨⟨Z320,Z3312,Z320,Z320⟩,⟨(R u55 (R u21 Z1144 21) 55),Z4802,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨Z1938,Z5483,Z1938,Z1938⟩,(R u20 Z2647 20)⟩,⟨⟨Z471,Z3555,Z471,Z471⟩,⟨Z1354,(R Z4941 u76 76),Z1354,Z1354⟩,⟨Z2063,Z5698,Z2063,Z2063⟩,Z2886⟩,⟨⟨Z709,Z3853,Z709,Z709⟩,⟨Z1534,Z5098,Z1534,Z1534⟩,⟨(R Z2268 u42 42),Z5873,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3044⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3243,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z969 84),Z4454,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1655,Z5364,Z1655,Z1655⟩,Z2471⟩,⟨⟨Z340,Z3328,Z340,Z340⟩,⟨(R u84 Z1221 84),Z4858,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1970,Z5528,Z1970,Z1970⟩,Z2754⟩,⟨⟨(R u11 Z516 11),Z3618,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u20 Z1405 20),(R Z4982 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2080,Z5750,Z2080,Z2080⟩,(R u113 Z2933 113)⟩,⟨⟨(R u11 Z729 11),Z3887,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1552,Z5184,Z1552,Z1552⟩,(R u109 Z2315 109),Z3080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3137 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,(R Z4051 u76 76),Z779,Z779⟩,⟨Z1581,Z5241,Z1581,Z1581⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z265,Z3276,Z265,Z265⟩,⟨(R u84 Z1022 84),(R Z4735 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1809 99),Z5411,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u49 Z2502 49)⟩,⟨⟨Z384,Z3413,Z384,Z384⟩,⟨Z1288,Z4899,Z1288,Z1288⟩,⟨Z2035,Z5616,Z2035,Z2035⟩,Z2785⟩,⟨⟨(R u45 Z622 45),Z3760,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1485,(R Z5025 u76 76),Z1485,Z1485⟩,⟨(R u106 Z2181 106),Z5823,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u106 Z2984 106)⟩⟩,⟨⟨⟨Z35,Z3186,Z35,Z35⟩,⟨Z798,Z4131,Z798,Z798⟩,⟨Z1598,Z5302,Z1598,Z1598⟩,(R u45 Z2396 45)⟩,⟨⟨Z291,Z3295,Z291,Z291⟩,⟨Z1118,Z4775,Z1118,Z1118⟩,⟨(R u98 Z1855 98),Z5458,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z406,Z3471,Z406,Z406⟩,⟨Z1327,(R Z4920 u76 76),Z1327,Z1327⟩,⟨Z2051,Z5646,Z2051,Z2051⟩,Z2840⟩,⟨⟨Z685,Z3822,Z685,Z685⟩,⟨Z1515,(R Z5054 u76 76),Z1515,Z1515⟩,⟨Z2250,Z5858,Z2250,Z2250⟩,Z3025⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3208,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z826 u76 76),Z4334,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1631,Z5329,Z1631,Z1631⟩,Z2452⟩,⟨⟨Z324,Z3316,Z324,Z324⟩,⟨Z1172,Z4808,Z1172,Z1172⟩,⟨(R u98 Z1951 98),Z5495,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z482 u42 42),Z3561,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,(R Z4954 u76 76),Z1371,Z1371⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,(R Z2890 u119 119)⟩,⟨⟨Z713,Z3857,Z713,Z713⟩,⟨Z1538,Z5123,Z1538,Z1538⟩,⟨Z2274,Z5879,Z2274,Z2274⟩,Z3049⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3256,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u20 Z1000 20),Z4570,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5369,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2477⟩,⟨⟨Z344,Z3332,Z344,Z344⟩,⟨Z1232,Z4871,Z1232,Z1232⟩,⟨(R u55 Z1987 55),Z5561,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R Z2759 u53 53)⟩,⟨⟨(R u11 Z520 11),Z3671,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u84 Z1429 84),(R Z4988 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5760,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2946⟩,⟨⟨Z748,Z3895,Z748,Z748⟩,⟨Z1556,Z5191,Z1556,Z1556⟩,(R u109 Z2319 109),Z3084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u109 Z3145 109),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z783,(R Z4066 u76 76),Z783,Z783⟩,⟨Z1586,Z5264,Z1586,Z1586⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z269,Z3281,Z269,Z269⟩,⟨(R (R u21 Z1047 21) u53 53),(R Z4742 u76 76),(R (R u21 Z1047 21) u53 53),(R (R u21 Z1047 21) u53 53)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5425,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u113 Z2508 113)⟩,⟨⟨Z389,Z3420,Z389,Z389⟩,⟨Z1298,(R Z4904 u76 76),Z1298,Z1298⟩,⟨Z2039,Z5624,Z2039,Z2039⟩,(R u55 Z2795 55)⟩,⟨⟨(R u109 Z653 109),Z3769,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R Z1497 u85 85),(R Z5032 u76 76),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u11 Z2196 11),Z5827,(R u11 Z2196 11),(R u11 Z2196 11)⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3193,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z805,Z4195,Z805,Z805⟩,⟨Z1602,Z5307,Z1602,Z1602⟩,(R u109 Z2411 109)⟩,⟨⟨Z296,Z3301,Z296,Z296⟩,⟨Z1122,Z4788,Z1122,Z1122⟩,⟨(R u109 Z1899 109),Z5462,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u65 Z437 65),Z3517,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,(R Z4931 u76 76),Z1335,Z1335⟩,⟨Z2055,Z5651,Z2055,Z2055⟩,(R u55 Z2848 55)⟩,⟨⟨Z697,Z3842,Z697,Z697⟩,⟨Z1521,Z5072,Z1521,Z1521⟩,⟨Z2260,Z5862,Z2260,Z2260⟩,Z3031⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u55 Z3216 55),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4354,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1638,Z5343,Z1638,Z1638⟩,Z2456⟩,⟨⟨Z329,Z3320,Z329,Z329⟩,⟨(R Z1180 u119 119),Z4820,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1960,Z5502,Z1960,Z1960⟩,(R u84 Z2674 84)⟩,⟨⟨Z491,Z3602,Z491,Z491⟩,⟨Z1382,(R Z4962 u76 76),Z1382,Z1382⟩,⟨Z2072,Z5739,Z2072,Z2072⟩,(R u49 Z2895 49)⟩,⟨⟨Z717,Z3866,Z717,Z717⟩,⟨Z1543,Z5164,Z1543,Z1543⟩,⟨(R u106 Z2282 106),Z5885,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3053⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3261 u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1010 84),Z4634,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z1751 98),Z5376,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2481⟩,⟨⟨Z349,Z3373,Z349,Z349⟩,⟨(R Z1257 u17 17),Z4877,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2007,Z5577,Z2007,Z2007⟩,Z2768⟩,⟨⟨(R u11 Z533 11),Z3692,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨Z1447,(R Z4999 u76 76),Z1447,Z1447⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5790,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z2957⟩,⟨⟨Z759,Z3939,Z759,Z759⟩,⟨Z1562,Z5210,Z1562,Z1562⟩,(R u109 Z2323 109),Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R Z4090 u76 76),Z787,Z787⟩,⟨Z1590,Z5273,Z1590,Z1590⟩,(R u109 Z2364 109)⟩,⟨⟨Z273,Z3285,Z273,Z273⟩,⟨(R u21 Z1080 21),(R Z4747 u76 76),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1840 u34 34) u35 35),Z5438,(R (R Z1840 u34 34) u35 35),(R (R Z1840 u34 34) u35 35)⟩,(R u113 Z2514 113)⟩,⟨⟨Z395,Z3427,Z395,Z395⟩,⟨Z1318,(R Z4910 u76 76),Z1318,Z1318⟩,⟨Z2043,Z5638,Z2043,Z2043⟩,(R u55 Z2805 55)⟩,⟨⟨(R u109 Z660 109),Z3811,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1502,(R Z5046 u76 76),Z1502,Z1502⟩,⟨(R u99 Z2223 99),Z5831,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3005⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3199,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z812,Z4270,Z812,Z812⟩,⟨Z1606,Z5315,Z1606,Z1606⟩,(R u109 Z2421 109)⟩,⟨⟨Z300,Z3307,Z300,Z300⟩,⟨(R Z1126 u85 85),Z4794,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u109 Z1912 109),Z5473,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u65 Z452 65),Z3524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1339,(R Z4936 u76 76),Z1339,Z1339⟩,⟨Z2059,Z5661,Z2059,Z2059⟩,Z2877⟩,⟨⟨Z702,Z3848,Z702,Z702⟩,⟨Z1528,Z5085,Z1528,Z1528⟩,⟨(R Z2264 u42 42),Z5866,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3037⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u55 Z3229 55),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z920 84),Z4390,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1644,Z5348,Z1644,Z1644⟩,Z2461⟩,⟨⟨Z333,Z3324,Z333,Z333⟩,⟨(R u84 Z1214 84),Z4833,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1966,Z5508,Z1966,Z1966⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨(R u106 Z504 106),Z3612,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1392 u75 75),(R Z4974 u76 76),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2076,Z5745,Z2076,Z2076⟩,(R u113 Z2924 113)⟩,⟨⟨Z721,Z3880,Z721,Z721⟩,⟨Z1548,Z5179,Z1548,Z1548⟩,⟨(R u45 Z2311 45),Z5890,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3065⟩⟩,⟨⟨⟨Z249,Z3266,Z249,Z249⟩,⟨(R u84 Z1014 84),Z4678,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5389,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z2485⟩,⟨⟨Z353,Z3380,Z353,Z353⟩,⟨Z1262,Z4881,Z1262,Z1262⟩,⟨(R u99 Z2016 99),Z5584,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2774⟩,⟨⟨(R u11 Z537 11),Z3726,(R u11 Z537 11),(R u11 Z537 11)⟩,⟨(R u21 Z1458 21),(R Z5008 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5803,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R Z2967 u42 42)⟩,⟨⟨(R Z771 u75 75),Z3967,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1572,Z5214,Z1572,Z1572⟩,(R u109 Z2327 109),Z3100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 Z3108 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z776 u75 75),Z4019,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1578,Z5220,Z1578,Z1578⟩,(R u45 Z2333 45)⟩,⟨⟨Z262,Z3272,Z262,Z262⟩,⟨(R u84 Z1019 84),Z4706,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1799 99),Z5404,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u49 Z2493 49)⟩,⟨⟨Z381,Z3388,Z381,Z381⟩,⟨Z1285,Z4895,Z1285,Z1285⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,Z2782⟩,⟨⟨(R u11 Z572 11),Z3733,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨Z1477,(R Z5021 u76 76),Z1477,Z1477⟩,⟨(R u106 Z2178 106),Z5812,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z792,(R Z4106 u76 76),Z792,Z792⟩,⟨Z1595,Z5290,Z1595,Z1595⟩,(R u45 Z2385 45)⟩,⟨⟨Z287,Z3291,Z287,Z287⟩,⟨Z1102,Z4764,Z1102,Z1102⟩,⟨(R u99 (R u98 Z1848 98) 99),Z5452,(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,Z2522⟩,⟨⟨Z403,Z3460,Z403,Z403⟩,⟨Z1323,(R Z4917 u76 76),Z1323,Z1323⟩,⟨Z2048,Z5643,Z2048,Z2048⟩,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨Z676,Z3818,Z676,Z676⟩,⟨Z1509,(R Z5051 u76 76),Z1509,Z1509⟩,⟨Z2247,Z5854,Z2247,Z2247⟩,Z3022⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3205,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z823,Z4318,Z823,Z823⟩,⟨Z1627,Z5325,Z1627,Z1627⟩,Z2435⟩,⟨⟨Z321,Z3313,Z321,Z321⟩,⟨(R u55 (R u21 Z1145 21) 55),Z4803,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨Z1940,Z5484,Z1940,Z1940⟩,(R u20 Z2648 20)⟩,⟨⟨Z476,Z3557,Z476,Z476⟩,⟨(R u11 Z1357 11),(R Z4943 u76 76),(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨Z2064,Z5704,Z2064,Z2064⟩,(R Z2887 u119 119)⟩,⟨⟨Z710,Z3854,Z710,Z710⟩,⟨Z1535,Z5100,Z1535,Z1535⟩,⟨(R u106 Z2269 106),Z5874,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3046⟩⟩,⟨⟨⟨Z194,Z3244,Z194,Z194⟩,⟨(R u84 Z970 84),Z4523,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1656,Z5365,Z1656,Z1656⟩,Z2472⟩,⟨⟨Z341,Z3329,Z341,Z341⟩,⟨(R u84 Z1225 84),Z4859,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1974,Z5553,Z1974,Z1974⟩,(R Z2755 u53 53)⟩,⟨⟨(R u11 Z517 11),Z3619,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u20 Z1414 20),(R Z4985 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2081,Z5751,Z2081,Z2081⟩,(R u113 Z2934 113)⟩,⟨⟨(R u11 Z730 11),Z3888,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,(R u109 Z2316 109),Z3081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3139 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,(R Z4054 u76 76),Z780,Z780⟩,⟨Z1582,Z5243,Z1582,Z1582⟩,(R u109 Z2357 109)⟩,⟨⟨Z266,Z3278,Z266,Z266⟩,⟨(R u21 Z1025 21),(R Z4736 u76 76),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u99 Z1810 99),Z5413,(R u99 Z1810 99),(R u99 Z1810 99)⟩,(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩,⟨⟨Z386,Z3415,Z386,Z386⟩,⟨Z1294,Z4900,Z1294,Z1294⟩,⟨Z2036,Z5619,Z2036,Z2036⟩,Z2786⟩,⟨⟨(R u45 Z634 45),Z3763,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1486,(R Z5027 u76 76),Z1486,Z1486⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5824,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u106 Z2986 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,Z4159,Z799,Z799⟩,⟨Z1599,Z5303,Z1599,Z1599⟩,(R u45 Z2397 45)⟩,⟨⟨Z293,Z3296,Z293,Z293⟩,⟨Z1119,Z4780,Z1119,Z1119⟩,⟨(R u98 Z1856 98),Z5459,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3472,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1331,(R Z4922 u76 76),Z1331,Z1331⟩,⟨Z2052,Z5647,Z2052,Z2052⟩,(R u55 Z2842 55)⟩,⟨⟨Z688,Z3823,Z688,Z688⟩,⟨Z1516,(R Z5056 u76 76),Z1516,Z1516⟩,⟨Z2251,Z5859,Z2251,Z2251⟩,Z3026⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3209,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z827,Z4335,Z827,Z827⟩,⟨Z1633,Z5331,Z1633,Z1633⟩,Z2453⟩,⟨⟨Z325,Z3317,Z325,Z325⟩,⟨(R (R Z1177 u85 85) u119 119),Z4809,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z1953,Z5497,Z1953,Z1953⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z483 u42 42),Z3589,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1374,(R Z4957 u76 76),Z1374,Z1374⟩,⟨Z2068,Z5727,Z2068,Z2068⟩,(R Z2891 u119 119)⟩,⟨⟨Z714,Z3858,Z714,Z714⟩,⟨Z1539,Z5144,Z1539,Z1539⟩,⟨Z2276,Z5880,Z2276,Z2276⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3258 u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1006 20),Z4603,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5370,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2478⟩,⟨⟨Z346,Z3337,Z346,Z346⟩,⟨Z1235,Z4872,Z1235,Z1235⟩,⟨(R u55 Z1993 55),Z5562,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2760⟩,⟨⟨(R u11 Z522 11),Z3689,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u84 Z1431 84),(R Z4991 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5775,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2947⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,⟨Z1557,Z5197,Z1557,Z1557⟩,(R u109 Z2320 109),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3147 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z784,(R Z4067 u76 76),Z784,Z784⟩,⟨Z1587,Z5265,Z1587,Z1587⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z270,Z3282,Z270,Z270⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),(R Z4743 u76 76),(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5427,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 Z2510 113)⟩,⟨⟨Z390,Z3422,Z390,Z390⟩,⟨Z1307,(R Z4906 u76 76),Z1307,Z1307⟩,⟨Z2040,Z5626,Z2040,Z2040⟩,(R u55 Z2796 55)⟩,⟨⟨(R u109 Z654 109),Z3771,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1498 u85 85),(R Z5035 u76 76),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u11 Z2199 11),Z5828,(R u11 Z2199 11),(R u11 Z2199 11)⟩,Z2994⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3195,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z806,Z4219,Z806,Z806⟩,⟨Z1603,Z5308,Z1603,Z1603⟩,(R u109 Z2412 109)⟩,⟨⟨Z297,Z3302,Z297,Z297⟩,⟨(R Z1123 u85 85),Z4790,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u109 Z1905 109),Z5463,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2575⟩,⟨⟨(R u65 Z440 65),Z3519,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z4932 u76 76),Z1336,Z1336⟩,⟨Z2056,Z5652,Z2056,Z2056⟩,(R u55 Z2849 55)⟩,⟨⟨Z698,Z3843,Z698,Z698⟩,⟨Z1524,Z5077,Z1524,Z1524⟩,⟨Z2261,Z5863,Z2261,Z2261⟩,Z3032⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3218,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1640,Z5344,Z1640,Z1640⟩,Z2457⟩,⟨⟨Z330,Z3321,Z330,Z330⟩,⟨(R (R Z1181 u85 85) u119 119),Z4823,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R u98 Z1962 98),Z5504,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2675⟩,⟨⟨(R u106 Z492 106),Z3608,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,(R Z4965 u76 76),Z1385,Z1385⟩,⟨Z2073,Z5740,Z2073,Z2073⟩,(R u49 Z2902 49)⟩,⟨⟨Z718,Z3868,Z718,Z718⟩,⟨Z1545,Z5167,Z1545,Z1545⟩,⟨Z2285,Z5886,Z2285,Z2285⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3262 u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1011 84),Z4635,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5384,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,Z2482⟩,⟨⟨Z350,Z3375,Z350,Z350⟩,⟨(R Z1259 u17 17),Z4878,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u99 Z2008 99),Z5579,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2770⟩,⟨⟨(R u11 Z534 11),Z3694,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨Z1448,(R Z5003 u76 76),Z1448,Z1448⟩,⟨(R u106 Z2165 106),Z5792,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2959⟩,⟨⟨Z760,Z3943,Z760,Z760⟩,⟨Z1563,Z5211,Z1563,Z1563⟩,(R u109 Z2324 109),Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3163,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z788,(R Z4091 u76 76),Z788,Z788⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,(R u109 Z2365 109)⟩,⟨⟨Z275,Z3286,Z275,Z275⟩,⟨(R u21 Z1084 21),Z4753,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R Z1843 u35 35),Z5442,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2515 113)⟩,⟨⟨Z399,Z3428,Z399,Z399⟩,⟨Z1319,(R Z4912 u76 76),Z1319,Z1319⟩,⟨Z2044,Z5639,Z2044,Z2044⟩,(R u55 Z2806 55)⟩,⟨⟨(R u109 Z663 109),Z3813,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R Z5047 u76 76),Z1503,Z1503⟩,⟨(R u99 Z2229 99),Z5832,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z813,Z4271,Z813,Z813⟩,⟨Z1609,Z5316,Z1609,Z1609⟩,(R u109 Z2422 109)⟩,⟨⟨Z308,Z3308,Z308,Z308⟩,⟨Z1129,Z4795,Z1129,Z1129⟩,⟨(R u109 Z1917 109),Z5477,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R Z455 u75 75),Z3525,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1340,(R Z4937 u76 76),Z1340,Z1340⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,Z2880⟩,⟨⟨Z703,Z3849,Z703,Z703⟩,⟨Z1530,Z5090,Z1530,Z1530⟩,⟨(R Z2265 u42 42),Z5867,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3038⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3234,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z934,Z4399,Z934,Z934⟩,⟨Z1646,Z5352,Z1646,Z1646⟩,Z2466⟩,⟨⟨Z334,Z3325,Z334,Z334⟩,⟨(R u84 Z1215 84),Z4838,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u98 Z1967 98),Z5515,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2734⟩,⟨⟨(R u106 Z505 106),Z3613,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1393 u75 75),(R Z4975 u76 76),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2077,Z5746,Z2077,Z2077⟩,(R u113 Z2927 113)⟩,⟨⟨Z722,Z3881,Z722,Z722⟩,⟨Z1549,Z5180,Z1549,Z1549⟩,(R u45 Z2312 45),Z3077⟩⟩,⟨⟨⟨Z256,Z3268,Z256,Z256⟩,⟨(R u84 Z1015 84),Z4679,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5391,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2486⟩,⟨⟨Z355,Z3382,Z355,Z355⟩,⟨Z1264,Z4889,Z1264,Z1264⟩,⟨(R u99 Z2021 99),Z5588,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2775⟩,⟨⟨(R u11 Z538 11),Z3727,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u21 Z1464 21),(R Z5009 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5804,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,Z2968⟩,⟨⟨(R Z772 u75 75),Z3971,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1573,Z5216,Z1573,Z1573⟩,(R u109 Z2328 109),Z3101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529141 ok529141)
