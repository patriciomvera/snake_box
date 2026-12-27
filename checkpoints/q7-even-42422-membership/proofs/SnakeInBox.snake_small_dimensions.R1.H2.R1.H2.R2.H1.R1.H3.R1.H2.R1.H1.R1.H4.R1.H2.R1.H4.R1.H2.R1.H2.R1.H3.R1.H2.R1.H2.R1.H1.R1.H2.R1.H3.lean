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
private def s529665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 57349) (lf 57349)) (node (lf 1008911880453079196) (lf 9150485859658302554128) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 9298167919530025418806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9445746397715736690848)) (node (node (lf 95117487743115) (lf 3211543) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226791) (lf 9150404801462079504412) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769868) (lf 9371873843126332932172) (lf 990906280989769868) (lf 990906280989769868)) (lf 9298240007368016167116)) (node (node (lf 114910844690577) (lf 3375457) (lf 114910844690577) (lf 114910844690577)) (node (lf 65425170161715) (lf 9371909846634584522782) (lf 65425170161715) (lf 65425170161715)) (lf 8855446076609772716176) (lf 16980582645)) (node (node (lf 85835946946058649289785356) (lf 918829992434565166) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021045) (lf 9371810776238875213870) (lf 139100906021045) (lf 139100906021045)) (lf 1826971) (lf 16980599019))) (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (node (lf 860209) (lf 9372062961325334003728) (lf 860209) (lf 860209)) (node (lf 9445602264933595545760) (lf 8855446063959214129210) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1876069)) (node (node (lf 7527046286980775231620) (lf 3162411) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460881) (lf 9150359766565317345310) (lf 12953460881) (lf 12953460881)) (node (lf 14966972559) (lf 9150593984532266614870) (lf 14966972559) (lf 14966972559)) (lf 139654084772046)) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 7527091331768779194412) (lf 4362543129) (lf 4362543129)) (lf 134155184308372) (lf 113039213253971786519461942)) (node (node (lf 2214846479) (lf 1008923975214694486) (lf 2214846479) (lf 2214846479)) (node (lf 9298023808193998979228) (lf 9150593962542034059310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1810589) (lf 139105067180221))) (node (node (node (lf 1122439) (lf 3162371) (lf 1122439) (lf 1122439)) (node (lf 1908921) (lf 1135002771930857496) (lf 1908921) (lf 1908921)) (node (lf 14362935430) (lf 8855365002464456196160) (lf 14362935430) (lf 14362935430)) (lf 16712016101)) (node (node (lf 87420906365063) (lf 3244351) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213631667) (lf 7527091324072197799966) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 1310752) (lf 62128917192781) (lf 62128917192781)) (lf 17248952553)) (node (node (lf 5838921753) (lf 3342711) (lf 5838921753) (lf 5838921753)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 105016045559963) (lf 105016045559963)) (lf 66526426882073) (lf 1144050111280234678)) (node (node (lf 18144022470681) (lf 6715326490739862650896) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251527134608856891438) (lf 9298023803242437673012) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 17114587343) (lf 2089087))) (node (node (node (lf 10403029131) (lf 3260685) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 1135019264605519896) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 9150503904843137646664) (lf 13758980235) (lf 13758980235)) (lf 110016824881924623630630988)) (node (node (lf 18143082831885) (lf 3359055) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702859460787) (lf 7527172388865490616350) (lf 134702859460787) (lf 134702859460787)) (lf 123709085573321) (lf 16577880275)) (node (node (lf 84628054252200188107194376) (lf 783715955024183312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064438813) (lf 9371765740242601426990) (lf 33539064438813) (lf 33539064438813)) (lf 136903762043081) (lf 136905775456473)) (node (node (lf 87046201075363972919820312) (lf 9150368766067990708240) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 105015911243935) (lf 8265042165009354391606) (lf 105015911243935) (lf 105015911243935)) (lf 141302345490641) (lf 17114783967)))) (node (node (node (node (lf 155655) (lf 70926621089889) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 8855355968876922372112) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 9372080996614564446262) (lf 106115691421857) (lf 106115691421857)) (lf 942181)) (node (node (lf 95117487743109) (lf 3326231) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477615) (lf 9371810766343270563868) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472298815628) (lf 9150593979034708475980) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 3195235) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015777091763) (lf 9298239963929923944478) (lf 105015777091763) (lf 105015777091763)) (lf 1728659) (lf 16980549861)) (node (node (lf 86322065875085) (lf 918834390481076278) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472885) (lf 9298059828740921819182) (lf 139101174472885) (lf 139101174472885)) (lf 2056395) (lf 16846250171))) (node (node (node (lf 1409392645) (lf 141304224751809) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 819741997224149016) (lf 1450151) (lf 1450151)) (node (lf 178127595208776) (lf 9372062984415078187066) (lf 178127595208776) (lf 178127595208776)) (lf 15906709733)) (node (node (lf 25840603766799) (lf 3309867) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9372062999808240975958) (lf 53331750412365) (lf 53331750412365)) (lf 139653681889454)) (node (node (lf 29139004465157) (lf 3178869) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 9297996777246626889772) (lf 16711622839) (lf 16711622839)) (lf 14564384979) (lf 140204444672243)) (node (node (lf 88521357615247) (lf 1144037461594194016) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244511) (lf 9298239972726016966702) (lf 35738356244511) (lf 35738356244511)) (lf 6510338135) (lf 141304224653501))) (node (node (node (lf 4899151881) (lf 3227907) (lf 4899151881) (lf 4899151881)) (node (lf 7181131821) (lf 1008906378532012056) (lf 7181131821) (lf 7181131821)) (node (lf 12101532535098593320968) (lf 9298122889031309770816) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16712016073)) (node (node (lf 113810124972175) (lf 3375425) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 8855256897381701435422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 1704016) (lf 53331750363153) (lf 53331750363153)) (lf 141303419347153)) (node (node (lf 5838921735) (lf 3219847) (lf 5838921735) (lf 5838921735)) (node (lf 105015911276699) (lf 9150548925446248644652) (lf 105015911276699) (lf 105015911276699)) (lf 66526426767385) (lf 70926621139033)) (node (node (lf 35736342749209) (lf 7895918111459421437968) (lf 35736342749209) (lf 35736342749209)) (node (lf 96114251522628260181950494) (lf 8855446060660679245876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 53332690018385) (lf 14093889002893577273406))) (node (node (node (lf 15944059559941) (lf 3211535) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 1080987063388209176) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (lf 110016824868412175078228012)) (node (node (lf 44532435656717) (lf 3244369) (lf 44532435656717) (lf 44532435656717)) (node (lf 134702591025301) (lf 9371846796239801221150) (lf 134702591025301) (lf 134702591025301)) (lf 132505178595473) (lf 2007157)) (node (node (lf 12550643867) (lf 100066497314840) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 8264979110216524578862) (lf 33538661785629) (lf 33538661785629)) (lf 136904298930377) (lf 141303956283577)) (node (node (lf 88521357631633) (lf 9150404794865009737744) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551833775) (lf 8855355989767643299894) (lf 140200551833775) (lf 140200551833775)) (lf 123709890961569) (lf 2105473)))) (node (node (node (node (lf 1138821) (lf 116061638510497148659695712) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 9150512881256066826256) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744817) (lf 8855301948771138011194) (lf 141300197744817) (lf 141300197744817)) (lf 1594336947366314084)) (node (node (lf 112711552868493) (lf 3490077) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9150548916650155622428) (lf 7583703057) (lf 7583703057)) (node (lf 14027448523) (lf 9372026965513663807564) (lf 14027448523) (lf 14027448523)) (lf 16175161519)) (node (node (lf 172051) (lf 3457383) (lf 172051) (lf 172051)) (node (lf 135802505322675) (lf 6862972516317008347180) (lf 135802505322675) (lf 135802505322675)) (lf 14832836757) (lf 2023543)) (node (node (lf 103914654638229) (lf 1008908582051905594) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971885) (lf 9150503890549486485550) (lf 139100905971885) (lf 139100905971885)) (lf 6510321741) (lf 70926889558125))) (node (node (node (lf 9463472261) (lf 141303956119745) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 1008893184392282136) (lf 1450149) (lf 1450149)) (node (lf 178127595208708) (lf 9298059838636526469184) (lf 178127595208708) (lf 178127595208708)) (lf 16443547813)) (node (node (lf 43433863536647) (lf 3227955) (lf 43433863536647) (lf 43433863536647)) (node (lf 11289668611578937106450) (lf 7895990176750040891422) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 62127843434569) (lf 9298276029010826690656) (lf 62127843434569) (lf 62127843434569)) (lf 13577380161132188991568)) (node (node (lf 10182836931262867980292) (lf 3309941) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 7896071249239915102252) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16577667287) (lf 136905775308983)) (node (node (lf 122608365609119) (lf 963849490866044944) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956063) (lf 7379517383576880857140) (lf 69823350956063) (lf 69823350956063)) (lf 8523604047) (lf 139104664395965))) (node (node (node (lf 13490004101) (lf 3293443) (lf 13490004101) (lf 13490004101)) (node (lf 1342130966965354506) (lf 1008911876090232856) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15638143177) (lf 9371954901322555981888) (lf 15638143177) (lf 15638143177)) (lf 1941739)) (node (node (lf 113811198828687) (lf 3178821) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325255864371) (lf 8855274911780210950174) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553310987325458780586000) (lf 2015350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986913395)) (node (node (lf 10256777044238889271302) (lf 3473791) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 1126004373065261210) (lf 9371954890327439704108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 12691900403601495359512) (lf 113643749955258445145505848)) (node (node (lf 35736342732825) (lf 9297870661063897497616) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117051) (lf 7896044233139708969014) (lf 140200686117051) (lf 140200686117051)) (lf 70925010280481) (lf 17249067255))) (node (node (node (lf 42334217805837) (lf 3326223) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1135043453861691416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315496973) (lf 9298167929425630068808) (lf 7315496973) (lf 7315496973)) (lf 132507057823949)) (node (node (lf 97317584773263) (lf 3359063) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (lf 132506252353737) (lf 13724936103172250681396)) (node (node (lf 12550627475) (lf 1008895937332641822) (lf 12550627475) (lf 12550627475)) (node (lf 95509714830349899919687724) (lf 9371783754641110941742) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1827037) (lf 9445854497302812360888)) (node (node (lf 123705863954577) (lf 7600923328666862616592) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751483038) (lf 9371873831031705026614) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141302345441489) (lf 70927023841345)))) (node (node (node (node (lf 1204359) (lf 116061638501487749844697152) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 9371954874934276915216) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 9371864826031473524794) (lf 141300197728417) (lf 141300197728417)) (lf 1990891)) (node (node (lf 6346382602072256233604) (lf 3293473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 9372080982320913285148) (lf 16174686383) (lf 16174686383)) (node (lf 14027448463) (lf 9298167932724164952142) (lf 14027448463) (lf 14027448463)) (lf 17114685647)) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287311026) (lf 8264925065921484406828) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 120960776290452) (lf 66528440148023)) (node (node (lf 121506572181645) (lf 1008916278633300040) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697964) (lf 9298086850338686091310) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16980386013) (lf 68727329366077))) (node (node (node (lf 11074183301) (lf 9482770506747171569856) (lf 11074183301) (lf 11074183301)) (node (lf 1515697) (lf 1008900880973791256) (lf 1515697) (lf 1515697)) (node (lf 14430101639) (lf 8855355995265201438784) (lf 14430101639) (lf 14430101639)) (lf 8121098345)) (node (node (lf 81605370723237347941498886) (lf 3178813) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289920815357227327506) (lf 9371729702649489375262) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 62127843434513) (lf 9372081032898448162936) (lf 62127843434513) (lf 62127843434513)) (lf 16175177961)) (node (node (lf 810733704834072708) (lf 3228023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094124083) (lf 9298023798844391161900) (lf 4094124083) (lf 4094124083)) (lf 1777753) (lf 1144050661371822294)) (node (node (lf 8191210140627843104910) (lf 5829873768000938803216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705567) (lf 7379535397975390371892) (lf 69823216705567) (lf 69823216705567)) (lf 15101321375) (lf 9445872513900345000124))) (node (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 7315365933) (lf 1008916274136809496) (lf 7315365933) (lf 7315365933)) (node (lf 1044953874766045320) (lf 9298276011418640646208) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1941613)) (node (node (lf 7600842271574581174410) (lf 3293509) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299797) (lf 8265006123018195828766) (lf 64325524299797) (lf 64325524299797)) (lf 114912858317001) (lf 16846332147)) (node (node (lf 5972893717) (lf 3211649) (lf 5972893717) (lf 5972893717)) (node (lf 35738222026797) (lf 7527091332868290822190) (lf 35738222026797) (lf 35738222026797)) (lf 14564384969) (lf 136905775554745)) (node (node (lf 53330676293661) (lf 9297933711458680799248) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117023) (lf 7896071254737473241142) (lf 140200686117023) (lf 140200686117023)) (lf 106390194929471083827036192) (lf 141304358756543))) (node (node (node (lf 81000834017453136398098442) (lf 3277077) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 9298276015816687157320) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590605)) (node (node (lf 114908697043081) (lf 3277145) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 8855364983772758523934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8265082710607389065360) (lf 139104933028083)) (node (node (lf 18143888187405) (lf 864785697394393132) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187757) (lf 8265006131814288850990) (lf 106115557187757) (lf 106115557187757)) (lf 1810587) (lf 9445854496202495295672)) (node (node (lf 123708011454621) (lf 9298023783451228373008) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583869) (lf 9298122883533751631926) (lf 70922862583869) (lf 70922862583869)) (lf 9445746397716005191888) (lf 70927023743073))))) (node (node (node (node (node (lf 90117) (lf 70926889525345) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 9371846788543219826704) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288176160) (lf 9371954895824997842998) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9445746396616225063072)) (node (node (lf 112709673787531) (lf 3227927) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419407) (lf 7527109337371195686940) (lf 11745419407) (lf 11745419407)) (node (lf 1062963875027697804) (lf 8855401037858544992332) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9298240007368016167084)) (node (node (lf 6493974569610265067656) (lf 3440993) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3691405351) (lf 8855446048566051340318) (lf 3691405351) (lf 3691405351)) (lf 1728595) (lf 139104933028021)) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 7527172397661583638574) (lf 139100906021037) (lf 139100906021037)) (lf 1728715) (lf 16980598971))) (node (node (node (lf 729663413244969092) (lf 141304358772929) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 860217) (lf 963856087935844376) (lf 860217) (lf 860217)) (node (lf 9445602264933595480224) (lf 9150593969139103825978) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7852630117)) (node (node (lf 7527046286980976582788) (lf 3195179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174817457) (lf 9297933719155262193694) (lf 16174817457) (lf 16174817457)) (node (lf 1695887) (lf 9298167937122211463254) (lf 1695887) (lf 1695887)) (lf 139654084772014)) (node (node (lf 15944596496403) (lf 3441009) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639513) (lf 7896026213243641315372) (lf 8120639513) (lf 8120639513)) (lf 1761367) (lf 113038991888536552793096246)) (node (node (lf 4228128799) (lf 1080987066810892384) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 141304224719085))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 1908873) (lf 1008905279020367896) (lf 1908873) (lf 1908873)) (node (lf 14362984582) (lf 9150512907644345892928) (lf 14362984582) (lf 14362984582)) (lf 15638241481)) (node (node (lf 96216999387271) (lf 3277119) (lf 96216999387271) (lf 96216999387271)) (node (lf 133603213598867) (lf 7600878300367170224158) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395921) (lf 1458226) (lf 53331750395921) (lf 53331750395921)) (lf 17248952529)) (node (node (lf 3691241491) (lf 3375481) (lf 3691241491) (lf 3691241491)) (node (lf 138001528627387) (lf 8855355984270085161004) (lf 138001528627387) (lf 138001528627387)) (lf 66526963769417) (lf 2039929)) (node (node (lf 18144022470673) (lf 6862900443329807499280) (lf 18144022470673) (lf 18144022470673)) (node (lf 96114251527134608856891422) (lf 8265042163909842763828) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 14966972575) (lf 70927023792191))) (node (node (node (lf 13624254603) (lf 3293453) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1144026463994478616) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 9298077857433082495048) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630630956)) (node (node (lf 44531361898509) (lf 3490127) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (lf 132505178595529) (lf 16577880243)) (node (node (lf 3959660571) (lf 1008895936393117712) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 7084387489496965791790) (lf 68723570860077) (lf 68723570860077)) (lf 15101272265) (lf 136905775325369)) (node (node (lf 87046201075363972919820304) (lf 9297942718657935556624) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866543) (lf 7600977392753112088630) (lf 140200551866543) (lf 140200551866543)) (lf 123710025113761) (lf 17114783935)))) (node (node (node (node (lf 155659) (lf 70926621089857) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 9150503874056812068880) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 7379562422871689527354) (lf 141300197744829) (lf 141300197744829)) (lf 876647)) (node (node (lf 112709673787525) (lf 3408153) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477613) (lf 7527172387765978988572) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (lf 9298240007367613317292)) (node (node (lf 7674638256168252850312) (lf 3228003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669491) (lf 9372026940224896368670) (lf 135802102669491) (lf 135802102669491)) (lf 14564352149) (lf 16980549813)) (node (node (lf 103914386186389) (lf 963870386754863158) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 9371846805035894243374) (lf 139101174472877) (lf 139101174472877)) (lf 1663131) (lf 9372081034555501134010))) (node (node (node (lf 106501) (lf 141304224686305) (lf 106501) (lf 106501)) (node (lf 1515687) (lf 864777994168942616) (lf 1515687) (lf 1515687)) (node (lf 178125984563204) (lf 7527172407557188288576) (lf 178125984563204) (lf 178125984563204)) (lf 16443580645)) (node (node (lf 43432789811215) (lf 3326251) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 7379481342685233922078) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434573) (lf 9150666047623862812768) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 83417800140907063963435012) (lf 3195253) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 7379562415175108132908) (lf 12953526453) (lf 12953526453)) (lf 135804250415315) (lf 136905775538391)) (node (node (lf 105014166282395) (lf 711647907975200784) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956091) (lf 9372026949020989390894) (lf 69823350956091) (lf 69823350956091)) (lf 6510338127) (lf 141304224522429))) (node (node (node (lf 9731907719) (lf 3252619) (lf 9731907719) (lf 9731907719)) (node (lf 1342104577880981514) (lf 1116992771199516696) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14564335817) (lf 8855446067257749012544) (lf 14564335817) (lf 14564335817)) (lf 1117024664621449416)) (node (node (lf 113810124955787) (lf 3506497) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061900174174208146) (lf 9150404802561591132190) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843385361) (lf 1769560) (lf 62127843385361) (lf 62127843385361)) (lf 141303419117745)) (node (node (lf 10256632915856673882118) (lf 3416479) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 138001528610995) (lf 8855446056262632734764) (lf 138001528610995) (lf 138001528610995)) (lf 12691900407449987498056) (lf 70926621122649)) (node (node (lf 53328528793625) (lf 8264852992934283558928) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691405495) (lf 9150593965840568942644) (lf 106115691405495) (lf 106115691405495)) (lf 70925010313297) (lf 14093889002893308837950))) (node (node (node (lf 42333143965709) (lf 3244303) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 1117015860944044056) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315529805) (lf 8265105225299742343240) (lf 7315529805) (lf 7315529805)) (lf 110016824881924623227781164)) (node (node (lf 88520417992845) (lf 3260753) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 7600977379558972555294) (lf 103915996881045) (lf 103915996881045)) (lf 123709085556937) (lf 68727597867061)) (node (node (lf 10671579283) (lf 123156241842200) (lf 10671579283) (lf 10671579283)) (node (lf 68723570810925) (lf 8855274920576303972398) (lf 68723570810925) (lf 68723570810925)) (lf 1117015867454570696) (lf 141303956185305)) (node (node (lf 106113677910173) (lf 7084387473004291375120) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200551833759) (lf 9150503894947532996662) (lf 140200551833759) (lf 140200551833759)) (lf 141302345474257) (lf 70927023841401)))) (node (node (node (node (lf 1204357) (lf 116061638510497148659564608) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8855446040869469945872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 9298023806540972556346) (lf 141300197744801) (lf 141300197744801)) (lf 1925349)) (node (node (lf 112710479093893) (lf 3178785) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9298167905236374257692) (lf 11879702701) (lf 11879702701)) (node (lf 1712335) (lf 9372062994310682837068) (lf 1712335) (lf 1712335)) (lf 17114734799)) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 7084333445201925619756) (lf 135801968418983) (lf 135801968418983)) (lf 16443449493) (lf 69827109511255)) (node (node (lf 121506840682645) (lf 1080966176089964602) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905971869) (lf 9371864819434403758126) (lf 139100905971869) (lf 139100905971869)) (lf 6510321693) (lf 70926889558077))) (node (node (node (lf 10000343173) (lf 141303419248833) (lf 10000343173) (lf 10000343173)) (node (lf 1515685) (lf 1116979577059786776) (lf 1515685) (lf 1515685)) (node (lf 14430101705) (lf 9371846814931498893376) (lf 14430101705) (lf 14430101705)) (lf 1099008067021611172)) (node (node (lf 43433863667727) (lf 3277107) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920815357227335731) (lf 8264925058224903012382) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 44535523123217) (lf 9372063005305799114848) (lf 44535523123217) (lf 44535523123217)) (lf 13577380161132188991536)) (node (node (lf 10537312403) (lf 3342709) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (lf 16577650899) (lf 140204310421687)) (node (node (lf 855771900802187406) (lf 1008885487810838544) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148511) (lf 7527091336166825705524) (lf 34638576148511) (lf 34638576148511)) (lf 15101321431) (lf 139104127525053))) (node (node (node (lf 13490069641) (lf 3318163) (lf 13490069641) (lf 13490069641)) (node (lf 1342130966965370890) (lf 1135012667535654936) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14564270217) (lf 9150666030031676768320) (lf 14564270217) (lf 14564270217)) (lf 16846266603)) (node (node (lf 6420178585566483398790) (lf 3195205) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661834773) (lf 7379562407478526738462) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901283135817486237712) (lf 2097280) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7852679219)) (node (node (lf 10256777044239291973638) (lf 3506559) (lf 10256777044239291973638) (lf 10256777044239291973638)) (node (lf 1126004372998078618) (lf 9298239971626505338924) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 103972048137830297584074776) (lf 141303956300021)) (node (node (lf 53328528777241) (lf 6420241635954756255760) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372719) (lf 8855274924974350483510) (lf 106115691372719) (lf 106115691372719)) (lf 70925010214945) (lf 141304358953151))) (node (node (node (lf 80999653353768227677749252) (lf 3178773) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877965025420) (lf 1144052852273938456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082829) (lf 9371954905720602493000) (lf 114912724082829) (lf 114912724082829)) (lf 132507057823917)) (node (node (lf 114909770817679) (lf 3178841) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424759972) (lf 9298077834343338311710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709085524113) (lf 13724918087124272316468)) (node (node (lf 12550627467) (lf 1080953531370700830) (lf 12550627467) (lf 12550627467)) (node (lf 95509714830349899919622172) (lf 7379562416274619760686) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1810643) (lf 9445854497302812229816)) (node (node (lf 123708011454623) (lf 8265006115321614434320) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588483047582) (lf 8265105215404137693238) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709622460577) (lf 70927023808625)))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 9150666003643397701648) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695649) (lf 8265069188806141919290) (lf 141300197695649) (lf 141300197695649)) (lf 1925283)) (node (node (lf 7526974222789667537028) (lf 3326241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460909) (lf 6420241643651337650206) (lf 12953460909) (lf 12953460909)) (node (lf 1695947) (lf 9150666037728258162766) (lf 1695947) (lf 1695947)) (lf 17114685615)) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 8855220876281263800364) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1098999269854691476) (lf 69826975162455)) (node (node (lf 121508719730837) (lf 1080976071694614604) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 9371873826633658515502) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101304989) (lf 141304224768237))) (node (node (node (lf 1105927) (lf 9482770506746634698944) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 1080958476085461016) (lf 1450121) (lf 1450121)) (node (lf 14362984648) (lf 9150503900445091135552) (lf 14362984648) (lf 14362984648)) (lf 7584161865)) (node (node (lf 81605370723245044590043146) (lf 3195197) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 102816619602099) (lf 6862999530218191224862) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 1146892) (lf 53331750395977) (lf 53331750395977)) (lf 17248952557)) (node (node (lf 5838675987) (lf 3252619) (lf 5838675987) (lf 5838675987)) (node (lf 4228341811) (lf 9371810775139363586092) (lf 4228341811) (lf 4228341811)) (lf 66526963769431) (lf 1144050661371822262)) (node (node (lf 999903581619609742) (lf 7526974222785304559632) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 69823216672799) (lf 7527109350565335220276) (lf 69823216672799) (lf 69823216672799)) (lf 14967038159) (lf 9445872513899808129212))) (node (node (node (lf 106507) (lf 3178765) (lf 106507) (lf 106507)) (node (lf 7315234829) (lf 1008918473160097816) (lf 7315234829) (lf 7315234829)) (node (lf 5302231115) (lf 7896125307828606435400) (lf 5302231115) (lf 5302231115)) (lf 68727060930637)) (node (node (lf 7600842271574581174406) (lf 3342661) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716973740181) (lf 8855301933377975222302) (lf 101716973740181) (lf 101716973740181)) (lf 123709085573325) (lf 16443662547)) (node (node (lf 5972959257) (lf 3244417) (lf 5972959257) (lf 5972959257)) (node (lf 35738222026781) (lf 7896026214343152943150) (lf 35738222026781) (lf 35738222026781)) (lf 16711885015) (lf 141303956300009)) (node (node (lf 53328528744465) (lf 6862972500923845558288) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309487) (lf 8265006136212335362102) (lf 105015911309487) (lf 105015911309487)) (lf 123710025179345) (lf 17114816759))) (node (node (node (lf 81000834017453136196747268) (lf 3293461) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243471) (lf 6862972507520915324956) (lf 4228243471) (lf 4228243471)) (node (lf 130306155323533) (lf 9372062992111659581512) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590573)) (node (node (lf 97317584773261) (lf 3293529) (lf 97317584773261) (lf 97317584773261)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (lf 8855378520966094717072) (lf 16712114419)) (node (node (lf 33537319477269) (lf 900814494413422636) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472891) (lf 8855301942174068244526) (lf 139101174472891) (lf 139101174472891)) (lf 1827027) (lf 8523849851)) (node (node (lf 123708011454609) (lf 9371810759746200797200) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862583841) (lf 9371909859828724056118) (lf 70922862583841) (lf 70922862583841)) (lf 8302034753247350751392) (lf 70927023743041))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 7600977371862391160848) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96718788228421268019740704) (lf 9372026953419035902006) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 843877)) (node (node (lf 112710479093899) (lf 3277079) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819226767) (lf 8265006121918684200988) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7986405427) (lf 9150593953745941037086) (lf 7986405427) (lf 7986405427)) (lf 1761491) (lf 16712114405)) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 8265042160611307880494) (lf 139100906021021) (lf 139100906021021)) (lf 2056403) (lf 17114816755))) (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860477239304) (lf 1008892084880637976) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9445602264933327044768) (lf 9372026955618059157562) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 893029)) (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 6715398556030482104350) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (lf 131957100495022)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639157) (lf 7084387488397454164012) (lf 12416639157) (lf 12416639157)) (lf 7986683991) (lf 113039213253971785714155574)) (node (node (lf 34636831121423) (lf 1117015863829921888) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 9371954891426951331886) (lf 35738356244535) (lf 35738356244535)) (lf 14832738461) (lf 141304224719037))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 8560118009300832780424) (lf 918834384642424856) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1646665) (lf 9298086860234290741312) (lf 1646665) (lf 1646665)) (lf 16712081641)) (node (node (lf 113809185431687) (lf 3326271) (lf 113809185431687) (lf 113809185431687)) (node (lf 6863008549520194945170) (lf 7896026205547059920926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 1540156) (lf 62127843418129) (lf 62127843418129)) (lf 17248952497)) (node (node (lf 5838921747) (lf 3449251) (lf 5838921747) (lf 5838921747)) (node (lf 103916399648923) (lf 9371864818334892130348) (lf 103916399648923) (lf 103916399648923)) (lf 53332287234073) (lf 70926621139061)) (node (node (lf 35736342749213) (lf 7084261372214724771856) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608856825886) (lf 8265060178308352278580) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 17114587295) (lf 14093889002893577470046))) (node (node (node (lf 909811796654784651) (lf 3326221) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 103915460010125) (lf 1008919572671741976) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 9371864833728054919240) (lf 15772246155) (lf 15772246155)) (lf 110016382146554406048989228)) (node (node (lf 44532435656719) (lf 3178833) (lf 44532435656719) (lf 44532435656719)) (node (lf 134702322573461) (lf 8855337962174994251806) (lf 134702322573461) (lf 134702322573461)) (lf 114912858284177) (lf 16846315699)) (node (node (lf 10671595675) (lf 1080953530431176720) (lf 10671595675) (lf 10671595675)) (node (lf 35738221977645) (lf 7527109347266800336942) (lf 35738221977645) (lf 35738221977645)) (lf 16711950553) (lf 141303956283625)) (node (node (lf 87046201075363972919787536) (lf 9371729694952907980816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551866527) (lf 7896125297933001785398) (lf 140200551866527) (lf 140200551866527)) (lf 123709890961617) (lf 17114587327)))) (node (node (node (node (lf 1161938600137375748) (lf 70926620958785) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 7527136375461634375738) (lf 141300197744825) (lf 141300197744825)) (lf 942183)) (node (node (lf 95118293082253) (lf 3424537) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477585) (lf 7600977378459460927516) (lf 4362477585) (lf 4362477585)) (node (lf 1504253957957607498) (lf 9150666036628746534988) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 17114734827)) (node (node (lf 7674638256168252833928) (lf 3260771) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 9298275992726942973982) (lf 135802505339063) (lf 135802505339063)) (lf 16443400341) (lf 16443547829)) (node (node (lf 103914386186381) (lf 1008906383028650038) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 8265060175009817395246) (lf 139101174472861) (lf 139101174472861)) (lf 2056347) (lf 2072701))) (node (node (node (lf 172037) (lf 141303956250849) (lf 172037) (lf 172037)) (node (lf 1368201) (lf 900806791724777496) (lf 1368201) (lf 1368201)) (node (lf 1459221259950292996) (lf 8265042170506912530496) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 16443613413)) (node (node (lf 43433863553039) (lf 3162419) (lf 43433863553039) (lf 43433863553039)) (node (lf 30240126951443) (lf 7527055295275178770462) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523155985) (lf 9298240000213807661152) (lf 44535523155985) (lf 44535523155985)) (lf 62129722695761)) (node (node (lf 10182728842672787832836) (lf 3228021) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622837) (lf 7527136367765052981292) (lf 16711622837) (lf 16711622837)) (lf 14967054551) (lf 140204444672215)) (node (node (lf 105014166282383) (lf 819734300642705424) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 9298276001523035996206) (lf 35738356211743) (lf 35738356211743)) (lf 6510338079) (lf 139104664527069))) (node (node (node (lf 13490004103) (lf 3260675) (lf 13490004103) (lf 13490004103)) (node (lf 1342130966965370924) (lf 864793387331960856) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15638077641) (lf 9150593972437638709312) (lf 15638077641) (lf 15638077641)) (lf 1925227)) (node (node (lf 113811198697611) (lf 3522881) (lf 113811198697611) (lf 113811198697611)) (node (lf 8929061901273685835922) (lf 9371765731446508404766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192721) (lf 1933420) (lf 62128917192721) (lf 62128917192721)) (lf 9445818463007429755056)) (node (node (lf 10256777031044749737990) (lf 3359103) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 855787295844221082) (lf 9150593961442522431532) (lf 855787295844221082) (lf 855787295844221082)) (lf 12691792317210438467608) (lf 66528306077785)) (node (node (lf 35736342749201) (lf 8855148803294062952464) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115691405487) (lf 9298167918430513791028) (lf 106115691405487) (lf 106115691405487)) (lf 70925010280529) (lf 141304358985975))) (node (node (node (lf 42334217707533) (lf 3260687) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580074636) (lf 1135030259721961496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448781) (lf 8855446071655795523656) (lf 5436448781) (lf 5436448781)) (lf 139104127639757)) (node (node (lf 97316511015053) (lf 3293521) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 8265060166213724373022) (lf 134702859460773) (lf 134702859460773)) (lf 132505178579145) (lf 13724936103172250681444)) (node (node (lf 10671579275) (lf 783715955963707422) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810909) (lf 9150422825756193669166) (lf 68723570810909) (lf 68723570810909)) (lf 778333) (lf 141303956054201)) (node (node (lf 123705863954589) (lf 8264979093723850162192) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751548590) (lf 9371864823832450269238) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709890896033) (lf 70927023841393)))) (node (node (node (node (lf 1335429) (lf 116061638510497148122693696) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 9150593946049359642640) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115557105825) (lf 8265042167208377647162) (lf 106115557105825) (lf 106115557105825)) (lf 1990885)) (node (node (lf 112711552835717) (lf 3244321) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 9371954881531346681884) (lf 12953460911) (lf 12953460911)) (node (lf 14027448463) (lf 8855446074954330406990) (lf 14027448463) (lf 14027448463)) (lf 17114734767)) (node (node (lf 417811) (lf 3195245) (lf 417811) (lf 417811)) (node (lf 135802505322663) (lf 7527055302971760164908) (lf 135802505322663) (lf 135802505322663)) (lf 16443482261) (lf 69827109511223)) (node (node (lf 103914654638221) (lf 1008911880586788928) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 8265069182209072152622) (lf 139100905906333) (lf 139100905906333)) (lf 1843421) (lf 70926889492541))) (node (node (node (lf 10000375941) (lf 9482770506747171700960) (lf 10000375941) (lf 10000375941)) (node (lf 1351817) (lf 1134993975837704216) (lf 1351817) (lf 1351817)) (node (lf 13893181575) (lf 7600977398250670227520) (lf 13893181575) (lf 13893181575)) (lf 1612353544764842022)) (node (node (lf 81604190059559036492267526) (lf 3309875) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11289920813158069854226) (lf 8855220868584682405918) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62128917192783) (lf 9372081019704308629600) (lf 62128917192783) (lf 62128917192783)) (lf 13577380161132188794928)) (node (node (lf 10537312389) (lf 3162487) (lf 10537312389) (lf 10537312389)) (node (lf 34638710399027) (lf 8855301941074556616748) (lf 34638710399027) (lf 34638710399027)) (lf 16577716439) (lf 135805995245751)) (node (node (lf 999887088878043278) (lf 1080943082922508304) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 69823216705591) (lf 7896026217641687826484) (lf 69823216705591) (lf 69823216705591)) (lf 15101321423) (lf 9445872513900345131228))) (node (node (node (lf 900799099506311300) (lf 3326211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1144019866924613656) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 9298239982621621616704) (lf 128107668971721) (lf 128107668971721)) (lf 2056427)) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299827) (lf 7600923336363444011038) (lf 64325524299827) (lf 64325524299827)) (lf 101553901350691461298487312) (lf 7986896947)) (node (node (lf 10256777044239291924486) (lf 3539327) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (lf 12691900407449987383320) (lf 136905775554793)) (node (node (lf 35736342732817) (lf 7084324422609508073488) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372703) (lf 9150422830154240180278) (lf 106115691372703) (lf 106115691372703)) (lf 106389051217826615441096736) (lf 17249067231))) (node (node (node (lf 81000833945388945089052676) (lf 3195157) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 9298239987019668127816) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091597)) (node (node (lf 114910844559503) (lf 3211609) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002839869819446395028) (lf 9371864810638310735902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 132505178546321) (lf 13724936101522781798452)) (node (node (lf 6862900449933387776138) (lf 819749701120606252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714816837451367415836) (lf 7527136368864564609070) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1810635) (lf 9187586568371679461560)) (node (node (lf 106113677893777) (lf 8855301925681393827856) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (lf 141302345441441) (lf 70927023808609)))) (node (node (node (node (lf 1204363) (lf 141304358969569) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 9298239956233342550032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7121298999747529801888) (lf 9150548933142830039098) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1990819)) (node (node (lf 7527046280383705464964) (lf 3162407) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 7084324430306089467934) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 9372062995410194464846) (lf 13893197967) (lf 13893197967)) (lf 15772278959)) (node (node (lf 12013756563) (lf 3342701) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287311014) (lf 9297942734051098345516) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 134154915823764) (lf 113039213253971786519593046)) (node (node (lf 121508719730829) (lf 1144026466477916236) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 8265105211006091182126) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1810637) (lf 141304224768189))) (node (node (node (lf 122887) (lf 9482770504547611443392) (lf 122887) (lf 122887)) (node (lf 1908913) (lf 864786790262095896) (lf 1908913) (lf 1908913)) (node (lf 117661570236550) (lf 9298077853035035983936) (lf 117661570236550) (lf 117661570236550)) (lf 8121032777)) (node (node (lf 81605370723245044590043142) (lf 3162431) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 133602945179827) (lf 7527082316872943042590) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418185) (lf 1163278) (lf 62127843418185) (lf 62127843418185)) (lf 16175177937)) (node (node (lf 3691241497) (lf 3277175) (lf 3691241497) (lf 3691241497)) (node (lf 3959840795) (lf 7527172396562072010796) (lf 3959840795) (lf 3959840795)) (lf 53332287348761) (lf 1117028513516011702)) (node (node (lf 999903581552459918) (lf 6420178585559972954128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 8264979113515059462196) (lf 69823216607263) (lf 69823216607263)) (lf 17114587351) (lf 9335178535360133824700))) (node (node (node (lf 122891) (lf 3195149) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 1080976068271767576) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 8265060189303468556360) (lf 13893214411) (lf 13893214411)) (lf 68727060930605)) (node (node (lf 7600842271574514024582) (lf 3375433) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996995749) (lf 9150449838557864919070) (lf 103915996995749) (lf 103915996995749)) (lf 132505178595533) (lf 16443662515)) (node (node (lf 5973155865) (lf 3277185) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 8264961095818015064110) (lf 33539064504349) (lf 33539064504349)) (lf 123709622509769) (lf 141303956299993)) (node (node (lf 53330676293657) (lf 7084333429808762830864) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309471) (lf 8855301946572114755638) (lf 105015911309471) (lf 105015911309471)) (lf 141302345490649) (lf 140204578889919))) (node (node (node (lf 81000834017453136398098436) (lf 3326229) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819243183) (lf 7084333436405832597532) (lf 12819243183) (lf 12819243183)) (node (lf 130306960629901) (lf 8855365009061525962828) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845)) (node (node (lf 114909770817677) (lf 3342681) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825655859) (lf 8265105202209998159902) (lf 3825655859) (lf 3825655859)) (lf 8855446076609906966672) (lf 139104664576181)) (node (node (lf 33537319477261) (lf 837765199141748782) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 9150449847353957941294) (lf 103916399665325) (lf 103916399665325)) (lf 1827019) (lf 8523833403)) (node (node (lf 864779649745649808) (lf 7527172381168909221904) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862567457) (lf 8855446061760190873654) (lf 70922862567457) (lf 70922862567457)) (lf 9445746397716005191840) (lf 70927023611969))))) (node (node (node (node (node (lf 90119) (lf 70926889394241) (lf 90119) (lf 90119)) (node (lf 1008911880453062800) (lf 8265060158517142978576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421873) (lf 9372062982216054931510) (lf 106115691421873) (lf 106115691421873)) (lf 876645)) (node (node (lf 112711552835723) (lf 3293463) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780697969049742) (lf 9298023790048298139676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472097464460) (lf 8855446073854818779212) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 3162467) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7986470967) (lf 9150666011339979096094) (lf 7986470967) (lf 7986470967)) (lf 1990867) (lf 16712114357)) (node (node (lf 88521223397517) (lf 1008905283517022260) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 8855337970971087274030) (lf 106115557138605) (lf 106115557138605)) (lf 1728667) (lf 17114816699))) (node (node (node (lf 73733) (lf 141304224751841) (lf 73733) (lf 73733)) (node (lf 1368229) (lf 783713199668314136) (lf 1368229) (lf 1368229)) (node (lf 9445602263833815416992) (lf 9298276008120105762874) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 958565)) (node (node (lf 43431850270727) (lf 3260715) (lf 43431850270727) (lf 43431850270727)) (node (lf 8855301943827497320592) (lf 6862972508620426952734) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 44535523156041) (lf 9298276023513268551766) (lf 44535523156041) (lf 44535523156041)) (lf 139654084542638)) (node (node (lf 29139004497941) (lf 3506545) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 8855274919476792344620) (lf 12953526455) (lf 12953526455)) (lf 12618104422856315822162) (lf 113039213249465437307715638)) (node (node (lf 4228112399) (lf 1135030262339436640) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244527) (lf 9150666020136072118318) (lf 35738356244527) (lf 35738356244527)) (lf 16980353181) (lf 141304224653533))) (node (node (node (lf 1677860873) (lf 3219847) (lf 1677860873) (lf 1677860873)) (node (lf 3959808045) (lf 963870381587218456) (lf 3959808045) (lf 3959808045)) (node (lf 5973352521) (lf 9150548936441364922432) (lf 5973352521) (lf 5973352521)) (lf 16175145161)) (node (node (lf 96217938927759) (lf 3350935) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061901273753084066) (lf 8264961087021922041886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62128917192777) (lf 1556542) (lf 62128917192777) (lf 62128917192777)) (lf 16174948529)) (node (node (lf 5838921759) (lf 3187075) (lf 5838921759) (lf 5838921759)) (node (lf 138001394393267) (lf 9298086849239174463532) (lf 138001394393267) (lf 138001394393267)) (lf 66526963769369) (lf 66528440393817)) (node (node (lf 18144022437905) (lf 7526983229984559317008) (lf 18144022437905) (lf 18144022437905)) (node (lf 96114251527134608588390430) (lf 8265069185507607035956) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1843297) (lf 14093889002893577470014))) (node (node (node (lf 1155085) (lf 3162383) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 1008923970718318616) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053955576194228362) (lf 8265069196502723313736) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 110016824881924623630434348)) (node (node (lf 44533509398543) (lf 3211601) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447573) (lf 9298059819944828796958) (lf 103916265447573) (lf 103916265447573)) (lf 123709085573265) (lf 16309182643)) (node (node (lf 10537361555) (lf 94568939094040) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 7600896323561772761134) (lf 68723839311917) (lf 68723839311917)) (lf 16711885001) (lf 141303956283609)) (node (node (lf 87046201075363972785569808) (lf 8264961079325340647440) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015642808479) (lf 8265060179407863906358) (lf 105015642808479) (lf 105015642808479)) (lf 141302345474265) (lf 9445881521099733975230)))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8855364976076177129488) (lf 12148121765) (lf 12148121765)) (node (lf 106115691323553) (lf 8265006138411358617658) (lf 106115691323553) (lf 106115691323553)) (lf 942187)) (node (node (lf 112710479126669) (lf 3391773) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583834161) (lf 9371864809538799108124) (lf 7583834161) (lf 7583834161)) (node (lf 12322848423588720623630) (lf 9298239989218691383372) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16175161551)) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 9372062969021915398174) (lf 105015642841255) (lf 105015642841255)) (lf 16443482329) (lf 9298276040563618513076)) (node (node (lf 88521223348365) (lf 900822190994817082) (lf 88521223348365) (lf 88521223348365)) (node (lf 103915996946589) (lf 8855355985369596788782) (lf 103915996946589) (lf 103915996946589)) (lf 9224371956932425629850) (lf 68727732084845))) (node (node (node (lf 303109) (lf 141303956250817) (lf 303109) (lf 303109)) (node (lf 1908903) (lf 963857187447488536) (lf 1908903) (lf 1908903)) (node (lf 178127595175940) (lf 8855337980866691924032) (lf 178127595175940) (lf 178127595175940)) (lf 15906676901)) (node (node (lf 43433863536651) (lf 3195187) (lf 43433863536651) (lf 43433863536651)) (node (lf 63225878454323) (lf 7600842271570151194654) (lf 63225878454323) (lf 63225878454323)) (node (lf 53331750412361) (lf 9372026976508780085344) (lf 53331750412361) (lf 53331750412361)) (lf 70926084186193)) (node (node (lf 10182836929063844724740) (lf 3277173) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711688377) (lf 7600923344060025405484) (lf 16711688377) (lf 16711688377)) (lf 135804653084887) (lf 140204444672183)) (node (node (lf 122606352326799) (lf 864770297587499024) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823350956079) (lf 9372062977818008420398) (lf 69823350956079) (lf 69823350956079)) (lf 8523604055) (lf 139104664527037))) (node (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (node (lf 1342130966160048138) (lf 1008908577555300376) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14027399305) (lf 9298167925027583557696) (lf 14027399305) (lf 14027399305)) (lf 893035)) (node (node (lf 113810124955783) (lf 3547567) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482805) (lf 8264979101420431556638) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487368) (lf 1998964) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1990771)) (node (node (lf 10256777044239291973650) (lf 3383707) (lf 10256777044239291973650) (lf 10256777044239291973650)) (node (lf 1126004373065261234) (lf 9298167914032467279916) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 12691900407449987498008) (lf 66528305946681)) (node (node (lf 18143888220177) (lf 9150296708473952649232) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (lf 53332287299617) (lf 141304358985919))) (node (node (node (lf 42333143932933) (lf 3293455) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877965025444) (lf 1144037459110920216) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162573) (lf 9150593976835685220424) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091621)) (node (node (lf 114908697059469) (lf 3342673) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460757) (lf 8855355976573503766558) (lf 134702859460757) (lf 134702859460757)) (lf 114912724066449) (lf 112434676557187077582389300)) (node (node (lf 12550660251) (lf 819744752982736926) (lf 12550660251) (lf 12550660251)) (node (lf 95507501207548606221221916) (lf 9297996778346138517550) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 761931) (lf 9445854497302812360920)) (node (node (lf 106113677910161) (lf 7527136352371890192400) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 8265069186607118663734) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 141302345474209) (lf 70927023841377)))) (node (node (node (node (lf 1138823) (lf 116061638510494949099438144) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 9298167898639304491024) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728433) (lf 8855337977568157040698) (lf 141300197728433) (lf 141300197728433)) (lf 1876131)) (node (node (lf 112711552966797) (lf 3277089) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9298275991627431346204) (lf 11879702673) (lf 11879702673)) (node (lf 14966989007) (lf 9150593980134220103758) (lf 14966989007) (lf 14966989007)) (lf 16174932143)) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (node (lf 855785096552530086) (lf 7600842279266732589100) (lf 855785096552530086) (lf 855785096552530086)) (lf 134155184308434) (lf 66528440279127)) (node (node (lf 103914386137229) (lf 918844286085726280) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 8855364992568851546158) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101305037) (lf 68727329366109))) (node (node (node (lf 11074117765) (lf 9482770506747171700928) (lf 11074117765) (lf 11074117765)) (node (lf 1908901) (lf 864785690750451736) (lf 1908901) (lf 1908901)) (node (lf 14430052487) (lf 8265060184905422045248) (lf 14430052487) (lf 14430052487)) (lf 1908841)) (node (node (lf 81605370651179753903570950) (lf 3326259) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11289920815357093109778) (lf 9297942726354516951070) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 53331750412305) (lf 9372063014101892137072) (lf 53331750412305) (lf 53331750412305)) (lf 13577380161131920359472)) (node (node (lf 12147925125) (lf 3211639) (lf 12147925125) (lf 12147925125)) (node (lf 4228358203) (lf 9150449846254446313516) (lf 4228358203) (lf 4228358203)) (lf 1108007568621101266) (lf 140204310192311)) (node (node (lf 999903581619609754) (lf 1116971880478343184) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 69823216705583) (lf 8264961099116549947444) (lf 69823216705583) (lf 69823216705583)) (lf 17114603743) (lf 9445872513900345131196))) (node (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 4094009357) (lf 918844280247222296) (lf 4094009357) (lf 4094009357)) (node (lf 119311039013001) (lf 9372026958916594040896) (lf 119311039013001) (lf 119311039013001)) (lf 1925323)) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 7896071241543333707806) (lf 64324987412501) (lf 64324987412501)) (lf 101553901350691461164236816) (lf 16577896691)) (node (node (lf 2214797333) (lf 3178881) (lf 2214797333) (lf 2214797333)) (node (lf 35738222026805) (lf 9297969756748374245422) (lf 35738222026805) (lf 35738222026805)) (lf 15101272279) (lf 136905775554777)) (node (node (lf 53328528777233) (lf 7527046280379342618640) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691307167) (lf 9371783759039157452854) (lf 106115691307167) (lf 106115691307167)) (lf 106390194929471084095471648) (lf 17249067199))) (node (node (node (lf 81000834017446539126980612) (lf 3227925) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8264852999531353325596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 9372026963314640552008) (lf 130306960662733) (lf 130306960662733)) (lf 132507057627309)) (node (node (lf 88520417976457) (lf 3227993) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857884217955877012) (lf 8265069173412979130398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8855446076609906966728) (lf 13724936103172250566708)) (node (node (lf 1286173) (lf 837764099630121004) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 7600923345159537033262) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056413) (lf 9445854497302006923448)) (node (node (lf 123705863938193) (lf 9150449830861283524624) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356260897) (lf 9150548930943806783542) (lf 35738356260897) (lf 35738356260897)) (lf 141302345375905) (lf 70927023808577)))) (node (node (node (node (lf 1335435) (lf 141304358969537) (lf 1335435) (lf 1335435)) (node (lf 466993) (lf 9372026932528314974224) (lf 466993) (lf 466993)) (node (lf 9445602264933595545776) (lf 9371909862027747311674) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 133056612303010)) (node (node (lf 7527046286980976582794) (lf 3424553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 1827023) (lf 8855446079352376918102) (lf 1827023) (lf 1827023)) (lf 17114456239)) (node (node (lf 14161436819) (lf 3285391) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 134155184259220) (lf 113039213253971786519593014)) (node (node (lf 1302559) (lf 1008919577168183374) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8855446057362144362542) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2072797) (lf 139105067245757))) (node (node (node (lf 9597689991) (lf 9482761497348356702400) (lf 9597689991) (lf 9597689991)) (node (lf 1515657) (lf 1008901980485435416) (lf 1515657) (lf 1515657)) (node (lf 13826064518) (lf 8265069192104676802624) (lf 13826064518) (lf 13826064518)) (lf 16175145189)) (node (node (lf 81605370723245044522893318) (lf 3211583) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102816485367955) (lf 7084369466302363254814) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 1212436) (lf 44535388905489) (lf 44535388905489)) (lf 16175177905)) (node (node (lf 5838725145) (lf 3309943) (lf 5838725145) (lf 5838725145)) (node (lf 105016045559987) (lf 7600977387255553949740) (lf 105016045559987) (lf 105016045559987)) (lf 48934106505241) (lf 1144050661371592886)) (node (node (lf 1318945) (lf 6641539514444890226704) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 8855274923874838855732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14967038111) (lf 9445872510601273245884))) (node (node (node (lf 9597722763) (lf 3244301) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 1117004865827602456) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (lf 62129722466349)) (node (node (lf 1187857) (lf 3424585) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 9298023791147809767454) (lf 103915996995733) (lf 103915996995733)) (lf 114912858316945) (lf 16846348531)) (node (node (lf 48930482233365) (lf 3309953) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723570860085) (lf 9297978763947629002798) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930391) (lf 141303956299961)) (node (node (lf 87046200935750735069642768) (lf 8264925050528321617936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866551) (lf 9298023804341949300790) (lf 140200551866551) (lf 140200551866551)) (lf 123710025179297) (lf 17114816703))) (node (node (node (lf 86321394720907) (lf 3162391) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702671) (lf 9297942725255005323292) (lf 11879702671) (lf 11879702671)) (node (lf 1062970472298815690) (lf 9150512914241415659596) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 3318163) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309043) (lf 9150548917749667250206) (lf 4228309043) (lf 4228309043)) (lf 8855446076609906933904) (lf 139104933028069)) (node (node (lf 33537050976269) (lf 864786796906020910) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 9298023799943902789678) (lf 103916399665309) (lf 103916399665309)) (lf 2056415) (lf 17114833147)) (node (node (lf 1008894837821505680) (lf 8855337954478412857360) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96718788228421268288241712) (lf 9150593966940080570422) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9445746397716005126304) (lf 70926889590897))))))
set_option maxRecDepth 524288 in
private def p529665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c6608e27031e32f40d38e05198e024420982010bde11fc22f845d1be600bc35083db198a20ac1ce42158c4a332c664844708d2039e4688428805f11a422f845d1be61a8413c86ab04b237da013c447005e1fa401380030002189c70688d111a6235c4218847109e219c43f889d11ce23d44978dbf199a1aec32886a30d4209e424584a3042a32f471880b9017e330406f80e7033e069c0c78e05198e04fc20982030b8e1554267874f0e9a1acc1128923128a227a6dfc87f004a36fc7128cc11986063c10681190dc638ac65e8e23034e331c18882c5059238fc39d4e2382320094002800102aa052c2a08e229b33083408c86e305921cec16782df1b31391e6618e45841a046437182df0591390e1678333056d390636b87530e7538fe1678d998e86366271ec79905aa1bd271dc1ab068236f271cc843120e376271bc0191bae127c2214e358b9e039426b84d10d56122c3504e3382b600140008e3102a232f42918043088138c6002800102b638be0d0814a9c5b046410682df05960d141a3858e9c57017c714c0431a19389e02f80eb0086128c06a4e25920e337a711c139059e0b7c6cccd990ded388610180910741387e13d80be9213242466fc64f19bd36fe002800102b6173c6e6852302a236fc43f4dcd800a000470d8cbd034237340a588e51c3b251c43f4e1b8086128c2214dcd800a000c00081a101ca052c26884d71106122c355884b0d4e21ac6e64e19800a00040aa819f034e07fc70bc0eb197938562cb85f89c271e54708c2590cd1383e0ad85d10aa5383631384289c17188c4898e098c9e19a2703c6d11a9624dc42389091bb1352e3688d4a9c0b00140008155033e069c663841303f9380e0bb819100f209746624e0189321b0c35340db800a348a06cc0d9002e036a6ffc8ff10c537f612d8df69bf70014000815b034605326fcc7a9083220ea6fbc64f0006093c3328df59142251c4894df388be11743544df1804a0014000815505fe35d26f7cda9017d37b66d480b69bd7000c35086a70c9a09e41274de98b9a379e35784ce91f7214c47d4de5910e23fc49f4de38086017c251833b01ae0a146634de19076334a6efc83d19a5377602f80eb031e026a6edc1e510fe251c4494dd98c46362a6ebc11b022e163a686c20d1a193756441893b11811af635e8ccc8eaf1d5c6654dd3914625244404dd191ca373e4a388669b9b09e405a4dcb928e23ca6e4c7d7198d371e4218dc592521bb26e1ccc51b830b7c6614dbf908623cc2a64dbd80c206240ba4db19b62094a6ddc4e9021536e63718cc29b6f188c6d94db58d8633226d9c6650cc209543c683a09b630ce46624daf8f1a1bb26d6c3391aa935c610681191ae136ae18887409b5321ac6d3c93b1105369642b88889b471d046684d55800a35526d0c9290de9367e43f8d9d928e24a26aac6d31aa9366e16781389b331e646624d978f1a1e441cd840b19a5337e3118cde9b2b330c6c9c11905be364619f82ca9b1f11a43304d8d89d233226c5c64f0c21362629985350b1d361e00e81389b0b000c12a826b04a2193c6664d83908e24243084d8188120b7c19f83969aff001436a82b89afb0ae46bdc8811af3252445742c58232083416f833f058935de42988869aeb330c6b9c11905be04e26b8c6e3059935be42d8d6d928e22826b5cd6b1151349e19c8d269ad702e4437c85310dd35a63f186a89acf04541698d6582b204ba6b1c25700ed3586336861e9abf044c1698335056d357613d8d5b80ba02fa6acc3350565352630483351a91355e00c800f05b604e26aac2d5056d354e14e81069aa3228c6a7c94910d135360218cbc9a971d1c3914d49822a348a6a3c27b007635160d380b49a8717346a0c7490a9534fe4a488a29a7b1b8c1644d3b834e09ec05a4d2f8c120e841ce82cf06660cfc6974d3986861e841ce4d3786720ada69ac41319811d763ae8cd09a67194435d86829a63067c05b4d2f856e330a696c85710a934ae1528106993721044a388e49887326c6218c97101630fa621c809101e310a64dcc9b192a20346204d29858a330a693c25704a10fce1f98cc68beb17d466040c3852e012c061810688371db42fa841b1079349641d8569106d346e08a8d1a9a470bfc15c4d2181c602e268fc01b1a1534761fc879306e1346e17f8d1986760ae221ec4450916148c021843c9a2f00ac67884711a2b236c03d886590ae2192689c4990d7a1a92688c02b02b604440bc812c9a1f17dc20c82069a1b046401146c98d923332685c6e30c3d34263c686689a0f11140158cf1199a340c6678d058c4e336a681c6d70c5a187a680c02d085d33fe2ab8cca99fb001c005815499f7141429b4cf98a46149421e844b1995054e19982b8829f053c00481528e431c84306872499ef1e3437686f10c460b6467acccd0f523312679c4a3008610fa678c02b08e218942164cef8c12183c3344ced85f60c14661820d0dba33ae1728119059133a636887470a4a1c82673c62719cb11b42144ce38dc6083416683130dc60b34165830b05ba0912077c0ef09f9338616a82d9198632fc1068119006a008a66fc6d30c21337601d800119b610fc24a803d1979336e222842e80fb010c24a80d680f301e4001807c817b069405dc0bb000e02f266cc46908e213f466bc0ef19753356312846b0cc1) (ReplayFast.packedGroup 6 0x332c2e68909028e381e2cb85f90afa12120a3cccb19a6333c3a58cb1195a30041948146805f009c6698ccb005e33447308e07198939863a485251992333435785cd000a1e547308cc30daa1c8c49a89371086211c4ab88af10320ad41ab8d7e9c0f11a46658cd31992173466686af19a214947038ccf088e364c6618e910b4611fc2be85831c2a14dc635cccb19a633443a48c6b17e6327c650864706521dda6c9c20d0dba364a748c7490a4a1b5439189351c96210c20488f31c1e33026e5cdcb10fd00be0178e529d0f117c22e8e909213168c24285890f69051e3228778805f33346648ccb1d0e333c36b802f041a0c44675402f804e051c66289090a6a385401785a30f76162423f402f999a18946658cc9088e334c3ca86af0b9a3a3c6388647005d3a463508d6904fa1b32743c4690449051e0138cd3199233343578ccb0b9a11a40cb8cdf198624240a38535199e38541778e869d1f2ff46568caf0e621fac6554e8d8dae1c3c745c61f0e622632743cccb1992111c36b8cd30b9a3a1c2d1847f08be11746f986a104fa1b3431f86471332187a743ce871d13167423f4e878dae117c22e8df30d4209f4366863f0eaa1c3a742c61f0036110a73cc843115936ae3718daa9213009c6698ccd1996330c4848cc50f2a39e466786d70e723a0e3aa8625005f39fc017847e9cff332c664844719a6333435785cd0b2e168c6388cad08b208ec3664e798f2a188c6df82d50e961b4c712c8b70dde388642b89329213009c6698cc9199a1abc66585cd08d2065c0a38ccf1992111c36b87410e720bbc0cb84690e9e3304204890907b60f746f9847f0b2e168c710490985de065c380839a8e9f056c6e641478c461d3c712874b0f221b4c42189131252255c33586ef1032095416783f5072d009e6648ccb004e24240a38e5319a2331c1838ccb0a4a11a42238e79199e18b43d18e7f041a0b9436e8ceb0e1e1da418e82171cf539fe6688cc7060e332c29280050002330c73f8cc5066a35fc4578847110237ec0aa8e819982067c0d38e279c4e32f273fc469199633442928cc7060e111c73c8ccf0f4618b41358d32828f332c664802719a214944848147060a330c6768ccf02321b443a38e7d9cc6394a0d5c1ab1981398e0128469088e189c70688d311ae211c42788f5125e152c37985cf059e398a0a3c525028e330c08c820d08d2111c73c8ccf05ca1b741658ceb07b639ee35d86510d4539e66a58e0d1cdf24d472cc94711a1051e0a38e52916324ec45841478a4a051c6628e59199e1e8c36a8005000211a419c8d7f115a22bc2238843108e2394440893702aa0544391819f02b6151c3a18cc10826063c41b81fd0d56037c26b414788d2102c3d48e6f1986083416f833f1b260e6c36e8191032e333c6608cbb1a9603a44a08865028d39be3d484690daa392c6a58723199e1d0c17788370cee0e840158e5f832e32ea725c6d5000a24d449b8843108e216c4578e4b056a35fc65d82cf0666065c1cd490999a233344848cc7060e397c6628e6d198639bc73a8cce9cef21b448f88c29ceb333472982e50232083436e82cb0666334466383070a4a009400280011c5632f40d381551102211c4518e73800639c6327825904a139be29286d10e8e352c31187991b8e24d2736c3071cb9397e6688cc7060e149401280031cbe330c106811905be399c4408887108e214c451893f1a96333c36e82cb0666193c735c25104a6096c13d8cbb1cd338ac65e4e67804a37ec66081910271397e6688cc71c73149436a8307000a000c000864f067635fc45788b1108e212c4408937114a055439383bd04a5242666684691212331472f8cc31cc233b466786d11c1738e43cc82591c1539866668e611ca5246642789189cc300947158cbd1cca39846674e6582320834012800305ca1b7416583330c9e096412888a3108e22047188e639982063c09c4e618a4a381a72fcccd121233141828e5d8006193c12c83391afe396e72882509cb3352c6df8e579af224da484ce53004a065c6ba81970816149400183051212333c17787a507360e8419982551afe22cc32782511cab213c45349099a9624244a48936804f009c729c02b19753946458893b114933be3118913125233bc3774e4f8e861bb2021c043197939363718e2c8087010c29a84a10885392e00282b9056a0ccc1678147073603a4724c1911981342e1068d0a9c7f0ce41284e2384b6199244fc419113e068c6604dd9923e22ca6dfc0050da60b5415a4d998c9e362612d82509a77330c66fc3110589248e001800101c634ea0a3c1470735227e1fa84191982056c2e781e4913b1aac2e384d68e9f1b4c0028333057222dc6ec8857121d051e1cc817704aa01e2013ccc9199611a4223802705f6390466786271c1a234446988d71086211c4278867120e239c47a892f0e9e333400180010d76194435186a104f2122c2518cbd1c6a02fc6608147027a069c2a8854d198e1d0c2e3841310791d3e17d8d9919be330a3a6c6e3062235c43a0834906963622112c625088e383446888d71086213c4978dbe804f33246658469004e333c36b87531c821ce429a8215199a18b423e86bb0f46194430f870f106a20dc105820d05d217ec2098316842b1b5c3a987390a4639040028001199619643128215108621fc0a8815502b6)) (q (ReplayFast.packedGroup 6 0x331c4d486dd1c72330a4d4cccd19a21f5c66389a9198a39b473a8cc293531494012800305de38e4661820d02320b2c73383331102211c32788a31cd5268636e82e50232083467583df0595261e2058d930f4a330c36a8e4b0e4d1c8e17d82ff1aaa330a38eccc91996333c3368cd10a4a1b443a3871d060a330c08c8e7c8e3b333c3368cd10da2009c3e08ccb0a4a1d1c38e893f10a6221c00280010e460552448c41910b3064410047eb90b222423a0c18f1ca51c8e3ea87d7198e069c65e8cfb1c351be61068cc28cdb1f4401343639c56330a0a3c8a3129222fa017ce291979009e6648ccb004e334c01781470c5a2f8466283cf19a214943a48ced0cda1be42da85b30ca21c8c5fb8ca90f86331c35086a90cee19d41ed8b49194e0d8c60e47238df63a1237ccccb19a633443a4862d0b9a19443918ccb19a633443a486f9134a187a37cc6f90c3d1c8e36786dd0e46330c49b8847115e1c0e19c8d7e8df3082c106898d06520c6a336cccb19a633242e68e1519f6332c6698cd10e9218b465089a1194619b437c861e879f18b46658cc919a6173436b83cf0e761ce429a8e150e061e3433686751ac2340c4d187f313511c0e36b862d1c16194468189a50fd626a21e7c6d717c218b46658cc919a617343a085350e6238546aa8cc3079e382c33686750e06340c74589a3130e26a417f87fb0556331c4ca8991079a1a8a1e7c6d71aaa330c6628cd30ca2340c4c689a905fe1fc419c8cc7132a26441e78971027a25aa0c4c18919751d3e21d8e9508851d0636b874105f6332c6648cd30b9a0094234802b088e32ec652818f0e9e3302652c6511a061c1c7474be18c5a332c6648cd30b9a1ebc1778e8719a214943a48ced194a2f846508cb319621c3c5ff85050f861fc430c8537198e31342dd83d30d512f866658e8719a214946698ced194a0bbc3d78cc90b9a328c28285370ae215f42408447032e09ac1cf83a1065e1ddc117864917c20f2c18e4d8782b62922652c2ef0f5e00942cb85f90c0615f40c8848104d60e840fd8d870131328e6698ca517e6328c3f68329193e19143bb4e8785de00940158cbb032e3a3c3b9c6511a05051e6658cc9004e334c2e68ccf0e96051c66885250ede1dcc74385710ae6165c29b8ca09d0f333c6698cc50f261dbc665874b199217347438e930afe16cc3dc8cb09d27333c6698cc50f261dbc665874b1992173470a8537196216143dc4e87999e334c662879319961d2c66485cd1942329c2fc857f0f711dce0a38cd10ee63a0e17d8307060a0b1666382c519851dce01381470ede332c668852519a6333c3a5802f1992173400280011a9624fc429888702a205540ad819f198206443b985050a6e16cc1008cb308121f0c66347739996332466985cd17ee32a465087c30b2e17e42da8cc70ca21a8435484090cee19d41ed839c8edf1dbc1208772828f332c0138cd3199e1d2c66485cd08d2366c0a34e0b934e194430f4d9b888e3834469884711ea152c0a08554828f00bc0a38d9b1ca5358639a8731134a35846584d9b8a6611f428b4147999e009c6698147198a1e4c0178cc91996334c667874b08d2189c74b86cf0da619443a0873919860c447054147804e00bc6648e531996334c667874b0b9a0094234847508fa065c13584470c4e383446888d311ae19444218847109e22b447a892f0a961554291815b1982051c6cd87411c161ce26cdc6cf0dbe1bcc71b8d9a9c170ca43bc822f0c523a4a0a3c025000a36ac2048cc31a721b4c71b8d9b056900be013802f05f6051c6768cd10eaa32b26aac20d19d532b66698ccd198a1e5436b8e830e751d566768cd105f61b5c39d8e4519860bfc66387550a2a3a1c23f40d581aa32f2484c7551d0d051e01782fb004e334c6648ccd0d5e332c2e68025121232b4663830705fe334466186e31c5635c43a0873b197a14d40a381a71c2a2c0c0b781bc995b009c6678ccd005e0bec2348cad19a20c143688cc3058a382c6624cad99a63334667879119961d2c17d8cc90d5e17342348e99198a355466186e31b5635c439d85350696051c70a87b7195935563c886230da60b543778929125624b44218847109622b44ac89171aaa20641ac8e089d33334c6668ccf0f22332c3a58623199211a466f8cc30da63a5a484ccd3199a333c3c88ccb0e96332435785cd1212381c658814719593a5e2238e0d1d1b1bb473fc8d7123e24ba0a3c6450d9a08e43bc402f804e334c6648ccd0d5e332c2e68005000200bc663814719a214943a487c30e4a24d449b893f1086211c4298957115e221c408881702aa1e443ca83a9199e33146bf82ef1cce398608c8cc2828f00bc0138025028e0ba67298ccd1996332466985cd1cc233143ca8e7f0a6a38542ce8cc719a633141fc8ccd0f2a3324357847f0b121eec7468cad189e0ba4151841e9cff1b5c3a087390eb21d5473f822508fe0c5c031845d1a1a10ec74ac04108b1398636b82ef032e398429a8e151d12168c23f845f1d213a4e68583169d233a3c384861e9d1f008409c4e8b8dae1bfc7454e899996332466985cd1d123a366698cc9199a1abc747845f1be63a3414c862b0d99398636b87410e721d643aa8225062e1454382847f08be342a112c22d043611642204147804e33246668ccb08d2333c1128cd3199a333c3c88cc90d5e) (ReplayFast.packedGroup 6 0x9c00180011992332c2348cc1102e168c3de85890f02121444f86ab0d421a8c24584a304f232f471881a11bdd3296427886c913f1e643058605004a329433080e5122632f44218e2b115a36fc6614817999633040ad8a6c8a8f332c013853b08d2205c2cb889f1c72165c6668cc90a8e391e3558e328a8f10640c8860d000a11a439182cf05be151c6614e39905638ce23f8e2988be11743504e258c16181466484691c171984704c917109623545a44dcd8c1a182c002800307420e6c12a83331b8b396c15c489f9992332c66085fb02b614d42da843b088a373240bcccd004e00946648ccb08d2205c6638dc70eca371420c838b1982328c43f88431126227c06f80e901ca37ae65d8cbd00be02626e2c469199233346638dc70eca168c3c6860d0c0a378c6518cc1040e037c6f986ab107a1d0c6e282cf05be32a46614dc58e8600946e28cc3023204e26e2c0051b8a210c45088ad05720ccc1cb8255012237ac22e84849bfb069c65e4df38c1a182c30280050002198448a8917108e212c473892d09ae1354222848b0876148c0a885490dd9378e306860b0c0a21fc4218913125219843558e4f1079371e0bb8191032e330465d815b0346328c0748d9d9106077c42588948ecb183401280050eca10646608ca310fe22044218847112622bc44f80e901ca32ec65e8e2b1a32330a3b2c60d0c0a001441c88150e860b3c16f87651985328e002800102b6068c0a54817999a009c306860b0c0a001466584690816337c66188170f1a168c67d8ca30e8620f435586611226210c45682b505720b3c19988ab872e33342348cc91ac2330410380911155358630680050c1618143308913108622b415c887f194a38c406f80e9197a378c65d4ca399be330c306860519520b3c6514cfb8b461e346668cc908d206440cb8cc119761214074845f08ba329435586a0994b182c302866112262454421884710fe239c719844509ad328e6518ca49953183430280051c4a0ad2653cd9d1159329623489a91c11328e66f8cc3000a09541cb83330572371c4564c499352198240bc40b199a009c6648ccb10761aac40b85a5032e22ae65d84850c0a11a46f982791bf9205e2058cdf198618340028469102a1f8e1678547856a22b442188d1169114ee666860b0c0a001400087e3198a1e6440b89131892210c29d854710fe054240bc79908d238423f1ccc90b9e330466684690322106445587e3102d327e6e78928902f11a46668cc90b9e330420c88ab0b8e183430288168fc70b3c16f87e31985312630686051353245c4c3c84b125a1bb2455c5c70c16181400280010e8614ec2a3883d10720544355878d1112198442cc8571239205e40a878d1d2d205641d86ab0e451f8e3068605000a1d9615a8741915a210c49486f28e47182c302800307420e6c6d98255066624741afc25101b7215c4554027800a00046648ccb08d2009c3e080db19a617343b487650e461f8c66885250e9233b4390893f10a6221c0a8815b19820d7c663874119da3864729435f926e211c45789351086255c3e080051342330c36a8d7f056a2054662835706be204a40ac7af0812392a3f1c7650e46009c06d87691996332466985cd0dae1f661ef82fb1aaa330c17f87738fc6331a1efc6d70c5a334c3b987d9198a0f7c66383f90ca2340c685820b131a2654193831687bf1b5c3b987d9198a268466186511a0626341ef833913211f6631687af05de1c3a3b9c7430fb21dca391c765004e036c3b48ccb1992334c2e687c1000a000466686af0e463344292874919da1c8449a893f1086214c4ab88871022205c0aa81510f2a0fd40cf815b198a216466047238eca009c06d86d70cdb1f8c663872319a6332466686af0ed2332c2e687c108d2261c662879507f220544ac8847122a26a4310866c930f334c6648ccd0d5e1da466585cd004a26a4309862b005632ec6248bfd130e1cdc64f854114d131260cb82ef0dae1b3412f82a31d220e824d4c6d70b3a11fc22f845d0c3e3a1439b898c930f261c5fe4765804e036c3b48ccb1992334c2e68ccf0e961d9438e89a919a21dbc2928ca10b7a14dc2c287e69353331c3a585cd0f8211a44d48cc50f260fe44098959108e234c5a4c4471c1926a666389a905f60bfc72349a98e96173401284690e4a1f64328861f0c4200ac22387db0fc232ec706847508fa065c46b8dd7109e24bc09c82cf05be1bcc3698cc2930f1cbc65547d9934a1cbc4c6471d9996334c667874b199217343e0871c8ecb332c06d8cd3199e1d2c0138769199217343b28cd10ede14943688ca10b7a14dc2b985830236398c24047698b6e38523b2c7e3004d1c96394873317fd1c762348ccd0d5e188c3c8881112b2211c48a866d8c9e198206dc0270f82332466584690e3a19b431687a30fb2331c3e88cd10a4a33b43928cc501b6330c17286dd1aaa1c3c3b487650a1a0c7411285bd0a6d036e36a83350e4e395c06d472599da14943d1862d05de261c66181190dba399c38788870e86214c49f8724930f0bbc67685250f461b540158727197624dc1358197108e0e7c45783331afd1f663e080050002332c3e987d913423344661852519da1b544c38727198a24dc49f884710a622bc4438d7f056a05441af835702b633042098cfb189119b638e8027199633343368cd10fae))) (q (q (ReplayFast.packedGroup 6 0x54e30681531cc2398a08ccccf004e18343028cc9199611a408c8cd30e96064466287931d2d06466658ccf0232334c3a58cc90b9a11a46cd8ccb199e04646698cc90b9a009c0c88cc71b8e394c3a5802502a635d20c8cccb199e334c3a58cc919be330c72981538c1a1814002846904d6065c2238e0d06c23a5c46882cf0f1a210c1cf88ad02a504663e880271992332c234819105f60ba4662840b198e0bfc661820d02321b8c164853b0e75102e66484691ca611d423e874d088e3834661883d11a10ba60c882fb004e18346648ccb0f52391466182ff198e102c729800508d209ac0cb83a1073a111c70682cf0666236c10a82b68323009c6648ccb032233141748cc71ca60094002800108d2111c70688d1108621fc4568ca31b7e3304661818f023238ac65e81a702aa052c2a08139059e0d82174ccc91ca611a423a847d0e9a111c7068cc311b608546df4191804e18346648ccb0cda331c72981910f5211a413584471c1a2344421887f1946330420c82e91b820e82336c7a9004e18346648ccb0816337c6618e5305d30014234826b032e1f8c1d0421590ae22da017ccc9199633340178447042a0ba4668852519da19b466987690b9a1abc63585bd0a6e15cc2c1847e8cdb0ba46688ced1996085466687d70cda1d3c662466d804e0ba466882150fae331c6768ccb0a4a3324223860508d22052174c2150dae19b43e88215999633242238ccd004e182c30284690e46331410a8cd30b9a1abc3ca8661122a211c47a82e919a214946a042e9842a009c39182e905f632b2174c02505d211a46648ccd19a61abc3058605198a1e543308913108622b43068005195a0c44661876586720ae23a7ce751cba330a10ac21519a2332c3918cc5199a1d3c2418ced004a39746618e651cd1085610a8ccc8eab082c30f42159ca6390417d82148e471c8c17d8ced19a239043aa472399963324013860508d21c8c66885250eca334c3a485cd088e10a441dc54b1067234c411c94911e91d96013872319a2332c2928cc9088e18142348765198e20560c8881510c621fc073c84301cd20562ce84888ecb1e94177840b0e9e364c6618dcd0b4a065c2424723804a1c8c174859d19be330c664872319a6332c2e682ef004e1d943c68cfb102a17e42be847e902b205466947658eca065c24448158c1a00146668cc90d5e182c23486050cc2244c42188ad05720ccc2e68d6119821024455476599be330c36b82ef1b9a1024301847f12123a2439c4723999a145410a84888e3b102c663402f999a009c6658469199e00bc38e8765198a1e64306860b0c0a1f4466887470e451d9638e87c1199e00946648ccb08d21d9466885250e8e3a0c39087d7127e331c4298191110e216440d88231ae6392c66147658fa21c720c8c1911b8e173c66042df9cf22342017cccf199a009c6658469005e33443a382df198a183430287990c161c8e4d48e1085bf333c6658cd10e8e3334013860d0c16181466484691d060b7c66986af0f22312216fcccf199633340138cc908d2205466382df0b2e16942d1876485bf331c0138cd119961d1c2928ccd199211a441d85c71b8e227c2be858308ba38a429b86ab106620b441584430e462fdc02282df063d227e6648cc71b8e33442928025090a218c4408847115e35cc6618cc719a20cec6bf48639bf63a046f8483b804e334466587470a4a3334664846910b2220c425886b107632ec24289230afa160c65e85371c3520ee43f88431252183430281971b5e1d9240acccd004e11a43a7847f0b2e169440a474f8afa160c22e8e290a6e1b043a74815881633446658525199e21646f1878d102a20ec41c82e70d821dd242cc005000205440aa815b033e2244660402f805e11a46658cc9199e33346698791004e1834302874b0c161abc624402f999e33340138cc9199600bc662879908d2382430586051c2120f642188ad1b59151e49d892c805f00bc66788590b2e38e42cb8ccb004e0bec7228cc305fe331c2a3840b199a18343028005199211a4431857d0bf606442238d9b1c1a1d0c468883710861aac45687231c8620f2431c59708fd2166667802f10b2168c43185830a2d218e2d1847e90b3332c01382fb1c8a330c17f8cc70a8e102c664846910721d0c6cd483d873a0fb412a82791bed151e20585c70a8e1aac41d85a31c65151e6648ccd0c16181423485470f1a382a2a3ccc90b9e33040c885c7081633342348723107214ee167874306c3183430284471c1a39fc379402f999e009c665853b0a8e331401785971c8e0d8240bc8ad108636821b0cccd0f323892017cccf199a33143cc80270c16181400180011992332c2348817005e168c3de857f0b1216343c08783090a063c43186ab0d421a8c24584a304f232f441e8cc7037a069c5678a77017e0d8443888590cd120f63a68413198620f416a87431951218e0c787990c16181401286611226210c43f88ad1be636fc06f8cc30e9a38ac0de81fe805f33343cc860d0c0a3324234802f0d5620d43a18e96805f33343cc8c010c1618140128cc908d21984489891b1086214c45688631b7e330c3718311198e227c0bb85a5031e32ec242825d00f2038c230802e913f182c3028661122e212c4968913108621fc3068a931be61bb4034874319761ce42918e18902f333c6668cc50f32) (ReplayFast.packedGroup 6 0x32fc0128111065621f446b884f10f224bc09786f302ae1d146608cd308261aec41f487d886212ec217432b99922f0c5e284bd0656215e2988cd08e7700d465f80150026004400782d719c2330c6c88cc486572f245e587450d76334a0cbc035012a18b428e8ccf1a7a0e7c3108615197e005400982f7032e36bc28285570112147c664847d0b4214c4668832b1aea2ecc5d884bb176d0cae01a8037002a004c39d832b05f20bd419f82cc8e7733242918035197e122c012873b108f33cc65e484390ae21f239dc05d007a22ac42088451086211c4688869110210c42178d73097e330405b819f0401065e1cf800f032e110217bc2cf05ae0b220cbccc7012a18b466786210c2a00d401b80150026004400785050a3e15dc2bc847d0b3e0224664873b0d0e09ac6628351066e33841668cc305ee065c5dd84bd177d1cee0448cc9012a18b401a85050a3e11f46aa8557199e34f41cf86150d761a4c669873b19a21d143e18c93196612ec63d44e982ae28a2044c0950c5a00d4282851f0b3e11f42ab8d3d073e0044044867309d232b2044c0890d0d025669e84931245022604480950a0136c61f587e70b1a06e241ac83519a536be1cf800f0881190638286410c65368673c88728ad715ac6654d9b80ba093a1a5ccc30696331a6bfc111025a054470e88729aeb005400982fb060a0b261648cc29ae700f408881571ac306840a64923804a18846668cc908d610c4468884310820e7c01a8cbf004a33cc4914d558e0a156c28e45578b2a14142ab85189a83167422e847e9a7b0e7c007843e99f70c2c6614cdf88d6379a65bc6710d9932b62d0859d013d0e861d08cc49953193c709420d85f60832651c3fb03460782646c6d302260b5c37a8ca7056d31264a38840932f1cec668489f80ba02b4127484b8c9e1992361c4b50952317a1cfc0350062003c2228643073e022404a89970ab2227c21984590c5a312427e8ccd0d561b0c6698ccb0a4609543108025085e2354425891711a6211c47a8035197e05642a8854d1002193c33147398e7233425abc56309c2116239ec73d19a1265e4cb8a9294ff15e42c3851e948329045ab812714fd1c26327824c873f00d4007839f0b3a1c2426c844317c314142ac851894ef0b2c6614709806a18840128445085e23444218643197e00c4007870909462104491470d8c261a8a1cfc0350e1a190c018800f132e0e7c384470d8ace1c1428e470988b21564221439f801e00d44cb839f113e110a1cfc62d199a32340078035132e312453b82790c420094222842f11a2210c450864f073e0ccc129805d197a1a54077439f8c5a3334327870d0e12003c01a8643132e312453b82790c420094222842f11a2210c4508615002a004c1658cc3088600d4282855917c2146407785a1197a0e7c02e8db0991b003c01880350c86265c6248621004a111421788d3108e23d465f84430a46156444f8be11996116438484fd106a03f46698cc10ba231ae0af854c989316542b185190a0a110a41ec83d19a52f8601a8031002214142ac851908b2168427a809e87c30f8466343cd879a331a567c49308b12a4e007844294ef003c4cb8443132e190c3098011006a00c428285590a3211642d0809f09ea1a924d4c39f1989265e3108025088a265c21747dd99a21f74663499791a2210c2518841006a32fc0128923997a242602e88ab8222148601e800c8a3b14842b9851c913f14142ac851c86c314246eb851e832f1b4c0128035085e32fc468811305ae0d82050c025005a02840cb8cbe910f190c323868490c714c428285168d1717042de843a821333141358cba820b042411d81048d0f1a2c30986868803004c00e8098843f100410f840290b30bec17f8e610419214e30c8738907b1b0c3504495892a10fa40ac52308851fde31284711c4503ae0cf818f040207fc20980eb1bfa331a106c2ff060e330c668820d1a791f8e22e85c10b1d1f6636e870e8faf08dc11e826e8f53265c30f460d8ad218323a7c74f191a2034643474f9016203c64447238e0632dc3fe8caa8e0720343fb8cae8dc7158c306c4e10bf110f60508cba884f22b44a388b8881700f471743df8fde1fb463641538c0e046602d825081cf0a6c213402f887a32f2013c11d023e163a001c02f004e0464316800319a219441e78cc302a63314676860508d2039c38143cf841a1b7430f40e79996332422380e71159000e6658cc9004e04640a98cc50006334c2e686d7079e1da43ec40038c5a332c223860d0c16181423487a307be33442928ced1a66102c3eb8cc704aa000c23483370cdb094429dc0e71141102e12a86bb0ca2000c2348e7b08161a8413c8cbb0946025c0488cbd049e22844518843108e23944408e351c0a33021efc7a30c5a001436b87530e1e0b3c1728429198623441e8c33906c3210c45682b682a7332c6648119088e054c6698be10b9a1f043b4836119a2149467687490e4224d442188f30a950d8617787af0dae0f7c17d8d550056330c65d82ff04d6065c66383a107a20e7a0a9c7af0c5a34cc1358e528233009c6648ccf0232334466587470a4a054c66283611ca5102e12b840a86c318342348e6300320074670836082a71d1c2928e8302a6394a205c6bb0ca2000c0008e7b0d4209e424584a3197a038c174c0b9032321a442388a3049d)) (q (ReplayFast.packedGroup 6 0x337667a8cd28d93334c3648cc899b336d466945f199a6332c2f88cc881bb037465e452f99a214bc66545358a6a33423eac7d519a51f863f08cd08fcb1f9466345e39982178c66445df9996177c66041af998206bc65e452d8a5a332a24bc4971991178666985e11991177666985dd1995176e66585db1991120e03384a50cb2120a3dfc7e90dd20d5432c87be8f771fa432c83550f75146e29c81210dd2146a3dec65906aa1ba43de448780ce1964243448180ce129424041f583ea33020fbc1f71981031e0638cbc8183030465e41ef83de3302081c0a500ce06fc081410b837e1294052810a821b019c25281bf021904160df8067094a02940824107814a1294033810699af029403384a51a55139e2738cc88187019c25280c281ef330407b8cba89cb13946644091812232ea040c081197513d627a8cc881fb330466480fd197532b665e8cd7199103e665d80f91991020e0418cba98f7334c6928cca87df0fbc663435186aa0e8c1a8435387460aa41a9434d85520e8c1aa834c81a3034465e40cf819e32f2064c0c9197903160628cbc8197032c65e449389263322251c4a3197912862508cbc81af035c65e42cd859a330a163c2c719850fc61f88cc681b3036465e45678ace332a380c701199d146629c81210a311c163828cce8a1f333c2878cca8a2b32fc28a8cce826f04dc65f451d8a721ba4090851c8a1b32fc2868cce8a1732fc2858cca8a2332fc2888cca8a3f0484374851e8a2f1ba429c85168a2732fc667851319951c2e3858cce8e7f1cfc66847378e6e334239ac73519a11cbe3978cd08e671ccc66843198e220aa41d1831887d70fac6634bc999f6334218dc71105520c6a18fc3a30e220aa418f42bb8576330a1e5c3cb198d0b061608cc28613331c1848cc2861b33441868cc687bb0f74663430f998e0c3c661431399a20c4c661431599a20c5466343e787ce331a1edc3db198d0fa61f48cc687a70f4c6634837906e334a5e2ccf719a506b66638cc1035a32f224ec49d19790a1666382851979126665e8499199100fe01f8cbc863b0e8c388831c862f0e8c154831684db019c1aa826c8823334c2088cc68d97334c3658cc8881f33042078cc6882b331420a8cc084ff09fc65e40f1998203c465e4407998a101c663427d84fa331a363c6c7199103ee66080fb197504066608101199103d666480f5197903b665d80ed1979105e6698417198903fe65d80ff19912f0e65f8d57198504e609c8cbe907320e4669470f8e1e333a5dfccd31a6633321cec39d19890e6e1cd8cc487330e6466246838d063332344c68919992ef66628d2f198d19fe33f8ccc8cef19dc6664bbb814a12940338d52811b023465d425f998a097c65d4267998a099c6664261999a09846624263999a098c65d4265998a099465d4269997609a4666410982123332137c65906aa09ba37ec6fd199d0b7666182dd19890b8e66182e3197d0b966618cbf05ca333a170ccc5199e0b8466142bd857a330a16dccbf05b6330a179c2a90dd20d5417947078e0e333a1c0c38119890e461c88cc487270e4c662437f86fe3312177cccf198a0bbc65f438f871e3312173ccbf05ce3312175ccc505d632fa1c3c38719890df61be8cc4857f0afc66141b1998e06c466041ab8356331a0c7ccc1197e063c65d4bb99982385c65d41e983d233020caccc5197606546604bb7998a392465f45ed999217b466045f799a633042fb8cc88be7330466485f3199503ce6608cbd01e633225d9ccc519a633246878cc08eeb14e437487110ee92ec66688cc519c6330a319c6e90cb218ca22cc539094a116227fc4ff19912c3e66e8cc88daf333c36b8cd0924736e466847738ee6334243fccd11a3e330a3abcccf0eae334242bc85719950d16662834519850c466688cc70622330a19fccc519860cfc663487d9b8632fa427ce61197d106e6608cd30836332a340c68119991a1e3438ccc8d0b1a1466644fd89fa3322077ccbd197603bc664473b997a336466444fb89f6332226ec4dd1991136e26d8cc889bf137c66444d989b23322043c087197519c63388ccc88fb32ec23e8ccc88ef333423b8cc8812f025c65d467d8cfa333233cc679199913be2778cc8890b019c32c84a5090912260338659094a1222045c08b197511d66668475197511ce65d8473199111fe32c84a508fd11ee6668cbb08f63322276c4ed199113ae2758cc884ef1964033835504ed09d632c806706aa09d2139c0670cb20d541394531999a32f46898cc885971b7400a801306660cdc16582e11989104e72c887e873f04440d1815702950cae088815708150c2e187830904890be613c80d381a632f2044c00f073e022422042f586160c4c122426b82260b5c04a8da10261065e19282f8812b044c36982d7056902260cb8035012a18b428e8d3d073e14142ab8d550112147c2bb857908fa167c2d086150c4218b4314832b1992333c17a826b10ae16ec209426b998e18b46678011001e09ac3398cc506a20cdc6708bbf177a131c5dc441388261a1a17ac5bb199e00d401b80310026004419282f905ea09ac15d809f0d0e0e741508ce319a2104e6638cf30d761a4c65e81bd19a6069c3a287c3161d0cae6678035006e00c4008853119a20cac19282f905ea09ac19f830f013e0e74150824486571cec3688cc9006a) (ReplayFast.packedGroup 6 0x330a371c7e90dc5218e374886319a110062008cba959f19642528d408a7314e456745578242155a5f0c12117c118363f4860c907b20f466443cf99860f3c6674d0b9986342c6684da19c6e32fa6cbcdd7197d22466608cd3197e22446624d95998a3a0c65f4d93997e33147168cc28e9b330c6638cd10e9a32fa6c8ccbf19a2330c7268cc49a77331465f8cc71a7633426c2ccbf198633447228cc49b0332fc6628cc3199e364c6634d75999a39ec6694d7199a633247008cbc86c732f465f8363197535a670d8cbc9aaf32ec7138cc08087010c66840678a72019c32c84a50fd2381a4d0ccc3197e333c4d08cc68ed31fa429c84a50ed1009e0138cc29aab14e43f484a51c29354e6608cc5198e32ec71d8cbe8e4b1c946684d3d99a2331c6d58cc2844b129429c82249a7332fc7018cc0800732fc29c84a5000534d665f8dbd197534ce0df80a51b7534be65f8cc31ae23342695ccd3198a33346fc8cc09a1b32fc6868cc29a4b330465f8cbb1bba32f268fccc71ad23342689cdb31989343e6db8cc49a0f331c6cb8cc49a07330465f8cc7198636046624ccb998a32fc6ca8cc6858b33141628cbe8fcf32ec6c28cc48c0714e40df87e9094a180a0f6c1ed198107c60f88cc08bff1fa425281bf0bfd17e629c87e9094a17e22fec7e9037e14e42fe4601837e14e43f484a50c010e8e3f4871107461f9a0dbc1bf074606da2fdc539037e12942fd41bd874602940de41b5837e02940da41bb837e0e8c05281ba8bd733242f58cd28bdf334c2f78cc08bd3332c2f48cc08bcf332c2f38cd28bcb332c2f28cc883fb07f466048219042334a40dc81b19a50f961f28cc6835333040d48cbc8f9f334c3e78cc68f9b33443e68cd28fb71f6c66847df8fbe331a67dcccd198e34e4662406180c232ea031c06319750d1e662834719850d26663834919850d06663834119890d0e663834319890f8e1f18cc6819b033465e452b999614ac668472d8e5a33422afc55f199515762ae8cca8a6f1c4429c85368a5314a466545338a6633421f6c3ed198d1de629c86e90fd21de23b8c7e90e221ba43b847778fd21c4429c8776903b20746694827904e334a416c82d19a51cc63988cd08edf14e437487110fd21dba395c72b19a11ca63948cd08acb159466545698ad2332a2adc55b199515862b08cca99d7330c65f8ceb199d1b6636c8cce8db71b6c66746fb8df6333a3b6ccd30eda332a3b1cccb0ec633423afccd10ebe334a3acccd10eb2333a176cccf05da3312178cccf05e232fa01cc039197d00de01b8cba850f0e8c0528286832732fc0c98cc0830f33040c38cba8313062465f418b997e062c6624199997e066465d419d998a067465d419b997e066c662418d998a063465d4135826a32fa042c085197501fe03f8cba905720ac669479d998a1e74669479b99a61e6c66647b98fd21ba41aa87b88f3f33143cf8cce8f5b33343d68cce870b0e1466247a5998a334c3d28cce8f63333c3d88cc48f6733143d98ccc872b0e5466247af998a33343d78cce8f4333143d08ccc87070e0c66240a3814632ea04fc09f1975026604c8cba813b027465d411f823e330a099c133197d047608e8cc2822f045c65f411b823632fa1cbc397198906e60df80a5074606e20d9c1bf014a0e8c0d94283850632f2140c281198d1d86665876119a100c60188cba806700cc65f444d889a3322270c4e11991158e2b18cca8ab3156466544f389e6332222bcccb08ae3322228c451199511566658455199113c62788cc899f333346678d0319a11b863708cd08dbf1b7c66846e58dca330a373c6e719851b7666786dd19850b0e1618cc28d731ae466646758cea3332366c7e9094a196436644e389c6332237fc6ff199d19be3378ccc8c5718ac66746318c62333a316cccf0c5a333233dc67b199919ce3398ccc8c5318a4666462f8c5e333204dc09b197533de65f8e5f1989023e0478cba88f3332423c8cba99c3338465d4093812632ea01accbf006a32ea02fccbd00be32ea362c6c519a51afe35f8ccc8d7b3724669449189223322229c6bd1991113e2298cca8897113c664434f9996112c66442a985520d541d1834e80cb019c052806499db32fc6768cce80fb32f403e8cc899eb33e4664427180ce196413847b58fd2196437487b48f6f1fa41aa86e90cb21eda329c653199919463288ccc99e7341c66843d587aa331a1c5c38b19890de61bc8cc4884b1fa40df83a3084920be4178cd2906320c46694389871233121ecc3d9198d107e3f483a306aa107a0f5c1eb198107ce0f98cc0881b331c2068cd2903f207c669437b86f6331220ec1bf07460d5420e44218fd206fc1d183550841108e3f483a306aa06fc211438d871a33120fcc1f9198110266628cc10812331a0fdc1fb19810f5e1eb8cc6905320a4669420184023302102c2051981080e1018cc0840f081c66041ff83fe3302280c501199113de27b8cc889f313e4664483f907e334a3e8ccd30fa233423d5ccd30f5633123d3cccd0f4e334a360c6c119a517d666985f5199520964128cd28833334c660841919891d4e6698cd10ea6333a3d1ccd3199a1e8c667476799a6332c3b38cce8eb7334c3ad8cd08ed7334c3b58cca8fa7331c66987d319a11d76669875d19951aee66986bb1999338e6698d35198d1c76669871d1989)))) (q (q (q (ReplayFast.packedGroup 6 0x122c2e38469166a088406084d30d26239c59d8949018a2454312884a844316ec2e187e883832cd425a8b2f099a27540e0845d0b8e00bc02489790ace16745678b370902202404780830116377c41f8201004617143bf83610f45070629e8433166104d65958b3308d201244bc84ef13aa076c10381770a4e05640c78135026600ac011842b00ae3452092c77f0f7104362cf851b0e01033e35882210d69031633a86bb0fde2ce2060cb33005e12bc597845d01822ee4064835481832ccc2638b35054a12bc5978545088a037c017804912f21a4c34b84410a4614a442b803d0182041c0478083011629e41008023033e043c02e80b710d624ec441884902aa003418281251a1903065898b3b165e1174234822d047e030454e8201077a16941f983f1063605a41a5858e818303dc02c803d01be067c05b8867128e216c027c02b00ed00be06089d5005e014c59580c51666072c25d84af153a2cb459780c90b86013a062c0c113aa00bc0298b2b018a2cd4067843909622cbc2da804e818b012406089d5005e014c21f80c113aa00bc0298b2b0b6a16540ad85ff19fe1594410882b16622cdc59d8b39198216bc191863d0ef61d444a1894f129a1f12027c0c113aa0414017804f009225e4047808314f2008c0e080c5153903060248979039e076c07280e914f22ccc02f815b0ac62cac25f8b2d0126008c0ab8132805f03040178b330396074c54e8a7901922cbc25484b5165a2cd4661808e805f030421c82a5021a00bc5968503165e129c595815b0ac5140e0648a7e805f023c0ad8a790ac607045958a9d01922cbc0178cb688732cd40ad8563165612c459780c90dd1033e59a8b2d198a12ac25e8599165e2cac2da843881830124082810b054a0a5c59a8b1301822ccc6a085b9019e2cb466284bd0b322cac21cc5fb0ac5033e2dc810512f2022c0418023018b05ac0da40c183a6130453c808f1659012629f80c51656140c0628b2b00922a7409f8cce809303145958049019e2ccc21a8b2f095212dc25a8b2d13aa2cd415280c10c8e159c59b84390b3a1aec23f857d0b16117c0de83eb07ce1aa221cc6cd0cea200459c40c58092033c599803b0032003c2228545099212ec25784c713aa2cb45978b3500960a94062845d19ae34cc0478a790402067c2ce8045087232f434b8b310ad6050409d87430c8a017458f80b7065221ac122893b109224b400681250a2604e423f8627059e0bac6ba87930ded012629f80490a4f0d3c5954503963e05042ac8b3089bb2114006444999b213fa024c049088a14fc32c80cf1666140c26e8b370ad618f421c8449165e237446f894f128a238448185d50ade1232281c5ab0b52332226ecd4d088a16b429f8659019e2ccc28185d90baa164c2c88a79165a05940f4855b1662050458f84dd166a13fc3fc85c3167606f41f544dd89ba10ea281c045009216b429f8659019e2ccc4808903129e2514478888d11be112431b82230c76058459a8cd90a062ce43f78b3b0a4e2cc40a08b1f06520fac18e872e8a4f14fc2ad45038ab62cc40a0859f0e022c7c28f83290a061dc429345ad8a7e19640678b33153a08142d680f3027e04f40d38b31163e10e421b8b2f165602cc0248b1307d22cec666855b166d333631e87f50892176446f8945120519660ad80cf1666072c54e81d314f205940ed89d50182196459785c30369331659a8b2d1672196c3434659819e2ccc0e58a9d03a629e40b281db13aa0304245834f036a16fc21d40cf999a033c32c84e709e610ea32cccd3019e012c32c8017001e041408582a5052e2cd45898d410b7236ac21e85950bfe17ec2b18b2b198a11740dd86bd08fe35d26d5c59b011e17ec5968563097a2caa6a0ca9d01661ba45974cd3819e333459880c119a304fc54e40cf8cb227540e781c714f22a742cd85b919a203942fd80ce99a319644ea81cf14f2071c54e8165199a2cc400b800f19a202740708d4c99a316e427584db16562cbc0da802e998b12c459746598cb233146a64cb799fe2cc2067c0cf165e12cc65b465983e22a7432c8ccd8a7e33fa662c9d5198a33446664cc58a7e17ca2a4c7bf176d14fe6a68cc5146e056c2a48b370a7e17dc4168b3519a22a7409f8b31087210dc59784b11655334600b800f03da07c44ea80e3013115262a485411656333e21b8b308a7f33146a68a3702b614fc0fb81ed13aa333654e813f015633265988439165d14fe51b8159198a006400781390b2a0cb438387790ede1924595853f10c62cc2662cb33198a2cc4663c53d146d331659984371656151451b4cc3854a0432660c821105a2cec3898b36997f0a946994cbd8d2610ea65dc6d70e7132de2b18b2a94ff2a742da81c114f2166c2fd8cff0fd3196454e46e98b6a28dc54e81c114f2166c2fd81c713aa1ba459584bd165a023c388c45d09011ba651b8a9d0aba196609f8b3086ab11b459684810b2e1694100430b8fd6232a090c6e9024229fa165cccf0596330a17accd105ea330a0dfccc70616330a0cbc3550dd204840cb4089811232ea052c7e9037e1c440528db08c831964320485990b232fa075ccc119a632fc0758cba90a7214c6684887910e3332073c7e9037e0d5407340a1998a028465d47d78cb20d543eb44a58fd2129465b43618dd20d8224accc9092a32f23eccccf0fb2) (ReplayFast.packedGroup 6 0x20344048161057222cc48f88d7085210bc234846d08d600940848139003a02820b0c161067610220b0c69317b9011e2e982d5176e0b44167873f0b96292c540813b0b220ae419981630306223c4a5888b02c204fc0238acb13d203240f7839b072e1ed45dd81088b23189c45988b7123e231c46b893308521bb4234878d0b21136631c843309b118ee236871117cd04963c98125180118e62718493086618e46d1873d0c9217643bc87050a0d18e624985cd0bae1b5c3a58bff0c9218de3bc85d9847e11622ebc5b50b93124c20185628b5f247c46b45ad832a027a2c8c6930d0211ac3578791191d1526084868889db007404d44e3892610cc30e8da30e7a17043e884e3131a100c2b444e38b9a159a202c6d30c4e1bcc494892f128e247c45688d7056a0014217428b8c5a1a02111c493051610cc11185cd17e616d4201c5950bf1088e11184330806101226cc5670e7910162b3873e880735a434f827b16b50a2e219828b051f1f4439f428b8fa21d7c3a9875d0866368c5fd86190c2a1b7c49186e10516088c14785b51062209c4168bd909da0eac1d8845d0b2e2f44562816f0b1d0a3e5fd8bf30b9e0a3c201882f17b20ebc34b8b5a88072fe46f0841905aa1e645da86830643083c179428f905220945ec8bf507560ec42608bd1158a2f942e1816f08ba168c2c7428b8866136427184ed0b3e145a111c433093e1dcc39f8d3d1b462fec32486cf0dae15242c8875f04462fcc2e485cf0f96338c4a68bd9129e232410f82d5176a0bcc1078b23051610141908a4684471b5c3b98bfb0e7e20c4413882d17b22fe45fa877b051e1f1c4a6894f1192248427685970bf6100c202879904461aca276cbf517f2185430c84ed17c916462e6877917e60cbc2fc8bd90b321fc45fc45498e8610e42b4862717e6174c3fe87ef17b2102416a853f8dde24a419c8947115a0aca29ec05308b1140e4a7894c89db196c34044398eba1f4c39f4291831e07f2110cda30e72043619486490ef1024e240810d012628da09acbb7040d04361108b33167600bc08687f90fde1fd459a8b39166e13b427a845313aa140c21c8a370b4e159c29e8b310a0a1c0428d8548821b1114110802f021a04d451b410d844200bc2408b33165e2cec2d88b2d0b22116c08685d71202253c470848c821b0884599853f14f204340b282908a7f088459981d3146d04361108b33021a0a4654e81cb146d0436240802f19b2088427e80530d4e0a5c5968ddf1bc22cd45978b3b0b62031c0818291120a249c4a980cf0a7e06e42bd857f0ace169c380810d0f7a33da29fc481165e16c41f087c90efa2c92148c45b11c61232110c481165e2cec2d8802f0b5a17dc2f0853f09d613c42798b2d198a2cd44ea850308b6209c1488b370d4e18e435b8921129e23844a6848f01562a740b281b907ce08843e5453f805e16b429f85f08b5b00bc2d68b3509e2176467f85ae8a0727542818b2c8bb300bc2d68b3509e214fe240853f087d16be240843a8b5b2cec3f68b390fe62cdc38084810d562cec3f68b390b321a843c085a98f6a19422b7c5050a2d150630986a08a0f1a6430f450394f201ac04fc09f0022028a252c90f0c21120601784928873076c51b42218e2a2c7a060c217062d02162d184848093003c00b8098805f28dc0428b33009212040428b33018210e45988a37005e1292060c221010a2ccc51b802f0a0607c406087e88a0701240428b33146e120624081590ac5012651b8093146e012421c8440877b06b40694221946e01241108b2b088e15042204221965a11b40428b33146e00bc1de8b2f0a0612ac256855d166a275432380f708b10216283856f146e141c598853d005e021411080928adf2cb428184bb077a2caa2a0ccff1666141e21c8b2f146e00bc25484b7165a03044ea4503946e00bc59784a9166612b44ea81f10fd112960f88cd0890328dc252846d165a140c042845d1666165c240450388da2cb44ea8b2f096612e425b8b2b166a2ccc2cb8481091215f428144a593aa28dc0178035031e0264051820703fa100402f84610b2a16e409c847f094a2cbc25984b916562cd4281c5631aaa1aea252c5b90b2a012421c8b310ca211042b186e30a82129459b8649103a1c1c1968b570d461dd428b823b045a0a1c28383e71b450ef65968503077a2cd42b18b330ace2cdc23586930d761fd459d45279c421bd21dec4c10779140e59684391662140c59a8cc509822ccc2da85990bf228dc4138541166d140e21c8b310a0616d4293450388722cc42818527998e2cca281c595094b2cc42fc882d166e150451b4439887210cc5958cff166612ec5968085146d117e37e861e887310cc2238b2a844308841dec563166508860248085165e12dc4ea8443018328dc060809300a62cbc1108b33096a2cd4323835588b21562191c8ff1235088651b80c10126014c2cb81f10aba16cc54e85f90382116432486430a0a145c29b89790dae04f430f8b1f08be1cdc23f87a3106d07063238458818b18fc25240c1946e13bc049c049087d02162e380c113aa076c10382050b86059422e84c9099a2cd42d28177009225e423f84810ce219d4049818f010a008c087802d165611a4215850911ae05642c7851f123e159c36c88790e1e0b3c09840c189be030435584c703822caa060c4df01be)) (q (ReplayFast.packedGroup 6 0x247c463884d114e24cc16a86d30c4e017419c800d1ce635d440ec7930de91ad601e81150da60bec13c83d304fa0f9c1ed805d048a1ad416a82b5115e252443480bf0172068406f81fc8d6b0bac1328396879700ac67286b50a4107663f481ff0342272c4dc85d303b227141e5871d0672270a3f4c0df01ca07fa134c26304d209123f1c18903321f76285858e8f9b33dc084843c8f931b7c3ee87388f0323a41f6c93b11aa10a20a4c627069e011c2228025029200d467288d1128e21041f681150946148602c85208b9709ec05d43ed806a122c18884a305ef00f40d38670829300943138433088a10bc468894710821e02032ccdd107d011e21980470b960524028806507da1d5a032c5670292004c00a806505ee111408881590a710bde16b892305ed052602384330292159c2e54781921235a2359c6d305ae1bca2e5c73d0e7e1acc491414980ca00b422285cb0c4e10bc46b891f10f2234c4a488f511a2251c4208111008e10cc0ac8539025a0b5c0bb89231b461cf43a186490aaa15442e38149001a017424c84590b9a173c029881f040d172e03281110866122c36b85cb0e7a1d0c324875702b21e0424947c582121a1a3c0c02d088a11642e680530aaa23cc47c88f5128e247c4a488a111d6235c43a8cdf085610bc097812d08d211b430381770146026c12a810900ae1df61ae82508ea3233c4664715816e327c3794705904621d2358c05d04f6094a32cc93b11a914e60168627025e133e21785af10f10fb6324853881a31e1c1a94065808e03446c282ff00c9032e2e180cb02da06e2032c43300ca1dcc6d14341922a0b7e4a488e680cb1dcc219873f00ca159a0e3cce500561ac2066c409035a0802032c4330e7e192424980650bb21962032c49308661cfc324877b0dc2187438280d1086a01940668023093e1d440b6859d05bd0336032845d01a21c7421987050926071c06683f306821eac23f8cdc86831a5c6f040cd88661c1403281c7021e117423480d10e3a124c39f87430dae1b3c6c2848b088a170c6cb819b0b46378435580cd0d761a5c1f683330c9e0d0426980df040d0d0647288e7128e25244568915056e0b3c68740cd88d2122c2e7815b099e23a449d88f70aa9019606884330e7e1d7c24986e10e0a019430e84350c921dec011871d0866126c6d087ab019a1c541f940cd8866126c30e84350c921dec0118da10f56066c24f8d690e3a186406683e104fa0a0434b83408ef7014422c43418c2a18641cd839d0d020bac1388245006a014c04d40cd8e3a19241f686a3068220b42c7819b08b2014c0da820680cb034438e84330e7e19243708705092600740088463019a127c3a8816d0b1e066c3bd83ed00ca1164029809f06fa04e23bdc7ab0e3a1c5634b87148ea31c7423186e107de0fcc1a086970b1e1eac38ac5951bc1033606580cd07e51c1636f87dd1b451bf617782e70ef11ba667b809a8dc7102410346b7801a1ad662488d08d6301641e8c8d1128e210408a8520826f0bfc6c240d1886a10cc1e886f9124633ac4278d2f1b461cf416487870c920cb435887790fa6034409b8d0c8d630f4469784331246368c3c386f919d610d42458445069e189c3b98d69034e00f4338803501a23432338cce500b2038c4698d4f016d18ee6b688d087a3011c219863b022a0bfc33887730e7e368c3a187570d9e0b543c9862707a21bba338c04705fe10cc33887730e7d19c6338804705fe045431d84330e861ac435a8da307de1b3c36b833305aa1e4c15b88b7118e24cc37846b5808e1ace17f87728d63011c17f863b08660cbc3594671808e0bfc31d84330ce20f6439f832f0cb119c62e1863b0ce2100c2704671808e0bfc31d85c30ce206b421984930b9a1ad4358845900a6081a35ac2410d671dcc32c46b18326063c0f480e308da1c4450346718ba20ff40ad8a510c02138232cc73f1b4619243bc86d68c7710cc2e5863b022a1d0c16a86d30c4e18f637983d187a224a231dc433008e1cfc17f87d289c7173c0ad81a114610b460b68022851f05642aa41c78b6a11742cb8d9681a305cc1a84047808e0a3c3ae86490e8610cc2e582d109c6124c21a84450c4e116402880530fa2368c30c86150d9e248c08a8161080a0b3c16a863d0cb218ec20c85cf13ce292407281c701a22b1a32cc48b0b8e20b441888270cb211ac2148d6911a2234c4a38949115a239c15c84d10666038c67b839a8c7b18f441686a28cb31a0434185970e22042231ec63b105e1a8a31dc63b0c7a04d42e780e513cd18f62e1849d0196008c6cb819b0c72081a31dc2050c73173c6c3428f8866011c14745cb8dae1d4c39e4591916a04bc293c8ff10f51366426800c85a31f3416842df88c61f442c782d18dbe368a111c00d03070ae40b1cdd91099049602f8022808f111431c84d90dae248c0b086e10dbe1b3c2eb8493086604540238125056a0b3c16a85670a221cfc5ff863b0dd600d467b8c0102721ed400e811702121f8c21e4125888a1b5c49181610c2a18642458445115e25244738cdf1166247c46b86270852159c288846908da1cfc09281090d261a120b0c627005a025416f842e808f10cc26c8923022a18e436b86270dbe1b3c30a8619089e124c11184450ace011c15a8405116e200429340478e7e14442e981150c4e0b3c16a8bb7008e) (ReplayFast.packedGroup 6 0x1a7c56687130ace2b2a0e3c627086635a422281c708090fae1f583e70d4510164a2849b093e10cc023848b088a1fa417d8161080e1d1c20282cf05aa042467b85250836172638e8cdd0741106e08685cd0b923282203cd69080e1af435d8d75129a085c1f383db05aa0ce418d83250836068455d4407889e111417d84068fd30c146b488a300ba1fa2451c7470a4a2fdc2ecc6490bb21dd23f4cd69007a045422281610da2228c35e86bb1aea09e44a682d5056a22bc4a488691ab602e40cf81a10bea063c3f4494d8e3a337463d48a3889e1114203c1610c4e1d1429f810919ee228c00e87cd08fa25346d0840719f5253667b81091ad210046d0810b081233ea4a2c0470da210cc6b4848b06020762451c161006a189c3a2853f19ee04e4167840481531a4c34b86bb0e8a1f0c5d783290ee1011e02384928147093c6fa8662808f011c05483110df2028c219848b088a35a416f862505ee028c05486f905be18942358047062210cc6b481a7007a1b5c21a848b088a228c016842d0e0f234434cc94710ce357216fc65119f102a625180a9014610cc245805901c60b7c01e81150e0e1b5c22287730e721d5c2e6869892431afc40fc27d0d451a66236802b001a326c26842df8152038c05180470866122c222846d05be19243a98757044a11642e6823b00a61344474893b11aa33c43288cf904f60a1c4b042df8dae1ce423680e3091625f434c869f103e33c435782de903f11b467c827b103e2602054c0a909451e060ac8a688e0f1b5c3a987d30e7102a649080a30dae10cc3b987390eae02a421980a312fa1734245844519be11ac31287808153028c21986d712421dcc39c87570c9225f424f80470ca233e422c80150042173402980a91aaa258c4b580e502b2063c306c707027102a600f8015013a026c08483390c1a26441ed80a88c1b166c30640a99306258c4c880a907ba25c24a1c5b51aa923b647f88ec9243248405180470866122c24f897d128a3554234897d0b9a11144a186250f02337a4a1c97d0b9a19444a1827b19f21164112898304760a1a4a5c27b173d251621980a312fa127c490894508d6252c22c823b129a25e24bec6d70ea61f4439c49798b9a1abc2e48c86929b1b5c34986cd0ea61ce24a5c0a30dae10cc32486470c861ce43e885070d5e266a4a2c92101461b5c02384330c5a194430f820b1286209e41384589287194436b862d0c3e082c11e86490c8e0a1c39c87db1285248605184330dae1d5c39c87d10d261a6434f87db12422b3c4a1c62d19f2250c19d827b0d0625f415487ae924324843168685128733e4084833b04f60aa44be492188d61abc13d8b8e921f1ebc34340a38146124a451c0351145148608a852092131b4c16a8d58920700f40d3814a91e3015c70f48a38df2213c686805704f6193c05f88691292228c3588333066e21f453b423782ee08da446c265111923ae07d824491bf016c69348dd83fe07f42e48ce2919f374405b48cd99c6081a45bc8a511620ae2455c22904720c5a179c2d505e5030619380c0914f122c26880e50945223e02f809c911b097c122488b99ba2efa43dc0df01c60654200426784c2099c122484b80ba09ec12548318d7e1a12415c91f114e208e19d85a18c9e1ac2179c6230da60cd43cc8817056508de5db8195005209aa110c5970bf505262e7846b1c1a234c4a488e709a203946b440a3888a10cc02381490442028c11782370482192432386431046122c2d083170fa6377c38e8ce305aa0bcc2e7815b1485208e2da8509104617bc18b87d30e721b8428b4823891616864118310814708840a4804705f610cc2228459046a08fc02880530b4235a424f882b014614262ca85fa8147058431385ef022a028c1e5818f0a2e142409c482b8866111402381490442116411280530b4235a417d8161047e189c415482d883204d2415c115062e20a42e7815b01ca26ca414cce3040a081c0d683cb031d073610285cf02b628c452881cd1365028e3698161059e0bcc15a88b3123e235c7068ce708d211ac67b81090145209e11f83168af715ec28b45a1808e0c440a48459046a08ec1108433091611142d088239a1635a4328803d034e11ac02e827b1c1a02fc6e788d08b430c4411286331ad21f441438d748443052402382fb0866122c2d08923062208843e087c91ad1175e2c285168b43111402382fb02921d2c20282d5059e058408685cd0b42208c32386430bae17343a589a519561abc328861f0dc21ccc28b8cb30b3e1fb4658482388b21dec0298139003a046c28b859d0b2a026c2368c888b43173467b85a1176e11b43018711191105262b3814885bf234c16f84d28a7f1b4c16a87930a7d1f3601a87cc904300d46864149808e0bec219848b0292248c18887390f821f24251481f8b3a1c423e4c6f9007a069c02e827b017e21ac436893b123e212446183c906660cdc3e48a7710fa1f8e01688aa8f93043c427802d00190526023814909461b4c17d86b5891607660d3803d022a0cec02e827b057202fc6a788ae8293111402382fb02c205243138451089e0d3c219848b062a0c3408a87c91ad2127c24d8773007a214c39c86150c3a0f2c3f186b50d46207c1328245054a0a7c20386bf014611fc2d18597073a0f740ec426585d60994109481f8da60b5415a88b3116e))) (q (q (ReplayFast.packedGroup 6 0x77405b800510e20c6421644d3806a3434030846b034e09ec0de8981159e2ab2202c48b086635a4043846b02c6011c227803d030e0fac08a844500ba07740c7818708d60d6e3278625088a158c214820111aa102449d8ce3122e384a0eec03d05f6122c07281a1016e0d6c43588710d561abc49d88c70d7a220c47786a30296229c1e9827d03ba042c4e243eb888a067c1ea83eb0d5601741ad80df01ca063c2b1820686b7233c2694163810e11ac2198d69088a058c18dccf101c6016401588d51276217c12d80768633231c46d41838a2200d46d0886d0045058e2198d69088a071c0b18435093e126c01a818306360c62192c0e5063f068405b431b810e10cc023830508d62b3c5f28ac1027e29120c1c03502c610d424f849b03060c664278d0d05ee21b20c1c511088a10cc0238d69010e0c1408a81630c4a11ac24d847f0306037c07285670ac62fac3a288288307067c6b4803d0916017405b83ed10d5058e21980471ad2127c043846b034e0c1c0c1812102c5060e21980471ad20c1c368848b03b210120b1c1bd159e2b02043c4331ad2011c32880870c5a0f3c1ad811302c6060c014803d060a14940ac8151110a247c42685208307058c04386510c5a0f3c1ad8113008e1b542198d69088a00f4182852502b205444448881118e252447e88af056a0ae416782d306661ebc08489a9177e06543a48e0e82eb1ebc145416780a626ca0b1c0870ca218b41e7835b008e10cc6b4848b005a058c23686fa82c7113c04386510c5a0f3c1ad8113008e1b5424d849f086635a421a8445060a05d418d81630632187a0b1c6510daa0c140c187ad0c5a187436c86db0b1e01840c1802d02c6004c0b3843d08d204f442a88c711b610aa0b1c061030619440b1802301ca06840ab89ab0216022c41841838226017408487e30672060a18dc6510c5a0f3c0c3830502261b54496861d0633082c09e831b109a0ca4192891f0e1e22cc3b287ae830f0c64115831e82eb021c328862d079e011c182835b0daa126c24f84331ad21ad424588450ca218b41e7811309d205d430f850f030e058c0b8813d109a247c45982b9056a0ce4167810908120e5a0bac96912de04fc4c54163822601840c3817506660ae40b1813c89d306842744845807a194431683cf0226067c496805d027a21144268949123e21a445980bf0572091c19c810912e924b631686510c3e143c0d5832b12432214478c13d123e2132287c6db0a1d1ad6328862d079e0c1436a86b48f5b18b43d6847d0d1123763d7870e8a1f1b64287858e86b7021c328862d079e10cc6b4804709160d6c236802b0df7038c37d47758f5e1a0a37dc0590daa045401e83050ce314844228841109a25244a3891f10d2216c45980b9082301dc12382b886b7021c328862d079e127c2198d69008e122c1ad8411044b106c22c8225047e0c6a20dc22f04820c6a208c6510c5a0f3c36a83050a4a07644c5861f0df62fdc3a486bd0d761e8c41a8837082217ec67144118f5a11f4145435b810e144a15dc2cf072d06660c481990b1d021e2198d69088a021c0e3c627037f00b421788d1128e210409ec05d0fc502a637c82cf05b20cfc69440878152071c31384331ad2122c222803d010e11b401580e300b2339433888d5034224ec42f807700ea09540bb82571a05021e05481c7091610cc21a80471ad2127c24d80870ca204f43a387750a4a106c35e86bb0d460fac1e983db15fe20dc6238c1d034233741ad818f152104f601a80a9038e122c2198435008e35a424f849b010e0c2418786f90ca2113c2288269027a1d1435e86bb0d4609f40df862f05c6084a09ec0a9038e122c2198435008e35a424f849b010e114422788210c4e1b440308035109e1944245813d0576063c09c82e30fba06fc3ef89208577228c0308057007a213c07281b5016e21ac49d892d11ba0b3c15d82e30dde06fc3c9827d08221af41f848dd806a04e403f8567139d228e01a884f19ee219e43e8138827b00d4427819f0342063c09c82e311ba03ec0df4087909e189c22282c505ee021c236802b01c6016467288d51276217c6b14087909e1be431386d10ca21114410805711e21d1c4518525027a1bcc37682cf0f1a1e4c16486bb0c2a1a0c0438680827b00f4494892b125e251c4a4891f10ce23d446b854b0aa2383409e84c3016d23c6410886d80c21f7628887dc85ef1be41a586e5059902a602386d1086635a4245844501521d1c268851d05ed1346313846d0056038c02c8ce511a6235446b89491276247c473885f125e134403a80770de61bb42e685cf02ee0954167836d0f1a101e20c83a085ef02a420381c7093e10cc6b48047086a208429282f68eeb1924194877485ef069c03081bd04f6260455840a98c4e10cc6b4848b088a0bdc20381c70c4e10cc6b4848b088a00f40d380a9005a1c1c21740a9886635a40d3803d08a21944023843509162084478827b10da02a448f88c313021a8c3e0894c9303085c143897984720c724a6c27b006a213c0d382fb0f920f2415e8337128b33dc09c47e9832a0e82203c0470866101c18388a2880f189c2198d690916111417b84068e2705e403a4407838e189c2198d6909161114202802d085e23444a38867007a069c6ae4405893e10cc6b48047086a208403081a7060e06f413d8ac5154a) (ReplayFast.packedGroup 6 0x343e42b843a9a0f1ee456f4d038ca21aec3e886a099d738740a74cdf914a093a66ac1a102b6153c0a685c70ba2001466c843108d213da669c46b1691334647b886a811f023c27f4ccf8f32189423580e51996193c12c805d0cd2244c45e8d6d12b2093c12882790666333c3a283fd0ba61abc40c4ccf909e1af435386a90d8a1b0430c824505c629da666c6510d761af43504ccb83420fdc18381bb063a2afc4e082a1083933263938cc7920a2302662c1a11987017c06a4c598d9217c427b4b55850a03623dfccd90be23304047c08f09ed1ede3df85770f6d039e1fe8b5501ce3162660ccd90be213fa65ec05d016932de12c8662993f374c0a74c9b925e2464647c64f1c2131ee35482990d4131ae35586af0fa21502624c6d305aa34da389c0e90e25244602c80e112210c7e02c80e1063d311e02d82571292094260ec659085d2fee46788db085d2fe63e886a297eb1b4c16a894697e7045418282b497cb056c6b04bdd8ca209544a48bd98496262e13c827b13152f463698e3c976b1e346f04b5b8d5e33525abc11300ba233a59dc11102ee20a40ca4377909e248c0bb8377031d2cde6ae8b359aa2092a4a7c05302150dde1ba837707ee0c424a4c333066e0c4469749478f261bba49dc491114124e601a8138925722cc492ce5514fd247e36f87db0e71184630888b29223069405b490d88ba11fa1bbc37306ee0ccc1678a7691ff11b421548c78666168419f48c5918e231244dc8c71135003647f800c913323fc44c4611923e184226cc91f09b1212649d884891ef24ec47b4877927621da482c93b127113764a484dc91c7252449548d39292234a45dc949117521d64a488749083251c42048e1920a238a31ac9250c6921464a788e08c6b244431a4611921a1842006c85100192126424800c9083210400644418882011c221488d806a22320c0c33b0301242e12d890a86331be418c45918226164253cca79107d058e4118162814b17140524b318f32341a39dc46b0e751526316854891ab1b7446a48ad80c222b2597c1151105099601c826481530b5c054487b81ca21ea596cbb71a0514c6328853096571f446b840a180560282591c1171aa51fde32787f68e07202c38146c3895e1b0a58fc44719cd29164918a4495ff045c69a42cd8df20b32562c6f91a510b1e37c82c685931be41644363806a0d8a165c33b05952aee37c8cca9563120459742138412084a53bc6f914ed29161888a44952311ac312802d0859079e2e983fd03cd2a062e6854a810f1aec04345498f5e152253fc25900ba193c71f40878ca2021a53ccc55189e202462c48a18b1e01844504a4b80ba193c19c825904a239441584a4785f60bfc522c773132d290e32386cc82eb19440ba4a378c921dda391c7c10ff61c8a4f4c0e100e5279e089866c8cd71e5433548d585c223524cdc7830f75262e3b986a292eb1dcc14286a292df168c3dd494d80420b7a4a2c7c30e3d24d63ca892d8d5e199a48ac111033e06b40ab814c9217193c02d833b1b89241e02d833904ae01cc15b88b310c3247c430421d84160872477c5cf18d523664a389071b15235e0d0814e86eb1be416482cd059e0ccc1ba48d58c5a1ebc2b3870e919f34b400648bd9292245245bc3f5040d10ce2198610915f1894678847104ba0c8e46c83230cd122b60c6809a8dd3017c01a86e8914f00d469248a1806a066404d4889805a359a441c33505fe0ac2438c6430c3d219e3d187671069011e023849287df067c1f7485d91b621564328076909b063c0ff479b860e1f22329c6530dca0d2c3cd87cf8f9e1e2a422c1590aa120c64a389349053055c09643bd97720ef23f1c5cf0ecb056c2a945918b220ad237dc2d302fe04aa35ac947117914fe3a2853e8cdb0b4c69b461d88120812290cce31bc1143e07d809c89d30ce445288b1056d134e6718dde886724ec48541bf87920ae445888c0810f1e8c1454047886611146b48087008e18940df44d18d561a8a1f5c0230c3e01841f5443584aa26a2203c7430e921af46718838880b252442e43eb8caa163a112c6d50602052619d88b70b4104f63a386b31252251c45683050129011e09e8087093e10cc6b48047086a11140a4822507d6213c327882100ae0b9437c86dd14ee0ccc675846b0c4a134c6c082590cd90fae071805908de122c678802b11a623544a4893b11ce217c6f4840500ee34e412a825d05de1e94203422587d6011c09e8433044910162e788a687d7052409e80870866011c2928ced08d62b3c5f24149827a021c2198d69008e122c22286d10e8e052219ec84f176e219a185cd6d1251060619c833d03020c2c10f435b8b3217e218dc2cf12890526311846b02923834268818f11a2234c46b89471292247c45088e7125e37a437686f30f1a1e64167841907420e6c12a83330c9e017412841638dba1be432786b106660cdc1708a76827b021c23584450c4a10cc0b18513005a10b44688947108204f46b44319837a04740b782cc83bb03940d08dec838f1be436e8cea8307063c0c481b482c710cc6b48445038e058a05ec0e50179058e043846b086635a4222831b0936127c219843502c6186c32a818282c700d40b1808708d6113c24f84331ad2011c21a848b088a00f42028d0d00ae134c1f581dd031e0d6a0eec03d0c4a11ac24580e50342)) (q (ReplayFast.packedGroup 6 0x1a9427d8045052e0a1c69c8ccd060a14fa3e7c47b0f9a005c21f434386861f3a4a2c94500b6023c21f803b022a188c6e9c4710056373646788db0861372601588489b8f369c0aa494580b6023c369802b1b8e0cc44a28115060a0ce46e482b8928b1b4c08a83051b9a19444238453128a10ec01e86a10e8a148c26e87c1126e1c826e6c1151a36372645984d9007a211a6e3c02b00b6023c369843f0076045426c88b31a3634e26e2c46b0851370e35e86a68adb087c46488cb0a061fac3e5856d030937063278623114a245c12782790a861a9c3c886ab0cc536f66568dea9b73037c07e8db5834202d26b7c7f714671dcc51946e9995a1ba26a3c79116b50fb61f689169a6f037c5d94ccf8c4e0b5436986f5125224bc73c85af1b5a10ba63cc1a5016921b6000842c83b30bfc0ec419b80c621b20c5c18b0336163a38fc71f126e238c379494588a61c7466e85f10d7a37821bac8d108610a0e1418244828f1d144a2408f909e0dd436e82e514ee051c04784710c4a00ac6cc8c791149215612e87990c4600ac2388cce86eb023c0a3843f108e003c1ba86d104b6016c311884f005611c442a8799191e246c6ff807b02ee34da42ac02b08620cf446d80e110a90dd60a3808f087e00ec6a68d471a1e051c18883751a75351e12d864f00b6188c13d81a7049e22a46b6886f122602d406f80e301c211243c886630cd2318e3558c62828f051c660c62d0ca20f3a5ecc0770d1735bc12743e39b9e216a0a3cbd90da236d4047884f00b60f8c3a3836b08da1be4328884708a610ec350868b028e14dc31786e70c3d14b6236843087c736d4047825700b62f6436886270056213c423843f0a5a0b3c171814708da038c03b885b10be373c2a38d47199a1d144a341478ca2095c02d84530d421a946dc8147199a1f7c1f1827d059a09b430a86850d0611dc3dc41478d4a09e419b8307034e092c0a38d8a8a5b10fc022843b0a5a211c047805b0056213c660846d01c6326a660c65108a61a843528db905922b143728cc107c52f66047843f1a9a016402280410876343c49186271b6a213c12b8dbd05920b3c4a486511a0635643a587930c521bdc3df89290d7e35b45ec4dbd86221cdc6de40db81b625026dacdc1066236d26e0cd851a760c4c21d843f0e6e35346dec6511b771aa463d82869b6f148c21d4db5811e016c313802b1a1e21f44278847087610fc296800f008a36d432884530d421a946db8ac51b7326041f44db7867e0d1c660c3a3050e0a5c6604db588da038c218813911b605dc43280749b67068407080b49b63188c3a587910dd9352e2928d4a9b330ccc02d8d989b5f39bc38f4dab994a02d26cbc19f0401362e35086a50f8209e41e44d87874235c61fa83be9ac7068c1fd83c695471e8c3ec441d8a8e1bda0dcc3f70372069456f841d15450dd6311808f04ba1e64427892305920b3c3278c47114a35b42a388b912260dd4647866302fa11a423786ab09ee17dc6b0c74b0ded35663288d0a9aa71d0c3794d4f8c9e323c6fa8c46983b30744524d41849609e413d85309a731dcc32884530d4116063b98651050a1aa22bfc57f0b020d4220ec29b0839333e667866886d7189c015843111b616bc432892f0de61bb41b5836d00f534de09c82cf1a6b189c2188e7f0de9326e64d8076999f31e448b4c9b90be31e632c843098c711a427d4a7182b60c1c0d18d4b1bca053a519c6ab0d4d28b621788d7906615422a1c6bd19b21a9a047c08f114506ee022843e811f213c0dd82e5006a175c1b181bb038e0bec28982e5006a213c047831102b606841fb81b30876148c39884e31c3a04e45168a33112605dc2a181e0811f0d8c42781bb05ca143428980350876056c0d08537027216cc2df8a2d1462111c2e88cd9011d175e0c7813889c7056c46b41bb9146138c0c78a711a5a06ec01a843b087e218c00b859d0b3e026c07e84470bae1e642358c628baf1944681874b0f26342c314877918f2167c2eb87b889c7228c53881bb06c610ec43185350af216742cf859502b606840da8a3509c61e6462cc45309ed2c363cc86ec952f0b3c09c4a7183760cc621d85050a2e15c429b41bb8662343a0d9c1bb0b0206ca4acc06308cd213623484308f7f0b6c171824486630cc42858511006a213c3df818f01fa17cc22488a3027213fc426820709f20b6c363841f08e606c41ea81ab05ee163a3dfc36312b2068421d852d0ab633fc45187990f7e1d143db8a7119622c340e98183152d1efe1988959087633fc45187990da2189c01a884f19b21efc27b813908d20b3c64d495986621b44313865108f6114c62c84f70e8a171c451879307fa1bb4471895910261f043504331909e00d4198818f02720b8c16d82cf11461b44313843f0876005c02080450ab633fc66780fb048a192c23587991937326c37a464b8c521ae43254ccf909e00d40c7813905c60b6c451809b0132081c14d82450fae19dc33e864a86630d8c21d843f0a5a156c67f8041008a228c198810b04720a5c1528ccf1997194435243319146039420683310e8a174c50a440d83420c1c1fb81bb1996270419389c48663228c6668ccf05b6103418483309a67248c1888773148a156c6d14d2d9246213c16d8bc9059134a623d87cc9a4f1e4c3764d25860e068c0aa4d158b1a06f2224c5f70891) (q (ReplayFast.packedGroup 6 0x189401684309cdb2104424887310d636e47364e9d85a6386274dc2e107353a6602c8029007a05e40708db307c601d274bc6230cc53a56294858e9acf04446b3884110e53a4e67f85b31c593a4600688a89d1f01747444d7d9afa01d2098c2d9026135960888d649d170b3c16b833f072d3a2605c884910d51c2613c87089d0f00b4088815902593a0e1e383c505f60ccc166436f85a60cd41b7488382220b4c4414bf38daa2fca0f3c17b02ae079a726ce4d11293a0642189329cfb080406382069cf70964252c33700b612926e1c6ab0d5e370a6c7c4ff09f21aac6c74e7588d239ce12a809e9cdb2cec04f4c6b8cca19a43578c6b0f1a1d4c387471380b61c4a735c585074539a66d388c11ac5399e209842e9bab37541df4e659baa0e7a00fc01f05bd184636a833b0c9e184472d4713805a1c4a731c33b1cb539863e187490e41358631187911ac1397e41888f29cbb1aec41b44a58c9e09421afc64f00b60d7c2524e5b8daa0c0415c4c8d8c461e446464e598b3617ea06ec19f01b9394e12d8bd89ca30b3c2c84e4f88f61b243434bbd80ee01d412a817717791a2e345807a9c9b21dc414c11110511c4e23687129c97016c12d884110b601da724cd6d04a52f6602d8bd89c8300a472080749c7b0c4419f8e3c84d700b41354e47867e29da722c33f05c21b7453b4e438c461982720c12d10ee217a008c00f0022035271fc2d70a7138f649182cc9c770c4471bc33f12460b1a714c6d5060a218a702c0771bfe246c3fb4b5580be2ee406a4a9782ee3812224c0fd089124963128e351951088e0d68b54811f38a421f8019108e023c08a8e37044624940c783310dae00d46f98a7f1ada244c71d8753148e2a5c5254e3b9be638dc12c864f0c4a249411187951952198c5ad84690d5603f427d49259c52343c1988e291c7625f42918e371bf637cc0478115007a2f9449288849c770cc42898df307fa38ec2108dfb034a056c0d98a2a9c7737cc71b87950c4a37ec04782231c521dcc02e8a7f0c9e09644548d6d10de244c5ad8ca90cc611a435584fb0d4e09e471cc03d1b7138de1988e291c2138d63128913122e35b432c8e73085938ce2cc87ba8843108411c842295ff06ac57f4e29866238a42894e318c4a10ba3e7c115007a1f3a717c6510d761a82714cdfb1be6023c11183391c52149436a8115060a00f415c88b51aee2f940aa818f01fa067c0ff85e3087638b628285369c57046c29b4e29908e37cc04782230672111c29286d5022a0c1401e82b9116a35dc47d8be502aa10ec28285370b66350c0754e2799c60802712cd6f1a71388e22986a69c43395c3934e1f8c9e23446b688de9c3716dc2fe42238446023c6fd803d066204546b78e109c331b5401e8dd68447211c02c808f0daa00ac6f98339087e00ec08a8305044527a602c817d13d137ce1988df30a25385e02c8177176e038403a4e15822a384e01e88ce87d7187c32b83ea9c13371470984289467193c02d825b19e2234432c8d6d122e094412787f7067609e45194e0381fa067c0fe4df3811e0cc408a8e091be6211c01e8d6f19ee00d41778e029adf01743278dc919be245c13c827b1add384e23486e89c0f23cc2a94df38662382404782ef0daa149418288471c0e33dc19882ef087e003c6f94dc58c4a111c6e24e07807a0174312864f022a096c238802b1b92136448b8d091c0d38261988e091c2310fc705c01b05bd382632883310f5e023c08a82ef0daa1494182884700ba00f470384d900561524001847a9c0f00f408a8885116638045f282b9176e3816199839a9c0737cc21f4cdf84b6372466f4e01807a04546f28be5081110d619984349bfb0ccc4d44dfb9a9a10fa6fcc2eb048937de2d187b49beb1b4c6d84c7980b2038463c4df3803204e26f8c02b09b1379608a8de49bdf11c401584309bd7062c09c4de786662cc43764dd7822a375a3e7c1a70f9d37960d382ff02a9348e0878d229bc739dc1e2452f8e862fd2295c52b0a5e163a6ebcbf31b83003445a4d7d9082216a3e7cd7d02a914fe2ce85168663023c36987cf1bae00d4423843f00ba005c01d8041022a14fc3278dc1029233dc1988d0f0ee611ac669844711a2196442089170006351c04d843d1516319438e825f1856042c2b64dab9b5622121a1c79d0685218e15c82b505770ccc15d43319bae023c29f8dc119ee0cc229fc08f087e045401d843b0a46211c3138863189239e4494853f1a1e340c6eec74b17e914fe08a8c49116a35dc182853f02aa069c66648639bae10fc00b843b19ee1f3423e88630663189c21f803b003210ec4238dd70662023a6ecc47d10c5375e02d87cf011e10fc01d81150c4e00ac4a2c46d1b991f3e04787cf128a37064238a7f114a04544588c4899ab03f46dc815b034221ac6d3814c928b251467b87cf0c46023c423843b087e006401d8cd506630cc43698523006a0c1408a8cff02720b3c15a88b51cf235dc49481550de606843a280ea99ab251467b808f0da61f3c423843f02921dcc68781150076005c21d852300ba193c4a2803519aa150c13c8dd704aa093c6e088a91b4e21bc6dc8be50891375e01a843d08f2218a66ac05d0c461d2c6d88929125e24c42a38e1d0b5e23ec6e08cd504aa03f404c4149822a0bfc0a447cf928a023c31387cf08f619444238453087e) (ReplayFast.packedGroup 6 0x4140e689c686ff33fc39c42dd8da60b5c08982b6856709540c8810883a317d41fb85f10b8e064c0e680e5034a00f416e831f020a21ac6e789d11162369c4498483137e0744159817706fe077c4e18157074a21f4369811505690ace4df83f707ea0e744dc833302f221f436982ff056507460d283f7071e0df44dc89c303a205e41d2840b022a21f2241c6eb0aca273a16ec193007a17d40d285f101ca0fdc1fa85c704f602f46e7889305ba0b3c241839b07420ccc12a8d6a890705dc67b815703bd0b762f885f503260fdc13d80bd10d6369c45883f505ba1aec084888b0c2a120c41b87c10fa22fcc3cd44838bea1d745f983070656228a16ec5f10bea064c1fb827b017a373c47288691a7e21ac2a388b1034a03940e683f50ac6179c2e3846b09aa1aac244855d106e1a843a1876b0eba126c241847f0c662fcc16e8abc8abb11ac05e886b1b4e06943e8855d08fe126c6f9830706551576575869f1559140e00b806300c23a54220448988d6193432b8eb508fe1974579448384f6188c02e88230c9e093c685865d0da21bba232c8571ad10ffe23584d4875f185439c4359909e1efc53b432182160a5c15286a684ef11143138ce51a02228a0e6c1b30327211c2ae8d6880af159c7668057039a16cc2018192839b3b4411f823b00ae159c0ac864904ee17340e68a370ef225ac16f427780ae159c0c98ecc84cf00b446b842a832714145f0851d0ae2064a0f0c19f034e389a0e6c5cd0d9a1abc534418992821c820b9c8fb1a85015e0f0818900ae19242b380471d9a116411d822d046a08fc0298267146e05cc71685bd1c5d05ce676846d051a141429b85bf0b6607340b98ce304ee097418e8b2086070b3c5f982e485fb15f42c18536851b12242ba848284cf159c0c4846d0056015c3a1844504ce1d4a10fc6af0d9a2d0c2e680670d5e1b345a541e18312159c2e78743088a00ac2368236831319242b3845900a6159c10f85cf1d9a10dc02381890b7e16cc0ad8cc514610626766856700a6087c02b86490ef610dc02384450b9e1d0c0ad87e311f223f42d7889b051a05dc67b81891cb226cc53280e5095a017c06a80d714b6067c0db83e1012e0784527835914710a36282860d0a6e007420087530136355423480031366299421684b90c4a19dc53442898ae215f423f421f8c92159c22c86490ace1dec02b818f0c1a00747668505043e1d0c222805303fe026c2df84690a6e1d4c00182678b9a08de2a588330855087e0c780570c92159c3bd8ecd0b66141422c860d003a14dc3a980531aaa026a0c9c5370ea506163698115030905ce20c8bb704050576122826705d6084a02bc5670bb2015a066c6231619015e3248567008e3b343a1872b0e621cb42b786370ebe015c2e780cd02e6186c105820902ba106409a805318f609120aec15d0df103362e780cd02ba213c16482e30c66340a066c4190199061617f890a82e715bc2b380570b9e18dc3a186491d9a1cac30f87310ef610dc22c80530a6a14cc416815d109e0b3468684650f1205cc0c983511199057631386d3022a0b5431e40cd8a7a04d202bc5671d9a1cc42b780470e561cb431b8057104a20bc181815d0da61d7c71786c50642061406682ff0c72300c11b8bdb075e0eac5ae87cf1cf906162818c98819b1e5c3c780cc82bb0bf40ae8a48819b0a243e38a6f18a2056c10f8135176e232c02980cd152a1fac0c2428992a625543f58751043e29440ad8135176e014c0668a85030b041c0c2421f843e0ffc0ad8289051a28fc4d9894f0509140e5368c01196a313c0ad82ff0b62087c3e5850311910c8616a8799179a0c8412c8b4e8607361442782c905c638bc362879904b209bc5a740578c6e3b3439687310e5619242b3877b086e011c3a183031b0a213c16682c9059e015a2a9c8a511ee152a02bc3331c5e1a9c35086230f3209e4326865504b23434126805702e635b4051835119de131414284ab007a35aa181c6370ade3b343968731008e159c3a184450da62ed42a98a6514d2292453788f306060bfc2d887cb1c5e254431186ad0c6a23625dac6370ade3b3439685670e8611140ad86d30a9623cc47a8e7911c62f4469582d5165e1bc46718bb497a31b4c3118bd10dda10645da46378c9218dc2b3456f9d9a159c2d984030add20ee41d8e0c9da720ec58f456f9d9a16cc2b385090bde3b342b7856688cb34341668d0b02e61e24232858e9da3192422c85669d9f0454624490985fe2422766c5670c92116402084409d97189c3cc8e35191d3b2635f86510ee6207a763c5c709f93b1647d89309b5700f40d3827b1b5605326b5c05d1ad6092a68cc6d31a313b0e1fb8bb89d8305ac2e181bc9d7f065402181b69d7b1b5c3874ebb9aa202d265ec885194a09ec65e4eb98a46110275bcb0315de12ec5724eb584f6366a0c8c64f04f601740c88d5c9d67192432388530d411f963b987e50a6d3ac602e83249d5f188c5e88ca718913ab604682009d5732b406a47d3861a1f4c3af89969cbb1af438e8cdd1cb9233e08a88ce8e9f1d3c61c4ea98ca21a82623ccf111a235b436b805b0c9e311c12882ef066628cc4278a76988f237c6234d2180b234826dbc847007a023c088802d02b236dc0a6888500b21362753c2ff1d4b0cec3e74ea3822613722d6c1090b593a860bb81fc9d3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225470e8877065604ac17d82d71246368a2aeccff024217cc01e848b0ab9157e0bc81de8abb0c7c4358059039a248c2b287388a1f03840d0815702f236746b9430d99fe0c32270ca2709a228aa186c1210aca0c32268c29508490c362f285db123e1ce442986e10276143c04784db09ce24ea09dc4e109e21a82090c56301960484357803d0b8e33fc2b7813b08de016407184d511ca23a46e780b7034e157c0e6c1151b9104fe3ab8cba827704843128cff0ade032c2e3846b1a1e126c22085b5001e005c2ca8565159e17fc48f813b086200b4289850b11421e443da81f115e6298409f8c8482771abc469865911ce245c26a80df013602740ca82550cd5048667f830d0bbe17a40e681a7024200f409d80df01c6063c01a85630ade159448f84830a060262241c25500ba042413d8337166d04ee2b1830d024207340d3803d019615bc0f385cb05be21ac45884d102760fe419e82b385fe07ee08a8d18827704840e681a7061a177c01e856f03ce0b7c32885cb10d622c432c85e90aca142c1c7891f0c96157415981f101ee07ec07d8ad7028204ec68c8abf1a1618bc17a42b3834e120c2b781e705be13442e5886b11620acc4e48141027634644e084411a5a0c4c020826900910ace0d384830b9621a469f81f3037a05bc2c5806113d6228404c833b0566017433b8bdc8abb15744d581f3135d15760f881fb145513460078440890707dc0fc81ed1389118e0298320861b048415a41cd8242073415ac0cb0b2a158c2ff85b5011d073667f85df0abe045476487730242194401e80cb0b8e158c047856f039a063c01a85650a26192c1d7873f123e189c17d8315061a017415a82bb164605743ee80f708ba118c04d42bb8da60b546df8793102d0ad6369862709b2210445988d118920ad415c848308120aea0e6c05901c63724236802b11d23a2426a827909a104860e681210bd215742afc773148a157c69e455d805a1dcc01e88570882382c31382d70da6143c3a186f316ae24ca287c7390dc2147a090c111007a048424588570882343c7058445005a189c217833191a2058602e8840824333fc01e81e7034e07342ef856302c20b7c3838627005a1944217843108d211b425e84bf0882343c685800f002e0104022862f0c5204843b1824504d2143a090c923034e1cf439c812105ea1a4c0de80fb139905860f381a705fe00b416f809502c2189c45985af194a10c425f85ca83cf069c37c833b03b2357430788691a7e1ac20e6c03d0196171c07281a102ae07341fd81e5112638741cf8d7305f60bfc29189230e7a15a42b78330839b055c0888651007a1dcc0e6848b10ae11046878d3d1c16111471f41cd9d62055c0d080e50196171c4358dcf1b4e151c44988e51ae60cac0f381df03ca148c17d817702f20fd46d181090c2a1b3c36b81cd1d161e340eec6270de9032e0c9803d0be217d42ba855d0196171c07286bd02ae06846ba8ccd04f209f424580bb00ba373c0ee88930a46077c220817702f205ec0078017008204242d84575832617c423585f50be233fc2ba8dcf0bb215bc01e8eb08bb315d46e7855d019617c42fa85c7088a00f40728a91008e234c47384d700ba370c13c8db48aeb23442f885750ab916c608580988aeb00b41d841dd83ba35ca2b7c48b087515760c98cff007a17c42fa80e50a5a122c06585dd0bce157413c827d0502017405c886b10d219644588d3f093611040d0800f00320104085856f08d6193c23f89c7049e06d412c825b115915be29685f10bce15bc23487110a5a011c06585dd0aca144c2858e5d0c96189c2188dad0ca61efc0cc81388adf032c2ee85f10bce021c2b2850b071e39744508ecf0ca515762e385e70bea17c42ee80cb0a5a039424586bd0a26142c2ae886b1b9e1964472838f006a126c2208d7508fe005c020846b09aa1aac35186550332228421e829d0215157601e848b1d6114b62b1808e891304547144483876210c4206c46d02110f0e0bd8828876318942358430839b1a0c34486ab08d21352065c0cb0be217d40e8819301ca069401e8307039a32f419541d190ae25f20e6c0cb0a2507166bc88bf0785032e2b188470bea06940e6803d1aba171c2fa85f1019607340e880e5007a07141d8803510d622c448485f50be203942e381a51b9e224c0f181770bba213c09c856519fe0b6c0d98441008201142418307063a10340e48abe89071f441d7885310fd0ec60d2817d1222078c6528896838b00f40e881c5122221ac32c838e875700f46f2438f8c4e00ac29641c5834a071413d8ca51186228c19d82ff077d074607281d08663069407281e51126373c0e241d1834a055c01e81e50d32224a0e6c0cb0ac617c42fa848b108e023c07281a5039a10fc0208157135628ac0e4c2a10215032e2b185f10bea0fdc065848b108e37cc07281a5039a343c21f8041008a055c18389ab145225e408540cb8bea0fdc2b185f103a2337431180cb08d600b421888d11b9e211c0e2c0e5034a172a0c6c061031a10f4011803b0565032e0e485f507ee074466e881b0f3a158c2ee85f10bce0cc448683f719ee00d423580cb038a211c281843d007a0aca065c3f7151e0ec41d58a751506032c1c1843c839317d41fb81d119ba206c2b185f108de0a341c781c90762298a1c7c5f108de17d4074828d108e) (ReplayFast.packedGroup 6 0x1e6e222802b19e234146604797808217c23c7c44709251e2635d8bf88ef70b54525475f84f2193c6cd4751888a11a44924359924634bc18983588e83023c32386a08e7b111422387318926023a395c87108b10d3632a87db1b750aa61a6858d05511c66047844504b2193c42a8c468e0f069c64f85a08c7733c431d8d988dd715fc29b85850b0e0d42370c7470da2154476280cc8d670ccc738833e8d5b213c36e82e514ed1a664718d79059e0c0c5f986230e8e1b4443e87990ddd19de3278259191e1304331466d976e10643d2839a8cd714941838e608cc31f04390463d8d7a35d231cc4c30a9918de00b8eb88c6b1e4c3768bf50da22912306c05f050a128c06b442b88d211ec2238003085517fe01684d88beb00ec088802d1d1d17ce6a68cc28be3215c22045e99a9a035a2f3c04d00a6035a2f2c1131cc5177e34286870f7218b22eec111001915960ab8a268ac713ac423452d94aa27ec0e78a8889e313c4423450f87120dec53b4193859e0b6416b8e3682832fa40a08c828197032c0c9450b888a211a273c05b0052044426e442785aa0cec59784271a3912462858d9288e7248c39c8da30ec20bd21b4c2d51a39071618087c3038a396a186c4730922195c4ac42b5805a066a106c4f309ce023a065c30d0196143a090c115060a0552065c30d06d200d409080cb041a1b542b1808f0b6a0ad467f85130e8a189c220801902720b3c207c74117e50836186852d06d20c3406585b5041a0ad62cd85ff031d083624d8047061a213c1b48035041a037c07285e90272159467f82db0882005c02080450092026c23f864b04d10836023848b061a213c1b48035024200f406582b509aa0cf409c856519fe144c494892f0882189c3c98dcf1232005c020804500ba02dc05c81a704f2103c357820c881f0b6c32587bf04d21afc07d840f054d0ad618682b489ab00d419e85130f261b443a2838f8c4e1bb21b4c30d024200f406585c700b200ac1c785dd11a2236c46985af1b9e2194473892f0a1e038c236807500ee0954296848b063e02dc26a81a70d5e2cb4660879306d21b443a286270ddd1776186837f0a1d1766167894710f9157e015842d19e2189c660438f805601641868121007a045436a8305039a233c26c885f10d6236c45982b9071e11b4287c493069e023a1c7c059061a00f41c780e11b66091c03b438f8be60dfe1c78512861b048401e85c702220c34367837f00b200a42af850f0be6038c23685d9060a3a8c6eb88810bb716c40a845d986fe171c2af850f0be611b40148059061a044401e86dd0c4e37322afc37f00520164088803d0b8e17642af8841112517661bf802900b20c343678121019617cc23685d91c321b743a286270de639fc21845d986fe17cc23680e30242148c0148059061a1b3c30c8111007a032c2d885650bb21d1438c86dd039a3a8c74e800d10be220445a807500ee240c0bb82550812218a2ecc5f30bd21104020846d01c626dc52f8cd701861c4435245b18052049c6be439f82fe0b4c483437f861a0444090803d01960dfc1cf83b1805a0ec21cfc02d0d9e185430c8111125e0e7c36e87450c4e1bb43c6879300ba0424420868907ff2344426439f916622140888e63060a19b45f982b9012a0cac2048195059e0ccc3d7839a86ff00b418686cf0222048401e80cb0c4a0dfc1cf86dd060a0ffc19585f30d5e11ac1d888b30cda2fcc02e864f081206541678849122e344a1ffc02d022222141d8c05d09b10e7e312802d061a1b3c09080cb0e8a1e443768929125e38742d783b10be60d3c2b485231ae50dfe18686cf024200f406585c70f860c1c1ff839f0d5e177c2d887450f220dfc40845b1860e069c3e186d90dba0e8c0c3833b159a2f5c2bac16f037915a6249843a8abf06840ab80e10abd0c36088812101960c343e183070ac615a44588cff0ade398c3e44569834e00f44358d5d19fe15ba270c27b078d0e7e0d380e502ae0fec6ed839e87ff048418380cb0f8600f42f9839f04f639a21bfc98712b50c360888121007a032c2b18cff088210ec00c801b092600b402e884111a224a41d886510c3e188431686d10e8a1bcc35982cf05b2391a106c64f0cc2198c234825504b2065421e419b8c4e10ba006c02d001904ae35783fe824304ac3ab86d702421dcc1bf41218256144c09085f30366032c1fd812b0dae1d5c0d085c702ae09ec0cd830d110a38746d38e5511262304651817b041a0f1c3e0899717921382106c2e10dae0bec10682c7118e2532186cd730656148c17d873c8337068417f833b1baa0caa095c1210be606842f2803d0196171c09587c10ee61f6c1fd81b3033603842b485750b620c3409b827b18f239dc6b1413785f604da2d8c05907f606843c6879108a61944340861504f631e44358ca5039a230c4278e828aeb00a40ab81791c9a07922b4c46909b613ac13d8e99011d066e09085f302561dcc0d987db034217942ed80cb0aba0c340cd84db09d611ec04787b502ae28d2186c3fb0842341a0cdc7730fb609ec2ae81b307f606840cd87b515be2adc268829504560a1a0cdc27b007a066c0848111005a0174736419b83361f32095c12b061915763c687910f26114c23d87c4825704842f985c719fe1574095808f0ad2077e429813a825703840d081110052055c0bc81df1126)) (q (ReplayFast.packedGroup 6 0x1d143e587eb074617142db820490232c144078b068fd7197c2bb85850f0e1dfc1ce851f176d1f2e07083fb13ed051632886bf028a0d6a3e4c5c507450d6e24986a4828b194413086bf0cbe09ec02e823d0472038c352848b0f3a1a8c2e087db0f920d6c39787290a121de4065803d1a4221ac3e58b9d16ba05146e447cb8ca21afc2e984150f96203c40389851752187c33c846d171d1f2e5bd84c7008e2dca3e4c74b01961f1c15084150ba6277a3e3c7c716f220245bd47c7901a202c5cf435b93c22e9c1508b7d101e20145d08bad06b6032a3cec23d04721f0c3b8874513c22e9c5d782a10b822df41d188050efe2eb23bac101082a0a9a39dc5010d491bee4a180ca8cbf18b43ba4501808e14022eacad515ee203c57c41d58baa0a5c14a829903aa27ea2eacba513ca0a941508bab101e2e022d5c23d04721de43a58a21052e2eba1c2c687070a027a2c9c0cb0b5a355423d45838b8a170c353457d88f61516280804709f9034e19b84f309ca01840b781690092034c13d89df0972132c5ca8047170913ce4f684b90996306c0238c1489cb19441a887830f0e1c3434144679d5e144a230c03d1a890fc632a86a2843b0c642e185c50d5101e603c80450439091e00b800f013a07a421e4227834e09ec55741ab9d5a08120c8cded0241040e2fc80ca80f3118417d821b08820644187831508ce22144308e5514fe22046bc8bf3059e045436a82b9066606ac113822d045211bc071810704b609c403c89d702ee040c24241ab83220c3c18a82fb0436110423388851caa29fc02e8115007a06ac2ff8cf683570bec10d84410a46064418783150c9e119c4428919110235e46d289411caa29fc27981150daa0ae41998bf3059e329402e8461007a08bc1168229035603940858325016a122c1238dc307e21b3435380a513990fc638e839b0f1a3a5c3d241ab822a1b5415c833317e60b3c2048489073609543c684e507e206c40d58b5b0f561e743d2858f012a046c2eb44e58f82139435e44f3822a1b5415c833317e60b3c0cf81a1081206541f8848907361f0435e82550f1a139639386af0c0a198a233c1150a4600f40aa819f0342119c72a886114fe102427281951d260802272c22d045211bc071810704b63a8403c44678daa08b411488b3127a0ae4199833908120fc43e086bd0e421d240658201040a041c0ca43558a460d520c8c21b0882148c0c88355875620ac4424191834e086c2208523007a0bec1aa81bb091635740c8886b0222371a0c8c1a7007a064412c825b11450d56117822d06a9118601e821b05f608bc114857d0b16195c27284410be2126c29186a503761aa436684450d7a11ac0d381bd030e104c233846109df09ec55644678cae119c146882088270444548841302a9139610d848f8cae160c2be8441093614dc39b86a8891b0cec5e9445b8a6635a2119c23304dd10b62358c8687cb069c0a643dd888e2a421bac46b0c4a0dd2156c195040d09ce0ad8a68818306b4534815906c60bfc0608bfc8443229432c8cf0841b18945488003085907c63118799196d074e2ac8d6883971e3472187a48207168c4d440cf80562f62064c7371ad102c612d8b42815f088406540718c5a0b8446e406f80521bea004c20d189e002407981cb0012139462284ef187a116c1068c4f0b56031c62a80b1091e238449386a7195a03cc2e280c908e2033a004c0c709de01c414e8053041a313c0048103011a2a1c0e98a528013031c2778071053a03f40048a8700de2eda038cc3d18aa2ce432f868680df09cc136862f0ca21a02004c0fd09ca31142778c3d00e201bc59c8b7f01662b7c00480af178101be04784ef187a03f40388b39020208340638a790c92014c0048bc1041e0cb4136824506fa21f4140833b1825002661e80fd00e22ce4037817700b2040406f84f30e760022063cd8d09ea023a058c20d189e03cc06381ca815f083c6228b7f015a02bc05889f9053a03f40f882710ca107c662289f903e2313c2d5859314a603f412a82ad1862023c2a2812300521754420890110b6214403b845b09190ab627a86a480132b7c199825500120ab41f283e116fe02c4424886b114a02dc128848b0c9e388a058c0b109263112156c25504f62dfc12582871a7e089c45f8271078a114c24987c11d51002656f833304aa0024156827b166a02d2156c10f059e0f745ef82ad067e0b2413986190c2a114c340473b841a365a279c2cf02ee304c1ae839a8193032406388470e761744627860109e51cee42380cb189e174c27784f5187a1cec66541cf83b6073c6278a870196166c2fe472d9bc602d20e5cadf0396294a2fdc217050d14262de83a30e590f661ec89f313ea200c4fc43d987b2203c4038a1c87b3284c4028a1683ab28644078a1e838717ec06541678aee15e41a94133940e27f428084c71411049626384b513fa011c502404d809a014c0ad8eb9024a04cc28485b90b66288c4d881c3145d04ce0928445009a3ae42e7815b0a9a23cc70e805700a600cc0b38a2514ce039407481d50386141402f809b14a228c40a78d0d05f60c1417f853f0dae0f644cb412582b6013402980330b9e04cc3e3816712d6039407481248f8f3ae40ad8e590f8e16cc07289b08f8f3ae40ad8e590b6a16e42d98cc301d226c22ebc0350bad1f1604c84ef0879) (ReplayFast.packedGroup 6 0x1abc2e981d5173d01ae13d84a280d301b414e829f053608e4034812300d6097c13d8795066e08a424c86af13ea315406982318efe25ba114c08509fa1d4427f412380d208e4149829b053e0a74036823d04622dec5bc897f0f8e1abc4018b7d16fe1dfc091822909fa168c3da87008453125c28383a30e51048e31986fe80d701a411c829b053e0a74036827b00d60f6409184990d5e312c264822882470a74149806d00d208e414d829f010a13f40b4859d024505a632b86a482470a7c034829d00da0a6c11c8085090e13f2035c29d052609ec036806904720a6c14f806b0d4a195c04284fd0b46121a042c6af13ea310425b8c4a80d7126424e846f0d5e021461c406984720a4c14d829f00da01a4035825f0f2a029c5bf8c5504f61abc24c40a78efe38ca035c29305360a7c14e806d046209d4251827b16f6277435784db072901a6036864f04720a4c14d829f053a09543e0816900ba3ad413d88a51a7e2dec5bb89dd117e1abc05580a7078a2aa419b825f01c207b453e8a3d00d601a45ba884909d6048c047416985260a740b4805f0bd105a611c829305360a7c036850908de1abc0b48c388a1301b432785630a110e565ba865b00d62dfc1ca8a7c8a13211c222823905260a6c14f825500da35a4352862508e233c432a8c390cb2142448b8c3b0ffe19a2247c84f10fa29da11cc25500da0fe412f864f00b608e413d83a7075b09444528659108e111467843918b8a170406c437d87f20fec3bf839507461714101423987f20fec14d829d04721dfc1ca837d0a3e0e8a1bec3f904720e0c2be880b101e0a4c1be8ba116d21cbc1d28b5c86fb1f841fc823907220e0c3bf857d101601b414980cb0b321ed436b837d067629dc1638019091e009a1bec70116d908e62be880b100a203c1fc83fb052608f411c8ba3175a032c3bc87770fb61cbc5af83ad074a2adc5b781ed02de0d4c1be8a41038d15f603683f90c9e095412f805b049e35b448987f68af7096c0ca43a987f62c9c5a983a9100e2a7c0f68b4a8a3f17142db82028a031dfc1ce44e580be01f2262c3fb07f20652250cb6916d6276c40181d716de0e3453d42ad88f60e12130c23d04721d2c3bc8c4c83ab032c30185710c0105a606581450ed21284353406d80da09fc35f865109461a92069c0d3187212b42518c4081a7132c26284b9015f30ac0238c3480db1afc328806d07f20cdc05780d3052e0a54149816903aa070c60684c51821075619b83f9047a08ec13081d50196051422c84470afe302a130c4b7099a13246208229808e30ba0eacc4b099612e46168047187d05a619b83f90ca220444f585ab0afe070c0a2cd550195034e057806d07f209ec11e823b047208a40698269053a0a6c07189dc81a702bc036827b0d7e0514069825701c6274a069c33704f605a45b589db099a131425c80d316ca1bec5b34169855213942bc858700c205a404c80350a3e33020a2c0af00da0cdc1fc827b0d7e0a845898b6304ae15fc2728579028902be03683f904f602bc15080ff052e0a7412b8b12815f01b419b83f904f6017405782950526075423d82570126092c0d387c11a7e22fc1e241d58ca21afc19b83f90d0e1a140e18b2504ae027c2d385df0efe124c2a041c38d0e1e0c1a885790bbd02be036833707f209ec02e86bf0ca208f411d8239045202bc15389dd16c6095413482a9049635b445c81c316ea01ac1b9878d0f260a2a0e1c6bf16f608f411c867f0cfa2dfc6ac88030ffe2de45be8777019502be036833704f61afc3288421053602bc12b89d3162213942c6857902de05a42ef8a9b01562c5c26d81fe815f194423d809f03f21cea036c6bf04c201b40ea80af08f603fc0e18686815f0754036865104c21afc13d86a5015e1a1c34287b30e1a17040a281c3854e0e3404f414581f60a842e983fb038502be32886bf04f6098432f81d50d4a0514036847d015e037c07d82a10f3a174c1fd8b810fc2070e0e18b78815f0a9c20a81a50ba603944de89df0b0602ba0eac14500da194413086bf0cbe09ec14b82ad019614040ea80e50b5a164c2cb857a8a03197c23d809f0a3a33da156c2970d7e15f414a82970ca2098435f865f055a07520a2c06d0ca21afc3e086a318f60a5c14a81450b561404156c0e50559140623d8500828b032c2da85930c02124a036c65104c21afc32f827b028a0a5c14a806d01c607543e08c7b0b56032c2da85f91aaa1ecc34345ab8b561fe43fd89f28b57284c3fe89f483ab0a5414b86bf0ca208f411c88110b560f640ea869f102e284c5078965101a12a450d8a090ee21ca43914817847a08e4405880f12c6285450687710e5212ac30f8679140d16ae14b823d0472032c3a587790b56286c34f8769142212ac505481193f627d434f89f1096a12ac4f989ef0f971da4065406d892601b2391c6790c3d0816391820518a61fe462642058fea1fcc625406d8ca21afc350865104c21afc32f8145052e08f411c806d0ef2032c2b384fe80db051432882610d7e197c14b806d0e96032c1a784fe80db08143f086510d7e09840a282950cbe01b40cf81bd02de05941cb839d059e1e343e587eb869e343a3e5c627005636dc37b8e7f19b501b614b8295034e273c56e8aa1102201b40658af109d636da102c145052a0a5c32882610d7e197c11e82390ee2))) (q (q (ReplayFast.packedGroup 6 0xa54149806907f20964049406980da189403586c700421a9c149829500d201b4078809304b602c41d4802d11a2236c2d78d6d125e168441183330202029c0ca839701c203d2080c05d021e384a053c02100d201b403586c70d4e0a5407880b1075223446b680a709d6058c07a85d104c103d61a780a6816301ac036823d0d8e00843538295052603c4049825b014e13ac058813519ee100401a852d0272081437e856681e301ac05384eb0d8e0084353829501620fec09a80210d8e01ac05384eb0e0601b4353864f05260a54058806901e222942d08eb50666096c1d484c50b5e10041ce8397125e058c3c682cf0ded03c632c83a8814f008436386a700d602c404784ff00d6165c065806d0c9e0a4c14a8469004201a4312802d0862234432c85af1ada245c49785a110463ad4654833304b603841cb84c5014e0652070c2cf1ac20b82053c0a7019502c6363829709be1a9a035c02100d201b403582a1053a03fc08083fb04b609d2035c49300d502b612f809e80d7008403486c700da1a9c09184fb052a0a4c065806b013e13142cd809304b2065467b80a7834a17f40af85b9145501ae010806900da193c222825b04423ad2034c6c704fe1264353402181c2165405680a7004201ac034806d01e21abc23780b1054a096c59f89d7096e2d02078c12304f603d2070c0ad014e008413c806b00d201b413d825b01c203c406c839102d211bc59f89d7096e040c5a041698d8e048c0f982a682471b1c27e40e180da029c12d802104f602b4035806907f608e407085d30d8e03d427e40e196822ccc23782a1054613f2056c0a7004209e4035806900da02b41fd80e10ba607542ce848502d20a8c12d8b3281c3008413c806b0d8e05a42ce806d090e029a056c0a7004209e4034806d01c202b42bb85890f0e1dfc242812304b61e5419b8b2881c3008413d80f0815b0384053802104f201a403680ad054e0a3436340ad814e008413c806b00d201b420a879504ba2d1c4ec80ad01b206a419b835116510386053802104f201a403685a30f760a3409140a7804209e4035806900da09ec02f80ed01b2035c1c8800f0092027426281650b4a06dc0ca81db03d61e541618b38804301ac034806d01c200840b880a7046203ec02483950d5e1f2c0fc8259082a0afc15382030d1a17141d1823b073a0e840b7845f06a61e44170445f9732278c25b8ba28477168c3da86d7047625844ee89df0c3e203437f89e0847708f411d8421172a12cc5c284590be110862e685f0872b11e4091879504b20e52118c06d00d201ac070802102e2029c21081230f2a09741188b1c884301b4034806b01c200840b880a70d5e1f2c12d81f9962e2c6c58c82a5096e274a053c421014e1abc23781f8814f1b1c08084fd0246029c3ca825d1639108607d809e83f32c545c7825b054a027a0b8c02101c201a4036864f03b605c423485a503f21e541cacb1d05871dfc3dd41f982ee06545db805b00521a2a0edc2590af505c601080e100d601a458b8b1502e22c4c15082a303f2274c25684fc82e301b41fc84c508de048e363877480430384036827f0c9e017409183f9004205dc2628bb704b600a412788a91bfe0e52010c1db0042048c1fc827f00ba01b4327869b05320a5414b806b00d2100412d824f114a22a46b68d3f0cb221bc48988bf057e05c41618333034e11846c5887b060e33cc27d42c387f20e741cb82c30c461c2a161c78d0c9e017412d824f1ada244c2388668857f1e1c280417188d20084327842102e20d4c16182bf0c3e0e843108d08884311a41ce83970f1a168c33487b50c42117a0edc12307f201b4327827f052a0a5c03481db0b42058c75a833304b6131404f839d0efe37da0edc12307f20a5414b80e100d601a403688a50cb2076c12d84c5013e07f42e28421011e04d40a284ea884301b414b80690752027a1eccd1507450ea62348e9e83b7048c13f8295052e03840ed88a91bfe0fe402e806d03fa05dc2628bb700520e56238807a83b7048c1fc8299052a038403485c503b60e8c3c3877f073a07b41d4880f100a2d3a0edc5c5033e34fc45f812307f209fc036869b05320a5403580690fb6076c19d82ff1b15076e0de857902de05941ce83970f6a0b82091c27f00ba01b43278295052e01a43e081231562275412780ab1a7e2a7445f85c5037a0f141e3816b06760c1c4918e8282470a6414a829701c201ac034806d04b2096c0ca809f0092048c10384eb087d048e3e5808481c301ac034806d07f6048c14b8295053209fc070827504b2076c0ea808483b706941fd8069045208e40d98ad9138a076c5154275834a06cc54e40e184b603844ea412387f601a4036827516260a6c36382a704b6048a14dc5d303aa2de213ac06b00d201b41508275053615c42bc825b13a603840db80d8853709d403682a301a60a84035823909fa05a4243427580da0a8c0698421054201ac0348229047213fc1a7806d0546034c150806b00d2108411482390ba22c645cf865d0d4a2e8c30c837b071a1284200833b0a1d08e670d80ca845311e40ce809e80d701a403686930d3e01ac11482a7047210540698492847301ac34f806900da1e5412c8337163a2c443bf87bb0af20d42114c06b0d3e1a4c034806d0246096c150806d1636120435783fb0201048e07f80fb01a7) (ReplayFast.packedGroup 6 0x2ec03486af004e04242d68687013e0fec072838d13e502f604280bb00d21abc01384f3017a04241c240bd80ba09ec328848b004e070c1548255049622a46b6886f117202f4067828b1a3a0b64167884f0bad033e154878306a215e43dc8cc0810b01a402380cf097a034c639869f0109034e01087fb0fe61fb46168c6f18e20cbc212841f03de0dec57183b91829033e05d80690d5e19442458027093e00f40d38aed090606f40d981e90d0a05b4044843c8177009c01080e308da281c083822d047e014c62e84470f2e0c1c18e8be68117008420f838a80d300844a5869f195e0a1c10b80bb17f9009e01386fb00d2022c067869f1295033e0458069004e1bec657894b0116009c37d806901762ff401085fa81770eec1da8b031842170c2ba408b80d2009c37d802101161f0c05d869f050e085c1838c028177022c3578021004e1bec03480ab04f61f0c5d285c107461e143bf8507174618b431488050ffe2de45d0832f0ee102ae105827b050e260a048c20b050d022e357865100d2009c37d845d0916008424f8047034e00f40f382df0116024426585cb10d622c415980a38ca2342c31784470f2e215c2394091834e31cc57183df0aea31c460a86790676342a045c48b008e127c34f808b088e0212045c1a70be20214265827b156615d40de8b690b0e0cec2bc80a2810b09ec5c24069804e122c01e80690b82011c0d381e701161abc40184c701220e8c16f827b010902460d3858d0efe06f4573408b8b9a009c245845d00d21704023869f01220e8c2f8808b0aea06f42bc858704f62e1c5b584c90676028e19b85f51b21022e0d3869f011502460d385c10d3e16340de808b84f62ad2034c27b004e01a402384c7101e13343fc85d3140630cc0f781a715d10216263880f099a1fe405580bb066621ac65286591186033c1e340698b9a01a41f88bab0f861fbc3fa8ba9174e1a8c2d185a90ead01a62e680270df6008434e80690f8602142e180470f2e17c442b85751d820114045809105fe1232048c3170ec615aa045c9231a1611cc1088a76810b01a43fa87ef0ffa1f0c2e68021034e2b6c5848b070ec6107c1bd8ad1076a17ec5644069804e174c010849f008e31dc0d384c91616287c2ba81ef184a315c1d285fb1809009e034808501221abc32880a30fb609ec35280270116034c60d80ed0e5e03a45f783b315ed03b64cf8cf91886325c3ff8c990b461ee433c83890c3e342c5e3873305562fba074c99f0ca233e460d87290e5e187c5f7867d0cf20e9464c8c3f0f260cbc26881ef141a21ec19d82cc81a71abc3e085cd099a203c26381a7017621ac652865911860f1c067894d0dae1d5c5238e82819f0bec17f82b51a5d022e051808500d21f0404886af0ca21f8413d86a5004e022a055c4cd101e378c05d408b8666069c01e81e70aea33e457b80ad1006342c33c8afa804f1f843ed86af0ca21f0401084b5097212c40d380ab066615d44b889cb15c633e4029810708ea11f40458083015a009c0338022815b0bfc08a86d3037d02ae0d387e1004202ac4e589ed0676248c18c8313050d02ae3f0802100ce110401785f10e6e02ac3a582df19820bfc4c640ab834e19440108c2318de2c1402981bd036607bc0b58c4d06760fe468586291761028e0488069010a069c18380a3015617142de85d515860c9c18e821b088102ae0d383a30b1a1dfc0de8afb10062bda051c307034e1abc32884b50d4a02ac1d1858d037a028a055c307034e1714051c981158d02460428091192a1734034802104f6069c5cb80ab15f10246034808504f602442e68b9f0d36069c58185c5037a16342bc858b02de05ac1d1847f1842268c67c833b0e96248c166872f19550246034802101461a9404880ab8b8a06f42c680aa812302b4042806901461a940d38021160625cc25784b715ca2734228844f020e02440678b090cf2187c069830713022b22069c9230e660bfc56440cf8f1a201c400868315b62c1c317832f005e011412240ad834e021414480ad160606f42bc858b08fd02b614480690146069c05685770af2168c1d181bd16121e444008757160d02b614486a500d2008423f858901570e8c053c0670be1028e0d3827b0cae1a6c3288ab50b8a06f42bc847e80d30084353809300d2148c3508619050e085c0dd8057132e1f0c1838c0481271abc7544085828a1f2c036c5b300d30084353844100cf0114143402f888210fc2918056804300bc01083fb01f6024c12f84c5009202b403483f5040e05142d98440804300bc049825f00ce09ec034802100da02141518299054a0a6c5c089dd032a1f0c056804901462ddc25b844116f216cc0a240a38df610845bc40858d5e028c5bd829713ea03940ca80ad010a1bec10340858d5e27d46208085015605142dc8ada81470a5406984148127019c02e827b00da193c03486af0f2a096431280a280cf00bc02f80ed04fe128c2f4402f80da024c12d827f00d211bc35780210c9e029c07480cf1ada244c49a8667082a00bc14f84a30d4d00be237802f100e1fc45a88b4500ce032a067c05b0c9e1294128824f082a0e9c1db802f053e315a058c6250fee245c32c850b19c9029e02d806d04b601a423786af00563812049c06d00d211bc071864f04f6096c067406b8c9e09ec729406989261b1c010806d0d4e)) (q (ReplayFast.packedGroup 6 0x872042c02700ce012c2358651008e1aa422280cb007a069c236807f036617140de857500d205940b68093087a026c3398109090607bc6ac83f9067212a4607407f84f6069c11384a9156501a62e283d880cf012c235808500ce122c01e81e7004e012c235808500ce1a5c349849f0f86069c034846d00c209ec0de8ab880d30214013804b08d601a43e1806701461104328861f007a069c3678523091601fc23681d91041028e34b86930916003c00b803b008211b40d3848304f6027421e8ab9197e07a2042c069009611ac051843b1c22356429180848147122c01e81a7004e012c235846d0906028c25d844701961e5c2f8800f002e027421e8cbf03ea07a42628ad8814700f424581a7004e012c235846d0906024c05785f1002e028c04e843d0ba607d40f484c515a502be01e848b034e009c025846b0906079c03485cd014611042dd80af15c63b0416881bc815f17e432885990d11028e00b8041013a10f465f81f703d22b8a049c00f006a17c408885cd1d720564036c54d1b960532034c04b08da0224034804b08d618b4036808f0a3a343a036c069034e185c0108027009611ac236827b0c5a19bc245849f0d261a5c03180a315562e2476081bd0f260632034c027009611ac13d87c300ce1a4c34b8b8b0976111c0658ba480cf10fc21d808f0076148c0d3807e8097009c010804b00ce1b3411782410c8e10fc21d808f0076148c0d380690196215c183831d08262f8c2578be680d3111c0ac8a5680cf0084025806d087e10ec047803b0a46069c03f8e1100d2019c3e080a3010b0bfc3698ea480ff04443e1830702aa22046d28d79128217943908745198101b6013804b0ca21114033806d010a1be41e7861f0e8a1b9403f87c3192631fc34a83a3172217140598af0810b01b422280670f8619441808085034e061c5f689891582187c2e286d9074502163a2808480db1114033862d0e8a01b4042c30100fe061c5f5407f8ede159a036c62d0e8a009c30a87c300961ae4036802f0ee20064194832d059101b6649869504f62e42033c021004e012c35c80690f82019c30a862f0c5a01b403f852310ae17343a5883a80ff110c6d1804105e901b617f81151a3222cc2d78e0c80cf0084025865100d21f043548d5900ce024430f406785fe012c36b80670be21104017874b0e6a2faa033c0210096194403487c100ce1aa2034c1a70042009c025865100d21aa44ce8279006201b403f8d5880db0084013804b0ca201a40d38af50d521ae430a862f00da16e42df8c8b08860ebc2e6804500821d8c122406d834e2bd42ba8c19050e0cec10b831880d3069c35c80210d2a1f8403686150c5e18b403487370886010413d82f500ff0cec0564069834e01a417f831909dd01b63288d5905fe01b4742861f0e6e2622036c73300d309ec5ac404b8096009c34980690f861d1464986450ee20ca41838bec80d3009c34b868f0d26012c023848b004201a403c86cd048218fc3228d0b05fe0c5c5f5873f0e96215a034c063014609ec5c140638da60762025c48b004e0084349868f0d2e012c3e18031007a079a025c27b172500c636b82df0c3e18fc3664027804e012c01885d30b9a01a403686c300c601fc25d84c918fa282424f81a715de07bc0de874f187216343ab87fd0746324203fc06d004e018c0348c5f08d619440ba828b019e0cdc60b4063804e01a4031804b006201b462f84c9141217342e981a715de07bc3a78c3914ba156c3fe844102823244022872f06520c72031c06d00d2012c01880270976130c4ff85d300c60fe461781ef00fd018e0258031097601b403485d3004e0214031846d0329021663a8791081a1a1a031c06d00d2012c01880270d8612ec63485cd0042167c235846d0ca21e8413d8109170e1a1434f8615011231dc21e87c300c601842958287042e368a03fc1a71d6d01b6023806d00d2012c01885cd0ba6009c2358c7d096e28240d38aef03de159c3a7406d80d2012c01885d3004e008403f804718fa09ec25b8b8f1412069c57781ef00da1d3a03fc047009600c425484c300d2283c0108053020e01a402580310b9a174c013807f0212069c57c81ef048e310c2b0844080ff01a402580310ba60fe462081ef034e2be2034c027009600c4260880f098e12d40578027009600c426084c7099a174c09281ef00d2069c5704069804e012c01884c11012131c25a86af00d2194401080470d4a01b6033802e80d331840238c7e8097032c20185b70b6a01b2018c027004201a413d803107f2012c03f841f04560a1c5ca84ab171901fe61f84ab186d012e1fc827b00422e7c62582870456107a018c021004e01a405d803102121abc21640318042009c03480bb0096005c0188c870d5e024c343890f0efe110401787b30b7a01fc644403188d6012c00b8027004201a405d8031013e09ec343890f0f661e8404284ab097a19445ca8c67050e014c443821708b22fbc18385f0810b005c3288441005e1a842de8cab00ff1d2c281404b806200840138069017610f40078035009611ac34387b3087e2f84549404b8042009c03480bb04f6321c5c686af01261a6c04486848063008401380690176065407280850216023403f80310096027205dc0e3010a041c025c04b00a610fa042ca13141a12ac503406980d20cdc05e4069810a) (q (ReplayFast.packedGroup 6 0x12c199833b066e0424033848f011600f41838e651ac5022e23d80fd0b59019e01386190c2a114c342404b80620c1c013806300621f0c13d83c11186395423d804b0c1e1ac2031c02707f603f4033404b80ba009c22986511182230c4828e550d62092c3058255028e18b43424031804e00c413d806301be03f41fd81a5007a024402581b305fe2aa455f82170115012e37c8091006200f4013806301fa06941fd80df04f611ec010805d016a21ac04982870ca2114c10b81b3157e2b6c16f8d590aba2b7c33d804b1a5e027601681111091012e0d2805d016a373c44983fb0666070c39683810ff2012c0f24093834a06cc5544091806200f4013806301fa06941fd80df04f60084212822b050e022c69681b30ac9022e013802100ba0a1c19d872d0f82194422986a280c700c413d81a700c5021606585c70aba1d2c4094063804e114c3288067006211ec01084930d421a9427d84fd0f8202441a785c700c60b7c3a586b50aba255c4094063878e0bfc4918063003a3a0a033c02708f60fec1fc85ac80c70f1419d8337124604247418013013900c6013847b08a612640778ea90b2a08e445385571ad1005608486510132197c00a8030807f34b46c2833d062600cc01c8d590c520912013c03f004e01466b48559108d012e0ab8858807f009c01085cd108e019c3578a43007e0754139403f804e019c01f86af016100fe0138bb900be019c35780630916211c025803f0c8e014406a8049031e06540ac8259147501460138847007e191c5dc805f00ce1abc2e681af0146026404f8035028a1e0201fc027007e0142025c027007e019c423804b0fae1162025c027177200fc031848b00ce021435788470b9a065402882410c86191c0458093014e229c02581fc814f211c3238159136a07f425681af028a2972049cbb903e617ca045c781195604d43a58749070e022c75e405188b2211a01fc021004e018c24580670d5e211c2e68235048600fc02880530d9a024c02f8b550bce06bc051809b028a030410340a383da13140f58c4a8127096c138846f043d0216042884680cf009c4238067010b015c03fc5231ad1019e2e6807f010a019c0498525194216f4735853680cf0214033807f0d2a009c031848b108e191c22285cd08b235342f38eb900be3b4c00f408580ce01fc34a802700c6122c42386470e961d2400f85e708b101fe013884700ce191c328807f0e961d2431682df0dae342c1058827132d01fe031807f004e211c0338647088a17346b48523010a269416f853d142a12b441d4085804e010c201407f8b9a009c3e18cb31ad216cc2fc85730a6d019e328806309161a8403385b70805019e033865100c617340138cab09722854051807f0b7a35a203fc5cd134a01fc04283a28147211c02989a50e56248c17f8724810b15dc2c285890efe1e1c3c28cb118461e4c19d851b1b2501fe328862d05be0e8c3c2861e80cf19442e6874b0e9218b416f87e11a160cec033880b0ffe100c4c88995134e0aa41bd40678b9a268c4c981670bf1018e031808500ce009c6a684a3005e01fa031c02700c50216013874900c7010c20180270946009c04285cd0042211c4cf844500c5019e04280270b9a00843e184a3108e010c2228403133e018e031806705bd02160138d4d0b9a1d2c04287c3094600bc02180a6810b1d2c0138d4d0b9a02140218eb90146011c02b80a78806325a051c027108d02163a580270ede128c03fc5cd192e024c64e4069933e011c4cc40678d5e1b3463680471929018e36b85cd008e191c4cf8c9510e21abc328404b835e0512013c0270042012c0628067007a01a424581e700fe1b346ac806305bd01fe013806900961a4c0338021018a08bc12086450d1e342c17f831700fe215c39f407f80ce00f4034848b03ce012c37d8027004217345ff874b0d1e00c2034c0690042009c033807f0c321b3c49186a902920a1c35c82190376028c2f8407f8042009c02580c500fe10ec74286470d9a194203fc05d04f6008401380670096031429188570a6a17340a280ab0c3e194434886cd172a191c0478b85022205642598daa80d300840138067007a069c02580c50f821a3468582ff04f60cec1e480ad11821b5c6d38e850a463792033c05d04f6009c010804b018a069c18380670f961a3434a869300d22a945598aaf12da061c25b84af0c3e0f3c160846115562a9c43583370cb209da033c307007a069c13d87c3004e008402580c500fe019c2458047093e1a3c34b81e717162e9455c8b610c3e13242e981bd0aea061c4f2858d0af205945b883cf057a07bc19b839b0f6a19d203fc1a70f86032c0a280850a4a16cc580406784f61f0c013802100ce1aa45cd8ba50ca212bc36686471715019e18387c30096009c0108287130208bc10c8c030d9a00bc33a8c0710023022025c0270096019c023807f0d2a02bc06580a70f860c1c4c08c0309522fc2053c0af0042029c03f40af804201fc01380670c8e028e143822d08b102162dc85f90af206f203fc021009611ac0338651008e1aa404285cd00fe024c05580a3074616f42e281a70a4a2bf2051c5770b0a1e1430f85170c59024e2db85f90aee0e8a03fc08500ce012c2358651008e1aa43f084030b9a008432886a901560b7c03f874b0fc219442ba827b17422da408687290676) (ReplayFast.packedGroup 6 0xcd40a988a51162352206dc60701ab1cf421740c184ae030445c8d6d1cf2237c3078d5e81a70cec17f81150012016c12d864f1216094430488a501a319646f740cf88e210c2060c17f06dd028e3a18e8d0861024e6db87ea806304445fd40138d561fda008c4651ad21d2c29188448013009c04980a300260024018801105fe32b431287eb017700b4423844502b235a42f9842f0a46067c67588d081270024009833b0146009c01880110b4222946d3808480ff19543aa834c802701fc199801280ff00c4491807f0012004432780a3004e024c00c801d0c4a00b405d88471d5611140cf842f01a223442d78159102a3874497814f01c20bec16340bb807a00b4088827b00ba040400685ff1092236c454887910d610c475a8b3b1c7239d2049c00900620444491807f004e008453b82cd059e0b8417d8093108e111429c815908aa115c5d84093804e002403f8111014600c400887eb02b203846cf8902802702ec12a803100fe00240518011004e00b40608019021e004c00e811d012636f475f8eaa8183004431280bb04aa00c4491807f0012009c18680c1195a211c11480cf0b5e24bc06880e114ee0d141a38d69008614cc2c740d18062009c05187ea819f111468040c1805a044404940bb80120044013802d0222024c656805f108e111405d802d0c4a3072049c03d00ba3a442d0407f8012028c008802707f21e5419b825900fe02cc656809281771c2403e407f84b20cdc32788a51ada196445c891306e20dcc094817b01fa189421786630cd211146314009802201fc3ca83f90146023c0188027004202ec696841f018a002406040c58f6e1ab428a899a8183008403f8031017634b420f884f0022096419b879507f2304c52989f9167215fc0e7826f041e175a05dc01100fe096421380bb00fe0aa419b83f90146023c22280110042249423488a7084629340ad85128177004403f8259066e1e541fc80a3011e111401a8027007a09ec02e80b31ada22e41b4837106e60b3c0bb8925027211a400c810f003a144c04d881519a901fe01a8031002233dc03f801d00be029c4528547114604e416782ef0f22188c36986f480ff028c04784450022193c01380bb04aa03042348625018a0fb433486650ffe200c2898625011e111429d864f0c4a095404784451d6a10a446988f500fe152a062c0270022193c05180bb04aa030404784450f2202f2060ccf7006a1ba404d803d04f6017475a80df01fa22a40d2886f016902f631184690646383205dc03519ee1f1404740b38c9e096475a40af8c9e09ec02e83371c9224a2055c01309d9029e2d088230666248c24740a3804e124a048c11508cd0216089803d0fd6069c0ac82ff0295019e0ac802d0222399c0a640378b42093412a8dbc8063009c01883fb01fa13141fc83f5006e019c01a813505de0cf409c80cb0daa0cec6918e570cd5019e01883f9006e13141fa80670f1a0214199833b1d350216018802700220fd41fd83f9098a00dc18380670f1a03f404282e107420954048866b127a39542d080938e121392048c0fd0196081a042c0270121019e01883f9006e0c1c26283fb07ea00440138067010a024636a81130572089410a84991bf62504335834e810b009c008803107ea0fec1fc84c5006e019c04880fd061a02141a382e10f86024c2f183a314e62f3c0938a98812700c401383fb01fa131445b409180620fe4262802707f603f41868037010a0fd40088383013e081c01380cb0ac619ac06d88c6810b0fe417086dd07f60fd43e18027072e29dc1cd8019023a047c3cf87b10b1e125c2f18cf504060df42df8c1e80cf193c18680fd06660cec16586dd05c20e5c53b839b04aa007408e811f0f3e1ec404d858f0c4a00b423485e30cd2080c48e8101035d00de01887c30022009c3a286d10f22188c03380370dda0e9449488310109019e04880110f221d14013803107f603f426283f907ea1f0c01a8135067a07f4065833b0ede309c0338c28812300443c88745004e00c41fd80fd098a0fe41fa87c3066600dc01a8135067a07f4065816f0ede0d4c0688783197100de00880270f22188c3688745191a1bb44948d6d0b4200da042c7210cd6148c249834f0875012e16782d90bad00c6183804b00621f0c3358941118a069c27040678efe1f22031c0cb0ad5012e01887c3004e0d3c0d3803d092615a4183808f0a4613840888dc7118100de1b18847088a0d3c15a8e7f1b6100c602f8027195a1f0c18384990be601f4423819f04f20d3c1e38cc70cd50046013847b00621f0c031804b195a017c049801104aa223c01b800f006a0c042f281131af2071445f819f05f20f02008c0910126012c02f8027195a018c01887c308f6114c24c80ef0b8e032c3a48011013605dc033808504f201f2042c3070781019e229865108f622fc35a88bb12ae0dcc042878d05150046423844500be003c00880d71d72067c13c854b078a231447e40378122009c0258cad08f6223c0338013006e00d4328845303861a141668a77032e18b2048c02708f6012c6568109013e05dc374803101220c0413586510a910246013804b195a11ec084888f0026027c033809108a60ab2048c0270121024e013804b195a11ec199833b066e04244478067013e004c048ca770726114c343404b80621f0c013847b04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4022801b0032005c42b879719ee00d404780cb0ad604e43b087630a220bac3208245111a012421e890d01fd058e2f880450032215c3cb8cf7006a032c204856b027204d43b0876305d623aa05fc1a105aa0454369803d00ba0ce415b88b31caa329448c8a7f064a02fc01386511315049e18f83e313d1047616a86d3103903262048bb7026a080406f8d3080a3014400580bb0192142c6b485050a6e15c428c86ad0c760d8a064c0bb0016142c06486ad0c76228a064c00100161d4c05d82e10f4a1f64310850b0192234470e86dd02b21f444be81630a46155c17d8839029e068c20c40c99a0205ba05dc18d02ea142c0058625019235a4291800102d61e9417f833b09460474468816f19e2049c65680ba823b193c08a8e1d1ada39e40a78cfd0562056c6c48251059e095408e4127952205ba064c127034a05d4064800102d61e943a9800b033e068c20c883710721aac27880b11aad06960938001032f1d4c36b816282eb049c000800b06aa25f20b5c18d0016065c291816b02ea0eac44285af1b8905d6005816b066a096428581750d560666327862508d638d4332417582d6128c4238001024e1b5c3a981630fa206343538217062e08fc120845882d7049c0cb85330a6a063400087530dae002c0d2873d0fa2058c66c849302ce22ac353817502d6195432b821703320c5c14382331b790696441819b916a149c4444197824e00044be418d824e00040e841878ea61b5c3d2863105da1c3a0bdc4170d9620fa0bac03502d7096c6234127801605ac089822502d6044c19d8e5b116616bc09341718a162a42093c00b108e1114093416586021b540b2872682d704540058625067605ac308416d8a4a144a0b5c187022a0c0436a800b1cb622cc2d7816d0f9e05ac423844502df33c43128e090a2505b600085230e36149438b8d690ece301c5ea81a70faa15d4565416b822a396c45a8d77116639542d7862506021b543e78d4d108e128c12c84450e1233c402f80d7177232b4692816988d621b20b3c493107900ee01d85f0801700043d1862d19820cec00588b3022a0bfc72d82b10dae1d4c167870e8017395400087a30c5a2efc66082550ca2000435d833b1096128c68186a502ce09e4005824a82cf0c0436a833b1cb608544a0884b1a9a128c75c86a10d4a1f0413c87270c1609320b2c9371af2346a079c02901be03cc0bc807281b3126442382850ee6036427a86a682c71f444cb41578c4e336c423414b8a16345a0a3c05f1d550516368871e828318b4551412991a235b405940e18ca2038203ac07700ea09540bb8396824f00b4718406b88de038c035412586660e72091ccdd0d7620d208ec4190fd101c636e80708233154413388f908d216bc15a80d4821b33740848e4e820323e42d782b48013016400440f584ba05f468b40f184f2092a070c47b0d09008636887470041036e31d848e807f0d3c36887470c4e36bc66d40278d56114c32781f08013095c0044021866e168418580cc8023189c289400984f60cdc125400181b6000407080110012009c0108493011e112c226879b06b223441998d6d1b9e00f4004805900220004010827b0b42092c6d98257007d036e000801101c234b40138021108e112c22683590666036c6ac85310c5e0a0a070c011000200240138493011e0d3c3cd8e6f0cd5024e2208523087e1114033834e80230044070800119810046078800900b600a400880270202069c07a800909ce21a46ae848b0125040624c8dfa81eb00ec01e84948023111431382b50062234c01e88f5002103c6088802701ea24f449f85af1aee03c422282b481eb0c1c3e1802719d20d3c07a40e18202245c32c800900520382078c847034e00f418380f102a903860708008820f210446880ec82030024013805b0c9e096c31284710fee19a440187ff02220404423827b007a337a080c44519e2234c47a828f069d03d601387c30e8a0c1c39080f18a4615a2077c4930fd5034e30a8a76819f188c01480ce8003034c00040a38196028c2b540d18a460542042c2e71bf10006077884701e20004222808501a222cc2d7819a81e3002406888b300b604546f840ef8676009c229808509263aa413d81a70f8202b2042c085022a0bfc069833b057222cc6bc8e55117e009c22986510012124c1ad86a104f21f041e083f900b6092c12a865e81db18946f740e98dae1d5c52340e18c4a033a06dc00900b6096c32783ac81ab114c0ba40d1810a346a037c11300dd030631780390425021600480270c121b4c04280c10f5e034446880d5005610c4234845305150356042865081a3030404286d30c1e00240138d6d0ca2114c32f825501a1021606080d5010a036a068c33b0231021600484710da61b543078609004e034433486650ffe200c6f788d111a6387447a8493010a0a3c623408589261b54222873d010a211a06dc00908e2035430480db01a3034448b40db8daa1b4c3ab80cb0c1e182433486650ffe200c4028c4d169a0de41c38c23055e2f2a06ac25b0011030619a8009004e016c12b80c1117235b42528d40818303840048257066a0da41fc80c10a2600ac06d860f11be229432c80d481b7002406d860b11be22944588d1a81b700241fc80c104ae0cd41b4802b0a26038402d802706be3504452865901b610ca070c00904ae) (ReplayFast.packedGroup 6 0x22c2858097000e01c4005807b0116142c0ac8525060e017c028833704b203744688a9081bb35b4384807280f7001c038800b060e044a003c0710016022c028825d02fe00a4183852502b235fc0458007029501ce70e814f1a9a128c06e407180f6022c038850b00e605c4419810080e301ec03987af00e20424079833f05c239144d4811f033a1462079c6d5060a18b40458159005a03cc08c86190db61eb428c40f38a4a015c423407180e61ebc03d852500b603cc03882e10e8609fc0bc840904ed03ce03987af01e601ea08cce510e1d03ce36a83050052022c29281590222142c14c846d0b22234446d8267059e39e4421874905723a1c38e8a9680f701cc03d80f302321b7419f82e1058e0bec0894119860a044e0458cad0a4a056401684990a16189421788d10be638740cf814e81e701ec04584990a1633c446d88651086096c02d8d1101e6088a03dc0730c5a01ec08480e080f701cc660808b02b2142c0148525060a1b542c882cf02321ebc31687430e921c3c30c86db03861462039c08b0a4a066c08982590a1601cc045850b0a4a00b40f381ad1aad01ce0bf805b00520564088812d10f2210c43088fd00f618e403941e791de1c141e1419b8226022c01684990a16189421788db10863a1c1e18d4d02fe05060d68b548227044c660413d995a17cc1f0807c82270b4c0cd8bf2820314940ac85510a9a350c47785c70f4a101a046c0e319821b54089408b811a022c01e805d088e02a601686270061024e3278409032a0e5c1cd82550f1a24b43d2408d811a022c01e8111005a0cc41ee408d807a14940ac8111057e0c1402e808b007a111c046408b807a149404584450152024c0d3800b0c4a019a054c08b088a025e292874702022112046c52502b2044401685ff10f223e40978551059e1d0c3a481408117022c183815902222484481408b83ce00f429281590222022c04986d10e8e188c15e813d067e02a417d81511102387447188f30de636c4376854f059e1c745e28b310b8e0e640468097092613e2054c08b0126188c3a386d102b200b412780a900320aba15ec6230e8e1b440ac82d9005a093a049c08b03ce00f42928159022200b431282bd05821b74170833f1c8a0b1c00c82fb02a235fc44281770b5e10c423480ab01fa068404942c1807a14940ac8111060a0afe0a883b111090af604582b3805a00f40ac81110c9e01740b082590bba21cc4548e870efa04ba045c1e7007a14940ac811108f6017401685ff10f22214743812f1ae605440bb82cf011603f417d830505b202ac36e82c8855f124c21f424f8222093c09741e780b200f40ac811103ce0c1c48185ff1109079e02c8029007a14940ac811109ce05840f3888110e624a41678d7302a23a1c17d830502ee05fc19f8409058e0e6c36786dd0f1a1d1c1c742ad906e227441c42a98916370a152c0e300b2111c151c02b08e22174678424b84ae0ce4125429b8e8e17343b7829a80d317340818068806700cc09c42a18056326a14fc02b00b6095c19c807710b6217c6b6865902a6339214ec8b31caa092c13c835a8537078c63741138052044c1cf415f8b9a057c0ea8a58853300a447f415d89d2237a01cc15d00720912149cec70a950a3e29182fb03e90a2e292834e83c71654081417d8a8e196416c82d5109e012c35584530516095c3c987450da205f41ab81e282fb0b6416a884f0e8a1e4c167817d0096038c368805d1032256c4ae854710c20a3c0158072851f0d740f1c1530dd905f607283fd034220644af889903c605dc0be893885170b6416a884f0b9a174c1bf804a851314943b242838c9e1894334427f82b20444014812d108623f42a8854f09761324720427782ee05fc19f839a83b7016401e81da84eb171c2e7852084e71114673427190d619641bf426f81c61182135c857124607dc0f880010eb909962458d0284c3000413c820a81830b8c060424f908624cc379423f847e32b2126c7a70d0d091e36b8c6a802b007c00a40a38c4e028a01bc64f006d024e2498092848700f47124241807a35ba11fc03d19a901fe36f807e841b111c106423b800218d2093c03d024d066612c81988473176417242358a221242119cdb9195908c61bb8cf681e703cc65640a78166029a098c02d0261072e0e58cdc815b02b405d41e1834207820efc1e903bd08be16c8e8a845b385c67b422b807a2f92114ce391959089e01e8324844b2cec67b42218a4a29c210fc1e90e99038622980e0843b1d7c142421b85de19b210cc0bb05c906160c280ba842f07a475942158196219a109c305148d029605281e88423242405d420f891610fa105c6510f1108162f38846827f07a409f41379b2a04da101c339129107e6104826483ef07a469e41f583d2368a0f9c1e9132d07c60f4873883df291466082db1ab218a43bc41ed8c4e37720f5c4a30b0107a63e880010ee5079e01481d110e604ba0f2c1d502b629aa0edc11503a300ac42041cf92460c4442782c8838b063429c41c38d921e9c23b8680837f05540cf81a31121025608880bb05fe02546bd8902837700f41f241b78aba11220d7c285093232b406b41a981be03940ba41a59a7a1cfc29784388327032c2048bb70401063616b83110325043e08781151c7905d606586e282df017417440ff84be03fc567843c82d7)) (q (ReplayFast.packedGroup 6 0x28545ff80a50641021e3a28627010e030e00c808b8ab21102043c0070bae0b3c06a4063888a1d142e6876f00c60794003884f0a4a1d1436885d711460b3c3c986f11d8a350a031c5cd0a4a1d1408a80630456372c1444063800e063c29287450c4e350c06a88f305aa387473c81091c02122200dc071006600e43138007011e122c3a286d100ba022c03180070116213c37c808f093e126c03880330072021c328803501e6030c00d85d70fbe1b9417b834b0ab61e2c30f830f0c9619bc40f87be8117022c003808f091601c402e803d023206841138da902410466003808f093e126c0388039010e1d14089c0070066063c01c86270a22035416782d50bae04242048cfb06c10356368840e8117001c0478071006600e4043862709161d14368805d0a46110400c808b0036018e113886b0a8e349c451401b80ba01c401980390c4e021c22080190116006c003808f093e126c328818f1786030c03187710dca18a430f40c38fba0d2457f408b800e023c2458745006a045418280a303420394113808b10d624a44588bf506362fca051c6d1000e175c1678bf3194e01ea043c007011e1d1422385cd0ede0a6c2da8c6e807300cc038805d007a00e404386bb0d7a08540038cc1000604546e080c2807301c401980070a2633040618039088e028a061c6d5022a001c676830305720ccc19c8cf702121ebc4d440a382e622d201cc00702d900ce01c86d1006611140388007008e33343a2807581c60174236802b0c4e33941e588db0b5e0454432892f00ee08e412a8257165a0b1419f8075020a06840ea85d307aa272a01cc03300e2001c676844519821b5408a846d01c6017401e802b039a0a7c26c885f0f5e0bbc11688b300ee10d415c4033800e023c245807101c6017401e846d005600cc31e827901723a244348115080a01dc12a82571116185455d4033800e023c24f8119014614a429180cb00e211b424d81130916038c0618d9501aa213c162887d15760c2418786150dca062c0198039023e04140d085d30266272c38885790369047e427887d00662cb45dd817480731ae435f803881871d14313802b08da1b4432880e300ba00f412b8793024e01dc42d885f1ada20c46e781d10a8e348405b86ef04f2050c0be86610d45028e003808f093e0464065802b00e211b4089848b01c6017401e84410082011408f80a30c7a1af413c80c3017204cc4348711080a168c03b8de104ae1c72051c4410032003c2368007011e127c24d86d10916038c0518d9501aa21f455d86e70dca37aa08fc07108da044c3688007011e122c07186b90d761afc0518d9501aa0b1455d83090c2a00e2051c02b0f26028a08cc07108da044c368805d0a4a111c3a3829b10760dac35d86bd19ba09d2089c007011e122c03880e319da11b466080d58056017401e81150daa19c2038c05d00e2035408940e188f61d1c2a585510b8e056c07e84fc81ab0354368828b088a114c328847b069e011c1ad86270e8e333413c855d0dda24a44988dcf11f608a414940d588a6194423d800719da18b406a804701c2025c12a81150daa0ce414e82b88227001c39840979342071c35683db0d4d01c602e803d000e00ac03886270ca2124c2298ea9199a1a9404783e90e8a0d3c66d876f11b616bc467892f04760b12038c007005601746768493011e0a2c1a7845319823aa46668e150f821d240c4406580020f241e3833707ea0192003c007012e01c40e940cf80be0ef204bc84700e30174038803d0226111404b80cf0152002a045c03d1c3a373c0aa808b016d044e03881a7060e00f408888f1110a00b40aa88490a4621ac2b78d5c8203102412f827d01f61b141534079850201e2079c04101ee015206ec79905b200b42358d34819f044401686b71521022e291856e80e300b4038808b022200f40b083748117033c368805d011601c401e811111e221e4497802d0c4e058442488d110d60ad421884bf094e02e411382790c7a1d1437982d9044a0424204822e819f0174045803d022217742ff88b5110a330418286d513ce0ae419581090f5e06542048124811b219448e879904ba0a0a045c08b00b201c401e80290222189c4a2408b80e2038c01e80cf011601c4003808d0f5e235422280e300b200a401e811103b6216c23685dd07961c4c45a84091779022e03880e3007a022c067c46f00520444725408b80e2038c66083050daa022c21d852308da0c1402c8029007a04442ff8e19110a176a045ccc10916038c02c8029007a04442368dc90bba3a2442f88b5082101c603880970116017400380cb0ad2124c29180cf0c9e033c311803d022217742ff891b110a35cc0db80fd1b1d033e23d8c58812f001c1a7408b80b201c401e80070926022c01481110d6e033a045c02901960444229862703a20ffc27b407b9aa6018a038c00700e200b401e80cb02220d3c2b484930a4610fc00c807b00ba391426e830511020554195819f01fa187203dc007069e15a4291849300e201ec312802d007a032c088864f00ba058412c884909ba244c4528881043a35cc2a180fd0f2a363a03dc00700e211ec065834f08a6124c27b407180e2189402c803d0222374a038c071007a001c08880590bfe22cc44280cb069e114c6608493060a2fcc27f84f702a2037c23485b080e3148c1458568800f) (ReplayFast.packedGroup 6 0x33dc01f8027091601940d480390a4601c201cc00700c600e40cf819280e3011c0038cf70022188c01a8441002e00640208acf0136028c07f810a80cb122c022805d007e009c29280630e8e149401e8011000e11ac6698447107623442e38dcf019101161828115007e1dec008403f804e00cc0088007007e213c6c082e5038e1ab4312846b0bae193c02e825907b61acc4548d6d10de244c11382a90cc900fe00385130022001c67686d5004e0114047803f00ca03940ad804d08b208f420d810b1359019600382ef006633dc0138035002210242eb85150032007408d844105fa14dc23f85bf0b6606ac21e403f822a00fa022c0070a26001c0238027002211ac24f848b0daa045467680330a4a1cf402282b906060ccc19c805d00c6024c10d891b11da37a2031c1a101ca00e2022c525002222cc2d7820d1c5a316a013c0330022001c249808f0c4a11141a7828b008a018c45180110c9e1d1c36887990dc2033412c80bd02b624bc49880fd123223ec013854b0b8e1512031c7470da200440038115060a3abc06a8cf700e20b3c4408d7911c6379c15c4045800e124c047834f00660044022884f012e360417281c70bae096466c83090e921e540628a3701cd01160038ced0926023c145834f088a00443128033008a01c444285af085200cc0038493011e0d3c1458ced008a01c402e8cf708d2019412a806280e3001c67b803d09c604847008e0280cb001c047828b088a00444428e1d1caa23cc10e85430e92383c2a580fd0812171c09a4063822a124c047834f006a1f1404f8017018e08fc220850d04f21f9435340458daa0454008803f867224ac15c40338022016412d8033088a00fc07182a2807f00cc02384450022096c02c800708e200ac67888d111b619646b68e15122e087435982830a861e443564033800e023c24980330022188c23780e304b601641504039807a0642019c007011e144c24980110037096c15240118036000435d8651000e00cc008836309460cec35086a50f8209e4056819f0346355a008c0330022182c00d80010d76194400586d1060e001c13d81a70072011c35086a50f821f544c08045088200fc01780630196019446088c31162395468d86b1066e228a031c01b034e002c18387470a6e2b2c2c381bc807f001c00d83070066000435d86510072011c35286a10faa260402284410a461f04222800b069e33a472f80e08073006c0d3803304f600f400380110c16002c3688001011e122c0ec8d5b090621a469f86b106660cdc2478615111500ce008801b00021aec3288033108e128c6b484450d4200e43e085590c0a006c005830719d224f42d78ce48067016c008860b0036002c368800704f600cc047803901c61184435865904e500e6328801b00021aec35087c1000e023c008860500160c1c1a7802b19d239bc66d403384f600f4000848b0926076469080e3109e21a40b78d3f04aa095c358887d11160ccc06940118036000435d865100161b441838007002200e402386a10f8200cc1b18d691a36148c71040338036000435d86510072011c35282790d421f543e080330022002c3688307000e069c4c0803f01960114220802f0a4633240324045834e00d400b8045050e098c14b8295013233dc0c7818307ee2afa01fc01b00160c1c292874700ae38b45fb4039800e004400d800100161b44183808f108e122c24d849f007a09ec0d381d91ab6120c4358869194a24142a38d3f1186352c01c888b0c2a08d201cc1a704f6002c19b884b077e0d941b381dc80670044328801b00160c1c0008007021a059c24987c1011e189c145834f02ca08843a3884f00960512008c01b00021aec328800b0da20c1c0198011108e128c6b486a10a461f04393893d0b5e09ca008c05b0036002c36883070002001c13d81a701c611844358869194a22c44828d3f080a230c68d8d4b001221f40088cdd005611b46c18077045a09541248d868067194400d800b060e0004003816709261f04047802b007d008e6a68007009a056c2e78459083635a44b48a49004616cc715401b803600cc3288285008e35a435485590a0a1f92019c8470037006c0198047199900ce00d86bd0d7600e4368803300e2001c047848b0c4e018c06580f3109e194c075863d04fa0a0404080c10e86192c6ef87bf079a0f4c5624081811e127c35d80350082208402a80810a06020c12640c181ca032c08581130eda1dac13480c10489044e50a8a01098e286a075c0cb0d7a1aec02e803d031e338c2698d2b01d6081c3a1804b01be1c52079c007011e122c00d80390da200cc038805d022a0c14079822710d622c46248bf3057233dc0848cdd059e37f2079c063019600cc003808f00361af435d818f19c6134c10087430362126c0894063807200cc3138007011e122c00d86d100e2017429284470e8e018c42780a5814a1f8c6688226814b189c01e818f0bae0b3c3798929125e24c46e785af11f62d242a585c70986078405b4063803600e4019800701aa0b3c16a8cf70212172200dc039000e00cc038801b00c6021c45180a507fa174c0658745089e159c0728a1503923132052c007109e018c2228035031e15642eb862709aa0b6c49785af08521144227844108d2005c02282690879021e0658745060a011c22780870ace174c07281a1160a))) (q (q (ReplayFast.packedGroup 6 0x5c448a80d8809b00341598024808b1894444850b005a133a011c00703e607c417d80d0801b001c0118d33000e008c2328011000e0454011800d0a26312473c892900ba00ec45984d90c4e215c0d282fb008a0aec1324045800e00440108115004600342898c491cf224a43138857034a0bec2f8801901de017401d88b309b232943698227057603aa006c007004611940038111004600ec02e8045148a1d0c3ab875d001a0634313879312621bda022c00700ba044401d833905a600e42ff88b28073001c08882dd01d20ac2011c007004600e45228651007e34b4022828512ea082c35c8778808b001c0118021007200fc10180070022017401f884f039e07dc2918a450e8607bc017820b0d763334223826504f2126c052821f0c1e1e9c12982750aa500fe003811102b2063401681c51aca142c478887880733304011c00703d6001c01182d50672045436982b7005e111c73c892903da00e413280be8073004401182d50672045436982b71cf224a431381ed199e1bcc35d8ce30f1a1d0c41b40238046008419c80070ca2382c75c873d005e00fc22082df0a6a263c01c820b07b6065a01fc011000e1b5c02380571a3e1d040f9845907a60f9c0268053052100e62e6873d041e26642ca80688047001c705801f0042008c14285810a1606bc10580cf008e057a011c03d00ba00b46b34021800e008401181cf05ca00e4311879908e2353a01cc007004609ac00380230042073c17182e504ae291476481f704da148c017844700ae11b459e85050a7d00be00384931a71008e01182d50da600bc08a864f02b900be00380230da60b5408a805b04ae0ce415b88b31cf239544948153049609e408e820a8047008c70f80ec8057124c38c40238042144c19c80210e7a001c12b8ec90ca2382c36b82df041209b44bb897b008e34e468f802f07b607ca010c007005200840118007004205fc0158a450eae3a1c43c85af01d900ae010802502b201bc4398d6d0c9e237a011c18d0c461e6401180278622001c491826b03e635943a18e810ded00960038857027d0086003802902fe044402d8021031a008c313813110e621e442085af04d62c7c5874023800e016c014811106720b7445988b509b2149c6b2803a8043001c76480071c16095c2f882df02b208241368966802307a4003c011000e008c00083070042353442384a31ad21114291802506c6045436a80bb06760ae431188b3116a39e42d78e551aee22e4013802b0072032c0b481be807300842518d4d000e0094011836301760cec18386d5022a0ae445985af1caa004473c88b9004e334c015ccf700be00d442387c50fce055a013c05f04b233843cc870906e23b0c06b40258042211c6b48559004e0084012802300a2004412d8d690a46211c222874708de016c05882a3099a20ea013c021004a016c01180510022096c6b48523108e1114000834f005611c41518d170e8e08dc06f817703ae2eca012c021108e11140118011004a11bc01c8e7b114a19642af40258042008c19b8847088a35a40088007069e11c476581850dd61ab2010c007004a008401188a300221b540a440258046069c008802701c611bc012810503660a344e34025800e008401c80270046004419e802500d500e601181850021009e02c802100460c1c0008011000e124c047827b005611c4222834f051633c446888db1c3a373c43284e308c208b469b40218046069c01e80110042009c072805d04f63aec0594027800e00e4427803f0022009c3cc86230da2008c02580af0de900e601c8011000e024201cc0210046069c183804507ee00e2022c0070046009c368803f0a4a3a9c4278045004100fe00880270042016412e80e308de023402740278042008c0d38307000e086405d884f004e175c1fb85130073039429284e302b6173c6ed402780420044003825d0a260a940084021804600440038493011e0d3c01080070926023c145834f00460c1c00882190176213c3568333004e175c019c15b0e0d009e0038493011e1114011800104f6069c183801100b2097467882a301ea345c46880df0bee05dc35a8d71040d008e00380271a9a0a1442384a31ad2111429180391b2a00cc01f805f0282008c2ac815b0b9e1d1c0398e068047001c28980270946353401f805f0282001c1b18035006600e46ca8023108d00fe0138285094600440198dc3016100ce0138d690a46211c22284a3050a35340088543069e1d24019825b00b633c415188d301be23d470782228073009c14284a3002200e46e18847088a001c01f83630672066201fc027050a128c00880391b8602c40084039804e211c22284a3050a353400885430c9e1e544578033995a1832013c007006600e4451803300720044003884f007e188c013879900c6023c222846b07da323a031c0110f32017431186d1091611ac6478913122e373c2a3822700961bd2022c7470a4a004412c87990c9e188c36880070bae012c34c86ef11ea24bc48c8c8f0cc619dc25e854a807300fc008802700f200cc00380450072023c0318451089e021c35e80650642022c038ccf7006a0064024825f010a04e2032c44f08a2040404280c30bad018e0038039011e1114022803319ee00fc01387470a4a00f4008846b19a620ec46885c70b9a38740f081208073011402e80070066) (ReplayFast.packedGroup 6 0x24328801b001a1d04047801919ee003c0cf81a1081214f40fe401b800e0024328800f0032111c0068d3b00ba043c01e848b003621ac47b884900061f342a48017003a009c3698eb91502029200dc009000e122c00c8109001e111c02e800d19ee00d401885c70b6a006c06f80490132027c75c801f08d2009c41d401b8022001c004800d001e0174113840900623b243288019021233dc01e80b9016e09e44c5819f0c7a0fcc35c81fd02060c5407b87b3010a0e8200cc00f00b20064014801b001a09c4007401b800e006402c800f001a006c13d80a71aa209ba00dc00700320164007800b04c209bc4358659163d00660048007001a006c0478019021e0164007803d03a22344139802480370064065800d001e01642458271006100660048007021e006c00c82411a05006600480070036043c1208011001e173400d8019088a3aa435580070012043c00780e300b200f42368dc911d2135a00dc0470033003c00d8009000e0034047848b1a76003c02c803d0ca200ac35d898b003100ae328802b004e00ba018c009001e003401e8227019100be0038009001a34ec369800f088e01d2015c007001a023c00786d7088e11b431685150e221ea200ccd21039a21aa007c009001e00040068019021a00ac451802d8da60522015c0090176228a00cc011000e00240078001001a006422280471a0620f40c2861901b500660068730801f001c004800f001a00642f8834f02d6005c694401980220024003800f001a34ec249802f011e111400c86d3005600b40b385430c26186413e828103f21f4c026402d82b61d2c2e88db11d8a1552015c0090022001c249808f089a0c3467b8409164603f40158bb3040e1bf42f6813b0076077a00cc00700120034249808f088a003c1868cf7006a043c01e86d705de00ac0ad81a10272006408b85151d72110403680390ba219541a1402b801233dc20485d701fa081c27580aa8047001c00486d703e20bbc38785150f3e00e2007c009000e043c2498242801b003401e805d004a02a4222800704d6009436982d710ae044431385ff125e01ea006c00702220564007892300462484006402984f609ba006c0070019008e00380090046003c0ac811106220cfc0fb818d0a4600a44408875005a3592014c009002200f4115814d08120fba011c009001e00f41708029034e002400382e1005200043a989230f4a1c3c3158621030e002c0ac8111032e07c40118523110a019c2ab85af088a111c0bd80ed05ea02240208044805300240038e3a8043173c07281a109ae02d413c8dc2801f0024014805d0042044401e802d0c4a17fc420803110f222144688445088e08942188569092611a4291843f1ae6003c00b80fd013500a60148021022200f402c81068043056404a803f0041009e00487430e963972010c007001200447058eb90f5e056404a805d022200f42ff85dd005a21e444288a9025e04b40a8814d1c020b3c0bb82fb0556067c1d083f304aa03c2006c903051e06ea004c00700421194003800d00420cdc00482590c4a142c013802b08d6193c71a8ecb0432128c123402b800e009c0068021066e002412c800109322cac38c8709114a22c41088362804f001c010850b001a0cdc00482590c4a0004088802d02b210bc46888db0cb235b442189170e123a1c0978b2b06da11ac64740218012009c0038025004209aa013c02700120034015804b08d600cc0948b488067001c006800101761ab410c897d109e0ccc42c85d70a4600ca025c011000e009c0158035007a0024006800119b2124c0b3808f0a8201fc13d86190c36193422282590166017445288a91ada22c443788b9042208cc696804b0f3202f41188545013617dc2f585e100c21ef40dc404b800e213c01a800d00021ab44be857f0a6610dc28a83ea8057001c013800904ba0a940154027804e001c004802501de09ac36980dc804f0acc004c011001a000471784a30022001c00680011c5e122c01e81a71aba21ac458821104d6001c008800d034e0004717848b007a357443588b10422017404e884f066e21a469f86b10c1e002424189230a8e369c32c800b0c4e1aec3c7842b085e1a1c002878d0dda1bd43a1804b02b6008a010c00d05fe0bca006c007004234cc08a80270042119c0064021800e009c101800d04b200840278311148a073c0e38743059e1e64311864f06c6017402b8250809f003408a8eaf000e009c39e8203001a013c02a82850946370c0cc4055801a29fc45286591b89013e0038011004e1cf436b8203001a09643278021061a124c02a8625011e00f453f805d089a112c45288a91ada23dc4378913009e1d0c3a987590f2a249433184690d561a9c350827904fa0a0432a8233048a151417885c70aaa152c0ad85230bda36842eb404f800e003453f88a51b4e00f408a80270042084c0f88a4b009e148c167818f01fa05542eb80ab033e13ac0ff4057883a229202ac007004232b402f8d4d093201f40a0813d028e056c1f383d7032e0ff4526404f82b6102a026c44d08960912022c0f900a900ee32a8039800e14cc29a858e804f001c088800d0c4a00b401c818d0f323abc0134039800e00b40068625007229140fb87430eae148c0ac82b30a1628b201cc007001a0ce4169804d008a00ec09f80390a4622cc45a85af1aee)) (q (ReplayFast.packedGroup 5 0x22cc72a8036801b1474005c0050012000c028400180020016003800308ca0044001800500be211c6a68047050a002c0d74005800600440028847008e11146788659122e0a1400986a680171a9c10281c0800b001c0f58003800e003400180050a26002c016826a80170044004800700060004002875d0196048a002c007001a000c002801d11a235b40534005800e00240078447001a000c09b81a70002006401e800b021209943138d5d10d619646d38b49085e11a400280a10c6e0552001c0110012001c007805d0006032c00a871d0eba39746ef88390c9e1aac00b803110d222f423581ca802f00440038009001a005438e800301961d746ef86c10d8a003c72e80790032122c04785f10f2e01940858070802b002400c800d19ee003c00181a9002e193c357846b002a174c00d848b011e00942228d470682135a00dc009001e00542e98017001a006467b80030352032c02e80311ba204aa00ac0090022001c00780170006003400c8cf7032605d407d8015011e290c35386a107ce18640fa856103e5005e0048007001e006c76480190212003467b8003006a005c04c87970215005e00380170be1006e003801100123b2432880190212000c0068cf70812064c0ba80f7002a347c3a0828107c202141cb4015800e002400680030032011c0b14003801a006c0478445002a003c02e803d08d6007446888d31b9e239c01080070012005400f801d11a6239c0878019001e00f446881611ada000c235871d0036193c0068d3b19ee2c8c011802701be39cc44f4027800e0044004800f001a023c2228019004e03dc22c875b042e1d0415686550cae1eac01c40278012003400c8cf71376027c4f781810fcd008e0088009000e000c007801508d6007c38e801b001a006467b8a8d190215b461a401f8022003c2e6800d0036023c00a846b0006007c072846303aa281a001c0070012003c00a846b001a017469d820d00060f4200fc0070012004400680191646003c00a846b0036023c35785cd088a34ec00f80df01f603dc26b8a4308b223a42a086a10c92151c6fa86570045007e004800d0812006467b800f03fa04d40d881e28037005400d886b0cb200766e2800e8037003c02e8015091600c4113801b0bde011c223846b121a004400480070812003400c8cf718ca2a2c2b68c2a8037003c2da81e2802b0024003800d001e0174087803d0ca23b2400d8ccd1a3e09e4140801f002a21ac00e80031091007600880090ca200343a0808f0032042467b800f013e1f342318053003a02142eb40158012001c00c8109001a33dc007803d016a037c024809f002a3764220401f8022) (q (ReplayFast.packedGroup 2 0x440008003000e00244238445094638bc0068137001e37144688e790016248c009400b800a07ec005400f800600440008009108e11142518e2f02ce1864007801381b6228a007c0010022000c0058009000e001422d81670caa010c32b818b108e2cac13c8445094638bc09b811506761b4c51982b9006a) (ReplayFast.packedGroup 0 0x1000e000c2324001800a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h35 h55 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u99 := (R Z5883 u35 35)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have good : Claims4 f s529665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u76 76),Z4865,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1629,Z5645,Z1629,Z1629⟩,Z2486⟩,⟨⟨Z276,Z3424,Z276,Z276⟩,⟨(R u119 Z1173 119),Z5124,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R Z1972 u98 98),Z5795,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2781⟩,⟨⟨Z399,Z3758,Z399,Z399⟩,⟨Z1354,Z5302,Z1354,Z1354⟩,Z2082,(R u106 Z2984 106)⟩,⟨⟨Z692,Z4334,Z692,Z692⟩,⟨Z1533,Z5463,Z1533,Z1533⟩,(R u109 Z2321 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),Z4902,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1655,Z5698,Z1655,Z1655⟩,Z2522⟩,⟨⟨Z298,Z3517,Z298,Z298⟩,⟨(R u84 Z1225 84),Z5205,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2021 99),Z5854,(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u20 Z1411 20),Z5343,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u106 (R Z2188 u98 98) 106),Z3022⟩,⟨⟨(R u11 Z729 11),Z4674,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1552,Z5500,Z1552,Z1552⟩,(R u109 (R u106 Z2362 106) 109),Z3193⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3317,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1020 84),(R Z4964 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5728,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,(R u84 Z2669 84)⟩,⟨⟨Z331,Z3609,Z331,Z331⟩,⟨Z1274,Z5238,Z1274,Z1274⟩,⟨Z2044,Z5877,Z2044,Z2044⟩,(R u119 Z2871 119)⟩,⟨⟨(R u11 Z522 11),Z3857,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1476,Z5385,Z1476,Z1476⟩,Z2252,(R Z3051 u115 115)⟩,⟨⟨Z778,Z4771,Z778,Z778⟩,⟨Z1575,Z5540,Z1575,Z1575⟩,(R u109 Z2422 109),Z3211⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3376,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1117,(R Z5027 u76 76),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5758,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2755⟩,⟨⟨Z355,Z3680,Z355,Z355⟩,⟨Z1321,Z5268,Z1321,Z1321⟩,Z2061,(R u113 Z2933 113)⟩,⟨⟨Z591,Z3990,Z591,Z591⟩,⟨Z1508,Z5442,Z1508,Z1508⟩,Z2276,Z3086⟩,⟨⟨Z800,Z4810,Z800,Z800⟩,⟨Z1593,Z5612,Z1593,Z1593⟩,Z2469,(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3281,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1635,Z5652,Z1635,Z1635⟩,(R u49 Z2492 49)⟩,⟨⟨Z285,Z3430,Z285,Z285⟩,⟨(R u20 Z1187 20),Z5147,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z1976 u98 98),Z5808,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2785⟩,⟨⟨Z403,Z3767,Z403,Z403⟩,⟨Z1368,Z5308,Z1368,Z1368⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2989 106)⟩,⟨⟨Z702,Z4434,Z702,Z702⟩,⟨Z1539,Z5471,Z1539,Z1539⟩,(R u109 Z2325 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3303,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z4924 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5706,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,(R u113 Z2549 113)⟩,⟨⟨Z308,Z3524,Z308,Z308⟩,⟨Z1235,Z5211,Z1235,Z1235⟩,⟨Z2032,Z5861,Z2032,Z2032⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z476,Z3842,Z476,Z476⟩,⟨(R u84 Z1429 84),Z5361,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u99 Z2217 99),Z3026⟩,⟨⟨Z752,Z4706,Z752,Z752⟩,⟨Z1556,Z5504,Z1556,Z1556⟩,(R u45 Z2383 45),Z3199⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3321,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u21 Z1032 21),(R Z4986 u76 76),(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨(R Z1843 u35 35),Z5741,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z335,Z3614,Z335,Z335⟩,⟨Z1285,Z5243,Z1285,Z1285⟩,⟨Z2048,Z5884,Z2048,Z2048⟩,Z2880⟩,⟨⟨(R u11 Z532 11),Z3868,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨Z1485,Z5405,Z1485,Z1485⟩,Z2262,Z3058⟩,⟨⟨Z783,Z4778,Z783,Z783⟩,⟨Z1579,Z5577,Z1579,Z1579⟩,Z2440,(R Z3235 u55 55)⟩⟩,⟨⟨⟨Z258,Z3384,Z258,Z258⟩,⟨Z1121,(R Z5047 u76 76),Z1121,Z1121⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,Z2759⟩,⟨⟨Z368,Z3691,Z368,Z368⟩,⟨Z1330,Z5276,Z1330,Z1330⟩,Z2066,Z2946⟩,⟨⟨(R u109 Z654 109),(R Z4070 u76 76),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1517,Z5449,Z1517,Z1517⟩,Z2285,Z3091⟩,⟨⟨Z805,Z4835,Z805,Z805⟩,⟨Z1597,Z5621,Z1597,Z1597⟩,Z2474,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3285,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),Z4880,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1641,Z5659,Z1641,Z1641⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z289,Z3456,Z289,Z289⟩,⟨(R u20 Z1201 20),Z5180,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u119 Z2006 119),Z5813,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 Z2817 119)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3789,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1380,Z5315,Z1380,Z1380⟩,(R u106 Z2175 106),Z2999⟩,⟨⟨Z709,Z4494,Z709,Z709⟩,⟨Z1544,Z5478,Z1544,Z1544⟩,(R u45 Z2331 45),Z3169⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3309,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1012 84),(R Z4932 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5715,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,(R u113 Z2557 113)⟩,⟨⟨Z319,Z3557,Z319,Z319⟩,⟨(R Z1256 u17 17),Z5216,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2036,Z5866,Z2036,Z2036⟩,(R Z2861 u55 55)⟩,⟨⟨(R Z484 u42 42),Z3848,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1443 u76 76),Z5367,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u99 Z2223 99),Z3035⟩,⟨⟨Z760,(R Z4745 u76 76),Z760,Z760⟩,⟨Z1563,Z5511,Z1563,Z1563⟩,(R u45 Z2396 45),Z3203⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3325,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u21 (R Z1048 u17 17) 21),(R Z5007 u76 76),(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u99 Z1852 99),Z5746,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z346,Z3632,Z346,Z346⟩,⟨Z1292,Z5254,Z1292,Z1292⟩,⟨Z2052,Z5889,Z2052,Z2052⟩,(R u49 Z2895 49)⟩,⟨⟨(R u11 Z536 11),Z3884,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R Z1497 u85 85),Z5411,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R Z2266 u42 42),Z3077⟩,⟨⟨Z789,Z4782,Z789,Z789⟩,⟨Z1583,Z5592,Z1583,Z1583⟩,Z2454,(R u119 Z3242 119)⟩⟩,⟨⟨⟨Z267,Z3390,Z267,Z267⟩,⟨(R Z1125 u85 85),(R Z5054 u76 76),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u34 Z1943 34),Z5781,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2772⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,⟨Z1334,Z5282,Z1334,Z1334⟩,Z2073,(R Z2969 u42 42)⟩,⟨⟨(R u109 Z663 109),Z4234,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1522,Z5453,Z1522,Z1522⟩,(R u109 Z2313 109),Z3100⟩,⟨⟨Z812,Z4851,Z812,Z812⟩,⟨Z1603,Z5631,Z1603,Z1603⟩,Z2478,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4897,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1648,Z5679,Z1648,Z1648⟩,(R u113 Z2515 113)⟩,⟨⟨Z294,Z3473,Z294,Z294⟩,⟨(R u84 Z1215 84),Z5192,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u119 Z2013 119),Z5830,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z2827 119)⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u75 75),Z5322,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u106 (R Z2184 u98 98) 106),Z3009⟩,⟨⟨Z715,Z4570,Z715,Z715⟩,⟨Z1548,Z5486,Z1548,Z1548⟩,(R u109 Z2358 109),Z3176⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),(R Z4947 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1809 99),Z5721,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u20 Z2646 20)⟩,⟨⟨Z323,Z3598,Z323,Z323⟩,⟨(R Z1261 u17 17),Z5221,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,(R u119 Z2867 119)⟩,⟨⟨(R Z506 u76 76),Z3853,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u21 Z1452 21),Z5371,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z2242,(R Z3046 u115 115)⟩,⟨⟨Z774,Z4751,Z774,Z774⟩,⟨Z1569,Z5522,Z1569,Z1569⟩,(R u109 Z2412 109),Z3207⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3337,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1085 21),(R Z5016 u76 76),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1870 u98 98),Z5750,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2734⟩,⟨⟨Z350,Z3639,Z350,Z350⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,Z2057,(R u113 Z2924 113)⟩,⟨⟨(R u11 Z569 11),Z3888,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1502,Z5434,Z1502,Z1502⟩,(R u106 Z2270 106),Z3082⟩,⟨⟨Z793,Z4797,Z793,Z793⟩,⟨Z1589,Z5602,Z1589,Z1589⟩,Z2460,Z3247⟩⟩,⟨⟨⟨Z271,Z3417,Z271,Z271⟩,⟨Z1129,Z5077,Z1129,Z1129⟩,⟨Z1965,Z5786,Z1965,Z1965⟩,Z2777⟩,⟨⟨Z392,Z3729,Z392,Z392⟩,⟨Z1340,Z5288,Z1340,Z1340⟩,Z2078,Z2973⟩,⟨⟨Z682,Z4270,Z682,Z682⟩,⟨Z1528,Z5459,Z1528,Z1528⟩,(R u109 Z2317 109),Z3104⟩,⟨⟨Z819,Z4857,Z819,Z819⟩,⟨Z1610,Z5641,Z1610,Z1610⟩,Z2482,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3278,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z827,Z4867,Z827,Z827⟩,⟨Z1630,Z5646,Z1630,Z1630⟩,Z2487⟩,⟨⟨Z277,Z3425,Z277,Z277⟩,⟨(R u119 Z1174 119),Z5129,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R Z1973 u98 98),Z5803,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2782⟩,⟨⟨Z400,Z3760,Z400,Z400⟩,⟨(R u11 Z1355 11),Z5303,(R u11 Z1355 11),(R u11 Z1355 11)⟩,Z2083,Z2985⟩,⟨⟨Z694,Z4350,Z694,Z694⟩,⟨Z1535,Z5464,Z1535,Z1535⟩,(R u109 Z2322 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3300,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u20 Z1004 20),(R Z4915 u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1656,Z5699,Z1656,Z1656⟩,(R u49 Z2527 49)⟩,⟨⟨Z299,Z3519,Z299,Z299⟩,⟨(R u84 Z1226 84),Z5206,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z5855,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,⟨(R u20 Z1414 20),Z5346,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2189,Z3023⟩,⟨⟨(R u11 Z730 11),Z4694,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,(R u109 Z2363 109),Z3195⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3318,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1021 84),(R Z4974 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5729,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,(R u84 Z2670 84)⟩,⟨⟨Z332,Z3610,Z332,Z332⟩,⟨Z1280,Z5239,Z1280,Z1280⟩,⟨Z2045,Z5879,Z2045,Z2045⟩,(R u119 Z2874 119)⟩,⟨⟨(R u11 Z524 11),Z3858,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨Z1477,Z5386,Z1477,Z1477⟩,Z2259,Z3052⟩,⟨⟨Z779,Z4772,Z779,Z779⟩,⟨Z1576,Z5546,Z1576,Z1576⟩,(R u109 Z2423 109),Z3218⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1118,(R Z5028 u76 76),Z1118,Z1118⟩,⟨(R u109 Z1912 109),Z5759,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2756⟩,⟨⟨Z357,Z3686,Z357,Z357⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,Z2062,(R u113 Z2934 113)⟩,⟨⟨(R u45 Z628 45),Z4030,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,Z5443,Z1509,Z1509⟩,(R u106 Z2279 106),Z3088⟩,⟨⟨Z801,Z4811,Z801,Z801⟩,⟨Z1594,Z5617,Z1594,Z1594⟩,Z2470,(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3282,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4873,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1636,Z5653,Z1636,Z1636⟩,(R u49 Z2495 49)⟩,⟨⟨Z286,Z3433,Z286,Z286⟩,⟨(R u20 Z1193 20),Z5148,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,Z2786⟩,⟨⟨Z404,Z3769,Z404,Z404⟩,⟨Z1371,Z5309,Z1371,Z1371⟩,(R u106 Z2166 106),(R u106 Z2991 106)⟩,⟨⟨Z703,Z4446,Z703,Z703⟩,⟨Z1541,Z5472,Z1541,Z1541⟩,(R u109 Z2326 109),Z3153⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3304,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z1009 84),(R Z4926 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5708,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,(R u113 Z2550 113)⟩,⟨⟨Z309,Z3525,Z309,Z309⟩,⟨Z1236,Z5212,Z1236,Z1236⟩,⟨Z2033,Z5863,Z2033,Z2033⟩,Z2840⟩,⟨⟨Z480,Z3843,Z480,Z480⟩,⟨(R u84 Z1431 84),Z5363,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2218,Z3028⟩,⟨⟨Z753,(R Z4734 u76 76),Z753,Z753⟩,⟨Z1557,Z5505,Z1557,Z1557⟩,(R u45 Z2384 45),Z3200⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3322,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z4988 u76 76),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u99 Z1849 99),Z5743,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R Z2675 u115 115)⟩,⟨⟨Z341,Z3618,Z341,Z341⟩,⟨Z1286,Z5244,Z1286,Z1286⟩,⟨Z2049,Z5885,Z2049,Z2049⟩,Z2886⟩,⟨⟨(R u11 Z533 11),Z3875,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨Z1486,Z5408,Z1486,Z1486⟩,(R Z2263 u42 42),Z3064⟩,⟨⟨Z784,Z4779,Z784,Z784⟩,⟨Z1580,Z5578,Z1580,Z1580⟩,Z2449,(R Z3236 u55 55)⟩⟩,⟨⟨⟨Z262,Z3385,Z262,Z262⟩,⟨Z1122,(R Z5048 u76 76),Z1122,Z1122⟩,⟨(R u34 Z1936 34),Z5774,(R u34 Z1936 34),(R u34 Z1936 34)⟩,Z2760⟩,⟨⟨Z381,Z3692,Z381,Z381⟩,⟨Z1331,Z5277,Z1331,Z1331⟩,Z2067,Z2959⟩,⟨⟨(R u109 Z657 109),(R Z4102 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z5450,Z1518,Z1518⟩,(R Z2293 u76 76),Z3095⟩,⟨⟨Z806,Z4838,Z806,Z806⟩,⟨Z1598,Z5622,Z1598,Z1598⟩,Z2475,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4894,Z934,Z934⟩,⟨Z1642,Z5661,Z1642,Z1642⟩,(R u113 Z2507 113)⟩,⟨⟨Z291,Z3469,Z291,Z291⟩,⟨(R u84 Z1209 84),Z5185,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5815,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,(R u119 Z2821 119)⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z5316,Z1382,Z1382⟩,(R u106 Z2178 106),Z3005⟩,⟨⟨Z710,Z4498,Z710,Z710⟩,⟨Z1545,Z5480,Z1545,Z1545⟩,(R u45 Z2333 45),Z3171⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3310,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),(R Z4934 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1796 99),Z5716,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R Z2574 u98 98)⟩,⟨⟨Z320,Z3559,Z320,Z320⟩,⟨(R Z1257 u17 17),Z5217,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2037,Z5867,Z2037,Z2037⟩,(R Z2862 u55 55)⟩,⟨⟨(R u106 Z492 106),Z3849,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,(R u99 Z2229 99),Z3038⟩,⟨⟨(R Z771 u75 75),(R Z4746 u76 76),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1565,Z5512,Z1565,Z1565⟩,(R u109 Z2409 109),Z3204⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3326,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u21 (R Z1049 u17 17) 21),(R Z5010 u76 76),(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u99 Z1853 99),Z5747,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2712 113)⟩,⟨⟨Z347,Z3633,Z347,Z347⟩,⟨Z1294,Z5258,Z1294,Z1294⟩,⟨Z2053,Z5890,Z2053,Z2053⟩,(R u49 Z2902 49)⟩,⟨⟨(R u11 Z537 11),Z3885,(R u11 Z537 11),(R u11 Z537 11)⟩,⟨(R Z1499 u85 85),Z5413,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2267,Z3079⟩,⟨⟨Z790,Z4784,Z790,Z790⟩,⟨Z1584,Z5594,Z1584,Z1584⟩,Z2455,Z3244⟩⟩,⟨⟨⟨Z268,Z3412,Z268,Z268⟩,⟨(R Z1126 u85 85),(R Z5056 u76 76),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,Z2773⟩,⟨⟨Z388,Z3725,Z388,Z388⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,Z2074,(R Z2970 u42 42)⟩,⟨⟨(R u109 Z664 109),Z4238,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1524,Z5454,Z1524,Z1524⟩,(R u109 Z2314 109),Z3101⟩,⟨⟨Z813,Z4854,Z813,Z813⟩,⟨Z1604,Z5638,Z1604,Z1604⟩,Z2479,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),Z4898,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1651,Z5682,Z1651,Z1651⟩,(R u113 Z2517 113)⟩,⟨⟨Z295,Z3475,Z295,Z295⟩,⟨(R u84 Z1219 84),Z5193,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5832,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,(R u119 Z2828 119)⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1391 u75 75),Z5323,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u106 Z2185 106),Z3016⟩,⟨⟨Z716,Z4606,Z716,Z716⟩,⟨Z1549,Z5487,Z1549,Z1549⟩,(R u109 Z2359 109),Z3186⟩⟩,⟨⟨⟨Z88,Z3314,Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z4948 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5722,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,(R u20 Z2647 20)⟩,⟨⟨Z324,Z3599,Z324,Z324⟩,⟨Z1262,Z5223,Z1262,Z1262⟩,⟨Z2041,Z5873,Z2041,Z2041⟩,(R u119 Z2868 119)⟩,⟨⟨(R u11 Z516 11),Z3854,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u21 Z1458 21),Z5372,(R u21 Z1458 21),(R u21 Z1458 21)⟩,Z2248,(R Z3047 u115 115)⟩,⟨⟨(R Z775 u75 75),Z4759,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1572,Z5523,Z1572,Z1572⟩,(R u109 Z2419 109),Z3208⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3372,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1086 21),(R Z5024 u76 76),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u45 Z1873 45),Z5755,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2748⟩,⟨⟨Z351,Z3641,Z351,Z351⟩,⟨Z1317,Z5264,Z1317,Z1317⟩,Z2058,(R u113 Z2927 113)⟩,⟨⟨(R u11 Z572 11),Z3889,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨Z1503,Z5437,Z1503,Z1503⟩,(R u106 Z2271 106),Z3083⟩,⟨⟨Z795,Z4801,Z795,Z795⟩,⟨Z1590,Z5603,Z1590,Z1590⟩,Z2466,(R u119 Z3248 119)⟩⟩,⟨⟨⟨Z272,Z3418,Z272,Z272⟩,⟨(R u21 Z1143 21),Z5090,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1966,Z5787,Z1966,Z1966⟩,Z2778⟩,⟨⟨Z393,Z3730,Z393,Z393⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,Z2079,(R u106 Z2975 106)⟩,⟨⟨Z683,Z4274,Z683,Z683⟩,⟨Z1530,Z5460,Z1530,Z1530⟩,(R u109 Z2318 109),(R u45 Z3108 45)⟩,⟨⟨Z823,Z4858,Z823,Z823⟩,⟨Z1616,Z5642,Z1616,Z1616⟩,Z2483,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z828 u76 76),Z4868,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1631,Z5649,Z1631,Z1631⟩,(R u49 Z2490 49)⟩,⟨⟨Z282,Z3427,Z282,Z282⟩,⟨(R u119 Z1175 119),Z5143,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1974,Z5805,Z1974,Z1974⟩,Z2783⟩,⟨⟨Z401,Z3763,Z401,Z401⟩,⟨(R u11 Z1357 11),Z5304,(R u11 Z1357 11),(R u11 Z1357 11)⟩,(R u109 (R u106 Z2110 106) 109),(R u106 Z2986 106)⟩,⟨⟨Z697,Z4354,Z697,Z697⟩,⟨Z1536,Z5468,Z1536,Z1536⟩,(R u109 Z2323 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z35,Z3301,Z35,Z35⟩,⟨(R u20 Z1006 20),(R Z4916 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1657,Z5704,Z1657,Z1657⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z300,Z3521,Z300,Z300⟩,⟨(R u84 Z1227 84),Z5209,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,⟨(R u84 Z1422 84),Z5352,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u11 Z2199 11),Z3024⟩,⟨⟨Z732,Z4698,Z732,Z732⟩,⟨Z1554,Z5502,Z1554,Z1554⟩,(R u109 Z2364 109),Z3197⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3319,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1022 84),(R Z4982 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,(R u84 Z2672 84)⟩,⟨⟨Z333,Z3612,Z333,Z333⟩,⟨Z1282,Z5241,Z1282,Z1282⟩,⟨Z2046,Z5880,Z2046,Z2046⟩,(R u119 Z2875 119)⟩,⟨⟨(R u11 Z528 11),Z3861,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨Z1479,Z5389,Z1479,Z1479⟩,Z2260,Z3053⟩,⟨⟨Z780,Z4773,Z780,Z780⟩,⟨Z1577,Z5554,Z1577,Z1577⟩,(R u109 Z2424 109),(R Z3232 u55 55)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3380,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1119,(R Z5031 u76 76),Z1119,Z1119⟩,⟨(R u109 Z1917 109),Z5760,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2757⟩,⟨⟨Z362,Z3689,Z362,Z362⟩,⟨Z1324,Z5273,Z1324,Z1324⟩,Z2063,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z648 109),Z4034,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1511,Z5445,Z1511,Z1511⟩,(R u106 Z2280 106),Z3089⟩,⟨⟨Z802,Z4812,Z802,Z802⟩,⟨Z1595,Z5619,Z1595,Z1595⟩,Z2472,(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3283,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5654,Z1639,Z1639⟩,(R u49 Z2496 49)⟩,⟨⟨Z287,Z3434,Z287,Z287⟩,⟨(R u20 Z1199 20),Z5157,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z1998 u35 35) u55 55),Z5811,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,(R u119 Z2815 119)⟩,⟨⟨Z405,Z3771,Z405,Z405⟩,⟨Z1374,Z5310,Z1374,Z1374⟩,(R u106 Z2172 106),(R u106 Z2992 106)⟩,⟨⟨Z705,Z4450,Z705,Z705⟩,⟨Z1542,Z5476,Z1542,Z1542⟩,(R u109 Z2327 109),Z3158⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3307,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z1010 84),(R Z4927 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5712,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u113 Z2553 113)⟩,⟨⟨Z310,Z3553,Z310,Z310⟩,⟨Z1238,Z5213,Z1238,Z1238⟩,⟨Z2034,Z5864,Z2034,Z2034⟩,Z2852⟩,⟨⟨(R Z481 u42 42),Z3845,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1435 84),Z5364,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u99 Z2220 99),Z3031⟩,⟨⟨Z758,(R Z4738 u76 76),Z758,Z758⟩,⟨Z1559,Z5506,Z1559,Z1559⟩,(R u45 Z2386 45),Z3201⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3323,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u21 (R Z1045 u17 17) 21),(R Z4991 u76 76),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u99 Z1850 99),Z5744,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2681⟩,⟨⟨Z342,Z3619,Z342,Z342⟩,⟨Z1287,Z5246,Z1287,Z1287⟩,⟨Z2050,Z5886,Z2050,Z2050⟩,Z2892⟩,⟨⟨(R u11 Z534 11),Z3880,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R Z1494 u85 85),Z5409,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2264 u42 42),Z3066⟩,⟨⟨Z785,Z4780,Z785,Z785⟩,⟨Z1581,Z5579,Z1581,Z1581⟩,Z2452,Z3238⟩⟩,⟨⟨⟨Z263,Z3386,Z263,Z263⟩,⟨(R Z1123 u85 85),(R Z5049 u76 76),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u34 Z1937 34),Z5779,(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2768⟩,⟨⟨Z382,Z3694,Z382,Z382⟩,⟨Z1332,Z5280,Z1332,Z1332⟩,Z2068,(R Z2967 u42 42)⟩,⟨⟨(R u109 Z659 109),Z4194,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,Z5451,Z1519,Z1519⟩,(R u45 Z2297 45),Z3097⟩,⟨⟨Z807,Z4844,Z807,Z807⟩,⟨Z1601,Z5624,Z1601,Z1601⟩,Z2476,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z962 u17 17),Z4895,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1646,Z5667,Z1646,Z1646⟩,(R u113 Z2508 113)⟩,⟨⟨Z292,Z3471,Z292,Z292⟩,⟨(R u84 Z1213 84),Z5186,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2010 99),Z5828,(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u119 Z2822 119)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3811,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1385,Z5318,Z1385,Z1385⟩,(R u106 Z2181 106),Z3006⟩,⟨⟨Z711,Z4534,Z711,Z711⟩,⟨Z1546,Z5483,Z1546,Z1546⟩,(R u109 (R u106 Z2356 106) 109),Z3173⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3311,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1014 84),(R Z4935 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1798 99),Z5717,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R (R Z2600 u35 35) u55 55)⟩,⟨⟨Z321,Z3560,Z321,Z321⟩,⟨(R Z1259 u17 17),Z5218,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2038,Z5868,Z2038,Z2038⟩,(R Z2864 u55 55)⟩,⟨⟨(R u106 Z503 106),Z3850,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1448,Z5369,Z1448,Z1448⟩,(R u99 Z2232 99),Z3041⟩,⟨⟨(R Z772 u75 75),(R Z4747 u76 76),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1566,Z5515,Z1566,Z1566⟩,(R u109 Z2410 109),Z3205⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3327,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,(R Z5011 u76 76),Z1076,Z1076⟩,⟨Z1861,Z5748,Z1861,Z1861⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z348,Z3635,Z348,Z348⟩,⟨Z1295,Z5260,Z1295,Z1295⟩,Z2054,(R u49 Z2908 49)⟩,⟨⟨(R u11 Z538 11),Z3886,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨Z1500,Z5415,Z1500,Z1500⟩,(R Z2268 u42 42),Z3080⟩,⟨⟨Z791,Z4788,Z791,Z791⟩,⟨Z1585,Z5595,Z1585,Z1585⟩,Z2457,(R u119 Z3245 119)⟩⟩,⟨⟨⟨Z269,Z3413,Z269,Z269⟩,⟨(R Z1127 u85 85),Z5064,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,Z2774⟩,⟨⟨Z389,Z3726,Z389,Z389⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,Z2075,(R Z2971 u42 42)⟩,⟨⟨Z665,Z4262,Z665,Z665⟩,⟨Z1525,Z5455,Z1525,Z1525⟩,(R u109 Z2315 109),Z3102⟩,⟨⟨Z817,Z4855,Z817,Z817⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,Z2480,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3296,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u115 115),Z4899,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1653,Z5695,Z1653,Z1653⟩,(R u113 Z2519 113)⟩,⟨⟨Z296,Z3498,Z296,Z296⟩,⟨(R u84 Z1220 84),Z5197,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2016 99),Z5836,(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R u119 Z2829 119)⟩,⟨⟨(R u65 Z449 65),Z3817,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u75 75),Z5325,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u106 (R Z2186 u98 98) 106),Z3020⟩,⟨⟨Z717,Z4618,Z717,Z717⟩,⟨Z1550,Z5494,Z1550,Z1550⟩,(R u109 (R u106 Z2360 106) 109),Z3188⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3315,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u84 Z1018 84),(R Z4955 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5723,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u20 Z2648 20)⟩,⟨⟨Z325,Z3606,Z325,Z325⟩,⟨Z1265,Z5226,Z1265,Z1265⟩,⟨Z2042,Z5874,Z2042,Z2042⟩,(R u119 Z2869 119)⟩,⟨⟨(R u11 Z518 11),Z3855,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u21 Z1464 21),Z5373,(R u21 Z1464 21),(R u21 Z1464 21)⟩,Z2249,(R Z3049 u115 115)⟩,⟨⟨(R Z776 u75 75),Z4769,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1573,Z5527,Z1573,Z1573⟩,(R u109 Z2420 109),Z3209⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3373,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1096,(R Z5025 u76 76),Z1096,Z1096⟩,⟨(R u109 Z1899 109),Z5756,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2749⟩,⟨⟨Z352,Z3652,Z352,Z352⟩,⟨Z1319,Z5265,Z1319,Z1319⟩,Z2059,(R u113 Z2928 113)⟩,⟨⟨(R u11 Z575 11),Z3890,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨Z1506,Z5438,Z1506,Z1506⟩,Z2273,Z3084⟩,⟨⟨Z796,Z4802,Z796,Z796⟩,⟨Z1591,Z5604,Z1591,Z1591⟩,Z2467,Z3250⟩⟩,⟨⟨⟨Z273,Z3420,Z273,Z273⟩,⟨(R u119 Z1164 119),Z5091,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1970,Z5792,Z1970,Z1970⟩,Z2779⟩,⟨⟨Z394,Z3732,Z394,Z394⟩,⟨(R u11 Z1344 11),Z5298,(R u11 Z1344 11),(R u11 Z1344 11)⟩,Z2080,Z2979⟩,⟨⟨Z685,Z4322,Z685,Z685⟩,⟨Z1531,Z5461,Z1531,Z1531⟩,(R u109 Z2319 109),(R u45 Z3121 45)⟩,⟨⟨(R Z824 u76 76),Z4859,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1622,Z5643,Z1622,Z1622⟩,Z2484,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3280,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z829 u76 76),Z4871,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1634,Z5651,Z1634,Z1634⟩,(R u49 Z2491 49)⟩,⟨⟨Z283,Z3428,Z283,Z283⟩,⟨(R Z1176 u85 85),Z5146,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R Z1975 u98 98),Z5807,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2784⟩,⟨⟨Z402,Z3765,Z402,Z402⟩,⟨(R u11 Z1360 11),Z5307,(R u11 Z1360 11),(R u11 Z1360 11)⟩,(R u109 (R u106 Z2115 106) 109),(R u106 Z2988 106)⟩,⟨⟨Z699,Z4402,Z699,Z699⟩,⟨Z1537,Z5469,Z1537,Z1537⟩,(R u109 Z2324 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3302,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z1007 84),(R Z4922 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1658,Z5705,Z1658,Z1658⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z307,Z3522,Z307,Z307⟩,⟨Z1232,Z5210,Z1232,Z1232⟩,⟨Z2031,Z5860,Z2031,Z2031⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z471,Z3831,Z471,Z471⟩,⟨(R u84 Z1425 84),Z5359,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2210 u35 35),Z3025⟩,⟨⟨(R u11 Z741 11),Z4702,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1555,Z5503,Z1555,Z1555⟩,(R u109 Z2365 109),Z3198⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3320,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u21 Z1025 21),(R Z4985 u76 76),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u34 Z1829 34),Z5740,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u84 Z2673 84)⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨Z1283,Z5242,Z1283,Z1283⟩,⟨Z2047,Z5881,Z2047,Z2047⟩,(R u119 Z2876 119)⟩,⟨⟨(R u11 Z531 11),Z3866,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1480,Z5395,Z1480,Z1480⟩,Z2261,Z3055⟩,⟨⟨Z782,Z4775,Z782,Z782⟩,⟨Z1578,Z5561,Z1578,Z1578⟩,Z2435,(R Z3233 u55 55)⟩⟩,⟨⟨⟨Z247,Z3382,Z247,Z247⟩,⟨Z1120,(R Z5042 u76 76),Z1120,Z1120⟩,⟨(R Z1920 u97 97),Z5763,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2758⟩,⟨⟨Z363,Z3690,Z363,Z363⟩,⟨Z1326,Z5275,Z1326,Z1326⟩,Z2065,(R u113 Z2939 113)⟩,⟨⟨(R u109 Z651 109),(R Z4058 u76 76),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1515,Z5446,Z1515,Z1515⟩,(R u106 Z2282 106),Z3090⟩,⟨⟨Z803,Z4833,Z803,Z803⟩,⟨Z1596,Z5620,Z1596,Z1596⟩,Z2473,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z920 84),Z4879,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1640,Z5658,Z1640,Z1640⟩,(R u49 Z2499 49)⟩,⟨⟨Z288,Z3452,Z288,Z288⟩,⟨(R u20 Z1200 20),Z5164,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2001 u55 55),Z5812,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 Z2816 119)⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨Z1378,Z5311,Z1378,Z1378⟩,(R u106 Z2174 106),Z2994⟩,⟨⟨Z708,Z4474,Z708,Z708⟩,⟨Z1543,Z5477,Z1543,Z1543⟩,(R u109 Z2328 109),Z3163⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3308,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z1011 84),(R Z4931 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5713,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,(R u113 Z2555 113)⟩,⟨⟨Z316,Z3555,Z316,Z316⟩,⟨Z1242,Z5214,Z1242,Z1242⟩,⟨Z2035,Z5865,Z2035,Z2035⟩,Z2854⟩,⟨⟨(R Z483 u42 42),Z3847,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1438 84),Z5365,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2221,Z3032⟩,⟨⟨Z759,(R Z4740 u76 76),Z759,Z759⟩,⟨Z1562,Z5507,Z1562,Z1562⟩,(R u45 Z2394 45),Z3202⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3324,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u21 (R Z1046 u17 17) 21),(R Z4997 u76 76),(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u99 Z1851 99),Z5745,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z344,Z3620,Z344,Z344⟩,⟨Z1288,Z5253,Z1288,Z1288⟩,⟨Z2051,Z5888,Z2051,Z2051⟩,Z2893⟩,⟨⟨(R u11 Z535 11),Z3881,(R u11 Z535 11),(R u11 Z535 11)⟩,⟨(R Z1495 u85 85),Z5410,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2265 u42 42),Z3068⟩,⟨⟨Z788,Z4781,Z788,Z788⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,Z2453,Z3241⟩⟩,⟨⟨⟨Z265,Z3388,Z265,Z265⟩,⟨(R Z1124 u85 85),(R Z5050 u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1940,Z5780,Z1940,Z1940⟩,Z2771⟩,⟨⟨Z383,Z3696,Z383,Z383⟩,⟨Z1333,Z5281,Z1333,Z1333⟩,Z2069,Z2968⟩,⟨⟨(R u109 Z660 109),Z4202,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,Z5452,Z1521,Z1521⟩,(R u45 Z2299 45),Z3099⟩,⟨⟨Z811,Z4850,Z811,Z811⟩,⟨Z1602,Z5627,Z1602,Z1602⟩,Z2477,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3289,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4896,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1647,Z5668,Z1647,Z1647⟩,(R u113 Z2510 113)⟩,⟨⟨Z293,Z3472,Z293,Z293⟩,⟨(R u84 Z1214 84),Z5190,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u119 Z2011 119),Z5829,(R u119 Z2011 119),(R u119 Z2011 119)⟩,(R u119 Z2823 119)⟩,⟨⟨(R u65 Z437 65),Z3813,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1388 u75 75),Z5319,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u106 (R Z2183 u98 98) 106),Z3007⟩,⟨⟨Z714,Z4554,Z714,Z714⟩,⟨Z1547,Z5484,Z1547,Z1547⟩,(R u109 Z2357 109),Z3175⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R Z4941 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1800 99),Z5720,(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2628⟩,⟨⟨Z322,Z3561,Z322,Z322⟩,⟨(R Z1260 u17 17),Z5220,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2039,Z5870,Z2039,Z2039⟩,(R Z2865 u55 55)⟩,⟨⟨(R u106 Z505 106),Z3852,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u21 Z1449 21),Z5370,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R Z2238 u75 75),Z3044⟩,⟨⟨(R Z773 u75 75),(R Z4748 u76 76),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1568,Z5516,Z1568,Z1568⟩,(R u109 Z2411 109),Z3206⟩⟩,⟨⟨⟨Z194,Z3328,Z194,Z194⟩,⟨(R u21 Z1084 21),(R Z5012 u76 76),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1862,Z5749,Z1862,Z1862⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z349,Z3637,Z349,Z349⟩,⟨Z1298,Z5262,Z1298,Z1298⟩,Z2056,(R u113 Z2921 113)⟩,⟨⟨(R u11 Z566 11),Z3887,(R u11 Z566 11),(R u11 Z566 11)⟩,⟨Z1501,Z5429,Z1501,Z1501⟩,(R u106 Z2269 106),Z3081⟩,⟨⟨Z792,Z4790,Z792,Z792⟩,⟨Z1587,Z5597,Z1587,Z1587⟩,Z2459,(R u119 Z3246 119)⟩⟩,⟨⟨⟨Z270,Z3415,Z270,Z270⟩,⟨Z1128,Z5068,Z1128,Z1128⟩,⟨Z1964,Z5785,Z1964,Z1964⟩,Z2776⟩,⟨⟨Z390,Z3727,Z390,Z390⟩,⟨Z1339,Z5287,Z1339,Z1339⟩,Z2077,(R Z2972 u42 42)⟩,⟨⟨Z671,Z4266,Z671,Z671⟩,⟨Z1526,Z5456,Z1526,Z1526⟩,(R u109 Z2316 109),Z3103⟩,⟨⟨Z818,Z4856,Z818,Z818⟩,⟨Z1609,Z5640,Z1609,Z1609⟩,Z2481,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3297,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),Z4900,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1654,Z5697,Z1654,Z1654⟩,(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨⟨Z297,Z3510,Z297,Z297⟩,⟨(R u84 Z1221 84),Z5204,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5853,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,(R u119 Z2833 119)⟩,⟨⟨(R u65 Z452 65),Z3823,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1393 u75 75),Z5341,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u106 (R Z2187 u98 98) 106),Z3021⟩,⟨⟨Z724,Z4630,Z724,Z724⟩,⟨Z1551,Z5499,Z1551,Z1551⟩,(R u109 (R u106 Z2361 106) 109),Z3191⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3316,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),(R Z4961 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5727,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,(R u84 Z2667 84)⟩,⟨⟨Z326,Z3608,Z326,Z326⟩,⟨Z1267,Z5236,Z1267,Z1267⟩,⟨Z2043,Z5875,Z2043,Z2043⟩,(R u119 Z2870 119)⟩,⟨⟨(R u11 Z519 11),Z3856,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1474,Z5382,Z1474,Z1474⟩,Z2251,(R Z3050 u115 115)⟩,⟨⟨Z777,Z4770,Z777,Z777⟩,⟨Z1574,Z5528,Z1574,Z1574⟩,(R u109 Z2421 109),Z3210⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3375,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R Z5026 u76 76),Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5757,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2750⟩,⟨⟨Z353,Z3654,Z353,Z353⟩,⟨Z1320,Z5266,Z1320,Z1320⟩,Z2060,(R u113 Z2930 113)⟩,⟨⟨Z578,Z3891,Z578,Z578⟩,⟨Z1507,Z5441,Z1507,Z1507⟩,Z2274,Z3085⟩,⟨⟨Z799,Z4808,Z799,Z799⟩,⟨Z1592,Z5606,Z1592,Z1592⟩,Z2468,(R u119 Z3252 119)⟩⟩,⟨⟨⟨Z275,Z3422,Z275,Z275⟩,⟨(R u119 Z1165 119),Z5100,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1971 u98 98),Z5793,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2780⟩,⟨⟨Z395,Z3756,Z395,Z395⟩,⟨(R u11 Z1353 11),Z5300,(R u11 Z1353 11),(R u11 Z1353 11)⟩,Z2081,Z2983⟩,⟨⟨Z688,Z4326,Z688,Z688⟩,⟨Z1532,Z5462,Z1532,Z1532⟩,(R u109 Z2320 109),(R u109 Z3134 109)⟩,⟨⟨(R Z825 u76 76),Z4864,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1628,Z5644,Z1628,Z1628⟩,Z2485,Z3275⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529665 ok529665)
